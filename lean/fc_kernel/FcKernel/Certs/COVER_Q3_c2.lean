import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Q3_c0
import FcKernel.Certs.COVER_Q3_c1

namespace FcKernel.Certs

theorem s_COVER_Q3_500 : FcLB (evalCNF [[3, 4], [8, 9], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_501 : FcLB (evalCNF [[7, 10], [8, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_426

theorem s_COVER_Q3_502 : FcLB (evalCNF [[4], [7, 10], [8, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_501

theorem s_COVER_Q3_503 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_COVER_Q3_504 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_503

theorem s_COVER_Q3_505 : FcLB (evalCNF [[3], [8, 9]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_504

theorem s_COVER_Q3_506 : FcLB (evalCNF [[3, 4], [8, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_505

theorem s_COVER_Q3_507 : FcLB (evalCNF [[10], [3, 4], [8, 9]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_506

theorem s_COVER_Q3_508 : FcLB (evalCNF [[10], [8, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_504

theorem s_COVER_Q3_509 : FcLB (evalCNF [[4], [10], [8, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_508

theorem s_COVER_Q3_510 : FcLB (evalCNF [[3, 4], [7, 10], [8, 9], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_499 s_COVER_Q3_500 s_COVER_Q3_502 s_COVER_Q3_507 s_COVER_Q3_509

theorem s_COVER_Q3_511 : FcLB (evalCNF [[3, 4], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_498 s_COVER_Q3_510

theorem s_COVER_Q3_512 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_511

theorem s_COVER_Q3_513 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_512

theorem s_COVER_Q3_514 : FcLB (evalCNF [[1], [3, 4], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_512

theorem s_COVER_Q3_515 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_496

theorem s_COVER_Q3_516 : FcLB (evalCNF [[1, 2], [2, 9], [5, 7], [6, 9], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_361 s_COVER_Q3_362

theorem s_COVER_Q3_517 : FcLB (evalCNF [[5, 7], [6, 9], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_518 : FcLB (evalCNF [[5, 7], [6, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_374

theorem s_COVER_Q3_519 : FcLB (evalCNF [[1], [5, 7], [6, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_518

theorem s_COVER_Q3_520 : FcLB (evalCNF [[1, 2], [5, 7], [6, 9], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_517 s_COVER_Q3_365 s_COVER_Q3_519 s_COVER_Q3_373 s_COVER_Q3_375

theorem s_COVER_Q3_521 : FcLB (evalCNF [[1, 2], [5, 7], [6, 9], [1, 5, 6], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_516 s_COVER_Q3_520

theorem s_COVER_Q3_522 : FcLB (evalCNF [[1, 2], [5, 7], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_521

theorem s_COVER_Q3_523 : FcLB (evalCNF [[4], [1, 2], [5, 7], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_522

theorem s_COVER_Q3_524 : FcLB (evalCNF [[1, 2], [1, 6], [6, 9], [8, 10], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_462 s_COVER_Q3_463

theorem s_COVER_Q3_525 : FcLB (evalCNF [[6, 9], [8, 10], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_526 : FcLB (evalCNF [[1, 2], [8, 10], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_527 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_COVER_Q3_528 : FcLB (evalCNF [[8, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_527

theorem s_COVER_Q3_529 : FcLB (evalCNF [[6], [8, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_528

theorem s_COVER_Q3_530 : FcLB (evalCNF [[6, 9], [8, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_529

theorem s_COVER_Q3_531 : FcLB (evalCNF [[2], [6, 9], [8, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_530

theorem s_COVER_Q3_532 : FcLB (evalCNF [[1], [8, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_528

theorem s_COVER_Q3_533 : FcLB (evalCNF [[1, 2], [8, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_532

theorem s_COVER_Q3_534 : FcLB (evalCNF [[9], [1, 2], [8, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_533

theorem s_COVER_Q3_535 : FcLB (evalCNF [[9], [8, 10]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_528

theorem s_COVER_Q3_536 : FcLB (evalCNF [[2], [9], [8, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_535

theorem s_COVER_Q3_537 : FcLB (evalCNF [[1, 2], [6, 9], [8, 10], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_525 s_COVER_Q3_526 s_COVER_Q3_531 s_COVER_Q3_534 s_COVER_Q3_536

theorem s_COVER_Q3_538 : FcLB (evalCNF [[1, 2], [6, 9], [8, 10], [1, 5, 6], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_524 s_COVER_Q3_537

theorem s_COVER_Q3_539 : FcLB (evalCNF [[1, 2], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_538

theorem s_COVER_Q3_540 : FcLB (evalCNF [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_539

theorem s_COVER_Q3_541 : FcLB (evalCNF [[3], [1, 2], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_539

theorem s_COVER_Q3_542 : FcLB (evalCNF [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_522

theorem s_COVER_Q3_543 : FcLB (evalCNF [[3, 4], [3, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_498

theorem s_COVER_Q3_544 : FcLB (evalCNF [[1], [3, 4], [3, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_543

theorem s_COVER_Q3_545 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_419

theorem s_COVER_Q3_546 : FcLB (evalCNF [[6], [1, 2], [2, 8], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_545

theorem s_COVER_Q3_547 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [6, 9], [7, 10], [4, 8, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_548 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_549 : FcLB (evalCNF [[1], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_418

theorem s_COVER_Q3_550 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_549

theorem s_COVER_Q3_551 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 9) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_544 s_COVER_Q3_546 s_COVER_Q3_547 s_COVER_Q3_548 s_COVER_Q3_550

theorem s_COVER_Q3_552 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_510

theorem s_COVER_Q3_553 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_552

theorem s_COVER_Q3_554 : FcLB (evalCNF [[3, 4], [7, 10], [2, 8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_428

theorem s_COVER_Q3_555 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [2, 8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_554

theorem s_COVER_Q3_556 : FcLB (evalCNF [[6], [3, 4], [7, 10], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_420

theorem s_COVER_Q3_557 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_556

theorem s_COVER_Q3_558 : FcLB (evalCNF [[2], [3, 4], [6, 9], [7, 10], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_557

theorem s_COVER_Q3_559 : FcLB (evalCNF [[1], [3, 4], [7, 10], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_420

theorem s_COVER_Q3_560 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_559

theorem s_COVER_Q3_561 : FcLB (evalCNF [[9], [1, 2], [3, 4], [7, 10], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_560

theorem s_COVER_Q3_562 : FcLB (evalCNF [[9], [3, 4], [7, 10], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_420

theorem s_COVER_Q3_563 : FcLB (evalCNF [[2], [9], [3, 4], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_562

theorem s_COVER_Q3_564 : FcLB (evalCNF [[1, 2], [3, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_553 s_COVER_Q3_555 s_COVER_Q3_558 s_COVER_Q3_561 s_COVER_Q3_563

theorem s_COVER_Q3_565 : FcLB (evalCNF [[3, 4], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_429

theorem s_COVER_Q3_566 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_565

theorem s_COVER_Q3_567 : FcLB (evalCNF [[1, 2], [6, 9], [1, 5, 6], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_474

theorem s_COVER_Q3_568 : FcLB (evalCNF [[1, 2], [3, 4], [6, 9], [1, 5, 6], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_567

theorem s_COVER_Q3_569 : FcLB (evalCNF [[3, 4], [4, 10], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_490

theorem s_COVER_Q3_570 : FcLB (evalCNF [[2], [3, 4], [4, 10], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_569

theorem s_COVER_Q3_571 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_229

theorem s_COVER_Q3_572 : FcLB (evalCNF [[9], [1, 2], [1, 5], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_571

theorem s_COVER_Q3_573 : FcLB (evalCNF [[2, 9], [3, 4], [4, 10], [6, 9], [7, 10], [3, 5, 7]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_574 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_575 : FcLB (evalCNF [[2], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_228

theorem s_COVER_Q3_576 : FcLB (evalCNF [[2, 9], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_575

theorem s_COVER_Q3_577 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_570 s_COVER_Q3_572 s_COVER_Q3_573 s_COVER_Q3_574 s_COVER_Q3_576

theorem s_COVER_Q3_578 : FcLB (evalCNF [[3, 4], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_494

theorem s_COVER_Q3_579 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_578

theorem s_COVER_Q3_580 : FcLB (evalCNF [[2], [3, 4], [5, 6], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_494

theorem s_COVER_Q3_581 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [1, 5, 6], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_580

theorem s_COVER_Q3_582 : FcLB (evalCNF [[6], [3, 4], [7, 10], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_230

theorem s_COVER_Q3_583 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_582

theorem s_COVER_Q3_584 : FcLB (evalCNF [[1], [3, 4], [6, 9], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_583

theorem s_COVER_Q3_585 : FcLB (evalCNF [[1], [3, 4], [7, 10], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_230

theorem s_COVER_Q3_586 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_585

theorem s_COVER_Q3_587 : FcLB (evalCNF [[6], [1, 2], [3, 4], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_586

theorem s_COVER_Q3_588 : FcLB (evalCNF [[1], [6], [3, 4], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_582

theorem s_COVER_Q3_589 : FcLB (evalCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_579 s_COVER_Q3_581 s_COVER_Q3_584 s_COVER_Q3_587 s_COVER_Q3_588

theorem s_COVER_Q3_590 : FcLB (evalCNF [[2], [3, 4], [5, 6], [7, 10], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_495

theorem s_COVER_Q3_591 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_590

theorem s_COVER_Q3_592 : FcLB (evalCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 14 :=
  have hn : isNormCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 1 false = [[2], [3, 4], [5, 6], [6, 9], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 1 true = [[3, 4], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 2 false = [[1], [3, 4], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 4], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 2 true = [[3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 3 false = [[4], [1, 2], [5, 7], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [5, 7], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 3 true = [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 4 false = [[3], [1, 2], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 2], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 4 true = [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 5 false = [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 5 true = [[1, 2], [3, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 6 false = [[9], [1, 2], [1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[9], [1, 2], [1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 6 true = [[1, 2], [3, 4], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [3, 4], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 7 false = [[10], [1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[10], [1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 7 true = [[1, 2], [3, 4], [6, 9], [1, 5, 6], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [3, 4], [6, 9], [1, 5, 6], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 8 false = [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 8 true = [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 9 false = [[6], [1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[6], [1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 9 true = [[1, 2], [3, 4], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [3, 4], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 10 false = [[7], [1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[7], [1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 10 true = [[1, 2], [3, 4], [6, 9], [1, 5, 6], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [3, 4], [6, 9], [1, 5, 6], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_513) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_513) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_513) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_513) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_513) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_513) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_513) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_513) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_513) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_513)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_515) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_515) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_515) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_515) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_515) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_515) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_515) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_515) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_515)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_540) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_540) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_540) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_540) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_540) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_540) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_523) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_540) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_540)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_542) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_542) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_542) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_542) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_542) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_542) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_542)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_551) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_551) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_564) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_551) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_551) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_564) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_551) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_551) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_564) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_551) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_551) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_564) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_551) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_551) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_564) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_564)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_566) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_566) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_566) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_566) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_566)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_408) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_408) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_568) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_408) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_408) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_568) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_408) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_408) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_568) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_568)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_577) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_577) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_589) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_589)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_577) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_577) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_589) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_589)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_448) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_448) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_591) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_591)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_593 : FcLB (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 :=
  have hn : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 false = [[2], [3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 true = [[3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 false = [[1], [3, 4], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 4], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 true = [[3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 false = [[4], [1, 2], [5, 7], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [5, 7], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 true = [[1, 2], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[3], [1, 2], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 2], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 false = [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 true = [[1, 2], [3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[1, 2], [3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[1, 2], [3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[1, 2], [3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_87) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_87) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_87) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_87) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_87) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_87) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_87) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_87) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_87) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_87) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_87)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_89) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_89) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_89) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_89) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_89) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_89) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_89) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_89) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_88) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_89) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_89)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_175) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_175) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_175) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_175) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_175) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_175) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_175) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_132) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_175) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_175)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_177) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_177) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_177) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_177) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_177) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_177) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_177) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_177)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km4 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_410) (fg_km4 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_411) (fg_km5 hn hn1_8 hr1_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_413 rfl (le_of_ble rfl) s_COVER_Q3_223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_450) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_489) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_592) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_592)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_410) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_411) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_450) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_489) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_351) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_592) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_351)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_410) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_410) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_411) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_410) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_410) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_450) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_410) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_410) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_489) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_410) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_410) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_592) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_410)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_411) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_411) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_450) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_411) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_411) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_489) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_411) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_411) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_592) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_592)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_450) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_450) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_489) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_450) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_450) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_592) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_450)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_489) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_489) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_592) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_489)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_594 : FcLB (evalCNF [[8, 9], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_595 : FcLB (evalCNF [[7], [8, 9], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_594

theorem s_COVER_Q3_596 : FcLB (evalCNF [[6], [7], [8, 9], [8, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_595

theorem s_COVER_Q3_597 : FcLB (evalCNF [[6, 9], [7, 10], [8, 9], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_598 : FcLB (evalCNF [[5, 7], [7, 10], [8, 9], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_599 : FcLB (evalCNF [[5, 6], [6, 9], [8, 9], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_600 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_601 : FcLB (evalCNF [[5, 6], [5, 7], [7, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_602 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_603 : FcLB (evalCNF [[7, 10], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_604 : FcLB (evalCNF [[9], [7, 10], [8, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_603

theorem s_COVER_Q3_605 : FcLB (evalCNF [[5], [9], [7, 10], [8, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_604

theorem s_COVER_Q3_606 : FcLB (evalCNF [[6, 9], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_607 : FcLB (evalCNF [[10], [6, 9], [8, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_606

theorem s_COVER_Q3_608 : FcLB (evalCNF [[5], [10], [6, 9], [8, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_607

theorem s_COVER_Q3_609 : FcLB (evalCNF [[5, 6], [5, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_610 : FcLB (evalCNF [[10], [5, 6], [5, 7]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_609

theorem s_COVER_Q3_611 : FcLB (evalCNF [[9], [10], [5, 6], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_610

theorem s_COVER_Q3_612 : FcLB (evalCNF [[5, 7], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_613 : FcLB (evalCNF [[8], [5, 7], [7, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_612

theorem s_COVER_Q3_614 : FcLB (evalCNF [[6], [8], [5, 7], [7, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_613

theorem s_COVER_Q3_615 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 8 :=
  have hn : isNormCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 5 false = [[6], [7], [8, 9], [8, 10]] := rfl
  have hn0_5 : isNormCNF [[6], [7], [8, 9], [8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 5 true = [[6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 6 false = [[5], [9], [7, 10], [8, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [9], [7, 10], [8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 6 true = [[5, 7], [7, 10], [8, 9], [8, 10]] := rfl
  have hn1_6 : isNormCNF [[5, 7], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 7 false = [[5], [10], [6, 9], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [10], [6, 9], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 7 true = [[5, 6], [6, 9], [8, 9], [8, 10]] := rfl
  have hn1_7 : isNormCNF [[5, 6], [6, 9], [8, 9], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 8 false = [[9], [10], [5, 6], [5, 7]] := rfl
  have hn0_8 : isNormCNF [[9], [10], [5, 6], [5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 8 true = [[5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hn1_8 : isNormCNF [[5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 9 false = [[6], [8], [5, 7], [7, 10]] := rfl
  have hn0_9 : isNormCNF [[6], [8], [5, 7], [7, 10]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 9 true = [[5, 6], [5, 7], [7, 10], [8, 10]] := rfl
  have hn1_9 : isNormCNF [[5, 6], [5, 7], [7, 10], [8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 10 false = [[7], [8], [5, 6], [6, 9]] := rfl
  have hn0_10 : isNormCNF [[7], [8], [5, 6], [6, 9]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 10 true = [[5, 6], [5, 7], [6, 9], [8, 9]] := rfl
  have hn1_10 : isNormCNF [[5, 6], [5, 7], [6, 9], [8, 9]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_596 rfl (le_of_ble rfl) s_COVER_Q3_597) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_598) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_597) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_597)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_596 rfl (le_of_ble rfl) s_COVER_Q3_597) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_599) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_597) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_597)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_596 rfl (le_of_ble rfl) s_COVER_Q3_597) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_600) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_597) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_597)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_596 rfl (le_of_ble rfl) s_COVER_Q3_597) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_601) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_597) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_597)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_596 rfl (le_of_ble rfl) s_COVER_Q3_597) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_602) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_597) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_597)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_605 rfl (le_of_ble rfl) s_COVER_Q3_598) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_599) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_598) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_598)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_605 rfl (le_of_ble rfl) s_COVER_Q3_598) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_600) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_598) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_598)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_605 rfl (le_of_ble rfl) s_COVER_Q3_598) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_601) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_598) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_598)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_605 rfl (le_of_ble rfl) s_COVER_Q3_598) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_602) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_598) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_598)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_608 rfl (le_of_ble rfl) s_COVER_Q3_599) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_600) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_599) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_599)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_608 rfl (le_of_ble rfl) s_COVER_Q3_599) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_601) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_599) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_599)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_608 rfl (le_of_ble rfl) s_COVER_Q3_599) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_602) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_599) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_599)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_611 rfl (le_of_ble rfl) s_COVER_Q3_600) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_601) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_600) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_600)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_611 rfl (le_of_ble rfl) s_COVER_Q3_600) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_602) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_600) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_600)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_614 rfl (le_of_ble rfl) s_COVER_Q3_601) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_602) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_601) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_601)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_616 : FcLB (evalCNF [[5, 6], [5, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_615

theorem s_COVER_Q3_617 : FcLB (evalCNF [[5, 6], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_616

theorem s_COVER_Q3_618 : FcLB (evalCNF [[8, 9], [8, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_619 : FcLB (evalCNF [[6], [8, 9], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_618

theorem s_COVER_Q3_620 : FcLB (evalCNF [[8, 9], [8, 10], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_621 : FcLB (evalCNF [[5, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_619 s_COVER_Q3_620

theorem s_COVER_Q3_622 : FcLB (evalCNF [[8, 9], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_623 : FcLB (evalCNF [[5, 6], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_624 : FcLB (evalCNF [[6], [8, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_77

theorem s_COVER_Q3_625 : FcLB (evalCNF [[5], [10, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_75

theorem s_COVER_Q3_626 : FcLB (evalCNF [[5, 6], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_625

theorem s_COVER_Q3_627 : FcLB (evalCNF [[9], [5, 6], [10, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_626

theorem s_COVER_Q3_628 : FcLB (evalCNF [[9], [10, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_75

theorem s_COVER_Q3_629 : FcLB (evalCNF [[6], [9], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_628

theorem s_COVER_Q3_630 : FcLB (evalCNF [[5, 6], [8, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_622 s_COVER_Q3_623 s_COVER_Q3_624 s_COVER_Q3_627 s_COVER_Q3_629

theorem s_COVER_Q3_631 : FcLB (evalCNF [[5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_621 s_COVER_Q3_630

theorem s_COVER_Q3_632 : FcLB (evalCNF [[5, 6], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_631

theorem s_COVER_Q3_633 : FcLB (evalCNF [[5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_617 s_COVER_Q3_632

theorem s_COVER_Q3_634 : FcLB (evalCNF [[5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_633

theorem s_COVER_Q3_635 : FcLB (evalCNF [[0], [5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_633

theorem s_COVER_Q3_636 : FcLB (evalCNF [[5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_42

theorem s_COVER_Q3_637 : FcLB (evalCNF [[4], [5, 6], [5, 7], [6, 9], [7, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_600

theorem s_COVER_Q3_638 : FcLB (evalCNF [[2], [4], [5, 6], [5, 7], [6, 9], [7, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_637

theorem s_COVER_Q3_639 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_640 : FcLB (evalCNF [[10], [5, 6], [5, 7], [6, 9]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_639

theorem s_COVER_Q3_641 : FcLB (evalCNF [[4, 10], [5, 6], [5, 7], [6, 9], [7, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_640 s_COVER_Q3_600

theorem s_COVER_Q3_642 : FcLB (evalCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_641

theorem s_COVER_Q3_643 : FcLB (evalCNF [[0, 4], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_641

theorem s_COVER_Q3_644 : FcLB (evalCNF [[5, 6], [5, 7], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_645 : FcLB (evalCNF [[9], [5, 6], [5, 7], [7, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_644

theorem s_COVER_Q3_646 : FcLB (evalCNF [[2, 9], [5, 6], [5, 7], [6, 9], [7, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_645 s_COVER_Q3_600

theorem s_COVER_Q3_647 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [5, 7], [6, 9], [7, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_646

theorem s_COVER_Q3_648 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_649 : FcLB (evalCNF [[10], [0, 2], [0, 4], [2, 9]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_648

theorem s_COVER_Q3_650 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_651 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [7, 10]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_649 s_COVER_Q3_650

theorem s_COVER_Q3_652 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9], [7, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_651

theorem s_COVER_Q3_653 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 7], [7, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_651

theorem s_COVER_Q3_654 : FcLB (evalCNF [[0, 2], [0, 4], [4, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_655 : FcLB (evalCNF [[9], [0, 2], [0, 4], [4, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_654

theorem s_COVER_Q3_656 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_655 s_COVER_Q3_650

theorem s_COVER_Q3_657 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [6, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_656

theorem s_COVER_Q3_658 : FcLB (evalCNF [[4], [5, 6], [5, 7], [7, 10]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_644

theorem s_COVER_Q3_659 : FcLB (evalCNF [[4, 10], [5, 6], [5, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_660 : FcLB (evalCNF [[0, 4], [4, 10], [5, 6], [5, 7], [7, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_658 s_COVER_Q3_659

theorem s_COVER_Q3_661 : FcLB (evalCNF [[0, 2], [0, 4], [4, 10], [5, 6], [5, 7], [7, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_660

theorem s_COVER_Q3_662 : FcLB (evalCNF [[2], [5, 6], [5, 7], [6, 9]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_639

theorem s_COVER_Q3_663 : FcLB (evalCNF [[2, 9], [5, 6], [5, 7], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_664 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [5, 7], [6, 9]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_662 s_COVER_Q3_663

theorem s_COVER_Q3_665 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [5, 6], [5, 7], [6, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_664

theorem s_COVER_Q3_666 : FcLB (evalCNF [[9], [4, 10], [5, 6], [5, 7], [7, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_659

theorem s_COVER_Q3_667 : FcLB (evalCNF [[0], [9], [4, 10], [5, 6], [5, 7], [7, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_666

theorem s_COVER_Q3_668 : FcLB (evalCNF [[10], [2, 9], [5, 6], [5, 7], [6, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_663

theorem s_COVER_Q3_669 : FcLB (evalCNF [[0], [10], [2, 9], [5, 6], [5, 7], [6, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_668

theorem s_COVER_Q3_670 : FcLB (evalCNF [[7], [0, 2], [0, 4], [2, 9], [4, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_650

theorem s_COVER_Q3_671 : FcLB (evalCNF [[6], [7], [0, 2], [0, 4], [2, 9], [4, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_670

theorem s_COVER_Q3_672 : FcLB (evalCNF [[0, 2], [0, 4], [4, 10], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_673 : FcLB (evalCNF [[9], [0, 2], [0, 4], [4, 10], [7, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_672

theorem s_COVER_Q3_674 : FcLB (evalCNF [[5], [9], [0, 2], [0, 4], [4, 10], [7, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_673

theorem s_COVER_Q3_675 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_676 : FcLB (evalCNF [[10], [0, 2], [0, 4], [2, 9], [6, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_675

theorem s_COVER_Q3_677 : FcLB (evalCNF [[5], [10], [0, 2], [0, 4], [2, 9], [6, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_676

theorem s_COVER_Q3_678 : FcLB (evalCNF [[0, 4], [4, 10], [5, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_679 : FcLB (evalCNF [[6], [0, 4], [4, 10], [5, 7], [7, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_678

theorem s_COVER_Q3_680 : FcLB (evalCNF [[2], [6], [0, 4], [4, 10], [5, 7], [7, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_679

theorem s_COVER_Q3_681 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]]) 11 :=
  have hn : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 0 false = [[2], [4], [5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hn0_0 : isNormCNF [[2], [4], [5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 0 true = [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 2 false = [[0], [9], [4, 10], [5, 6], [5, 7], [7, 10]] := rfl
  have hn0_2 : isNormCNF [[0], [9], [4, 10], [5, 6], [5, 7], [7, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 2 true = [[0, 4], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 4 false = [[0], [10], [2, 9], [5, 6], [5, 7], [6, 9]] := rfl
  have hn0_4 : isNormCNF [[0], [10], [2, 9], [5, 6], [5, 7], [6, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 4 true = [[0, 2], [2, 9], [5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [2, 9], [5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 5 false = [[6], [7], [0, 2], [0, 4], [2, 9], [4, 10]] := rfl
  have hn0_5 : isNormCNF [[6], [7], [0, 2], [0, 4], [2, 9], [4, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 5 true = [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9], [7, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9], [7, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 6 false = [[5], [9], [0, 2], [0, 4], [4, 10], [7, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [9], [0, 2], [0, 4], [4, 10], [7, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 6 true = [[0, 2], [0, 4], [2, 9], [4, 10], [5, 7], [7, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 7], [7, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 7 false = [[5], [10], [0, 2], [0, 4], [2, 9], [6, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [10], [0, 2], [0, 4], [2, 9], [6, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 7 true = [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [6, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [6, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 9 false = [[2], [6], [0, 4], [4, 10], [5, 7], [7, 10]] := rfl
  have hn0_9 : isNormCNF [[2], [6], [0, 4], [4, 10], [5, 7], [7, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 9 true = [[0, 2], [0, 4], [4, 10], [5, 6], [5, 7], [7, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [0, 4], [4, 10], [5, 6], [5, 7], [7, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 10 false = [[4], [7], [0, 2], [2, 9], [5, 6], [6, 9]] := rfl
  have hn0_10 : isNormCNF [[4], [7], [0, 2], [2, 9], [5, 6], [6, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 10 true = [[0, 2], [0, 4], [2, 9], [5, 6], [5, 7], [6, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 4], [2, 9], [5, 6], [5, 7], [6, 9]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_638 rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_642)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_638 rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_642)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_638 rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_642)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_638 rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_653) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_642)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_638 rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_657) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_642)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_638 rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_661) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_642)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_638 rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_665) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_642) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_642)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_667 rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_643)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_667 rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_643)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_667 rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_653) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_643)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_667 rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_657) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_643)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_667 rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_661) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_643)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_667 rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_665) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_643) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_643)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_669 rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_647)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_669 rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_653) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_647)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_669 rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_657) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_647)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_669 rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_661) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_647)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_669 rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_665) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_647) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_647)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_671 rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_653) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_652)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_671 rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_657) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_652)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_671 rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_661) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_652)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_671 rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_665) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_652) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_652)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_674 rfl (le_of_ble rfl) s_COVER_Q3_653) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_657) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_653) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_653)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_674 rfl (le_of_ble rfl) s_COVER_Q3_653) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_661) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_653) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_653)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_674 rfl (le_of_ble rfl) s_COVER_Q3_653) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_665) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_653) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_653)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_677 rfl (le_of_ble rfl) s_COVER_Q3_657) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_661) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_657) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_657)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_677 rfl (le_of_ble rfl) s_COVER_Q3_657) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_665) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_657) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_657)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_680 rfl (le_of_ble rfl) s_COVER_Q3_661) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_665) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_661) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_661)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_682 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_681

theorem s_COVER_Q3_683 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_682

theorem s_COVER_Q3_684 : FcLB (evalCNF [[5, 6], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_616

theorem s_COVER_Q3_685 : FcLB (evalCNF [[0], [5, 6], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_684

theorem s_COVER_Q3_686 : FcLB (evalCNF [[0, 3], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_25 s_COVER_Q3_26

theorem s_COVER_Q3_687 : FcLB (evalCNF [[0, 3], [7, 11], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_688 : FcLB (evalCNF [[0], [7, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_31

theorem s_COVER_Q3_689 : FcLB (evalCNF [[0, 3], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_688

theorem s_COVER_Q3_690 : FcLB (evalCNF [[5], [0, 3], [7, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_689

theorem s_COVER_Q3_691 : FcLB (evalCNF [[0, 3], [5, 6], [7, 11], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_28 s_COVER_Q3_687 s_COVER_Q3_34 s_COVER_Q3_690 s_COVER_Q3_38

theorem s_COVER_Q3_692 : FcLB (evalCNF [[0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_686 s_COVER_Q3_691

theorem s_COVER_Q3_693 : FcLB (evalCNF [[0, 3], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_692

theorem s_COVER_Q3_694 : FcLB (evalCNF [[0, 3], [5, 6], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_693

theorem s_COVER_Q3_695 : FcLB (evalCNF [[5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_684

theorem s_COVER_Q3_696 : FcLB (evalCNF [[5, 6], [5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_616

theorem s_COVER_Q3_697 : FcLB (evalCNF [[0], [5, 6], [5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_696

theorem s_COVER_Q3_698 : FcLB (evalCNF [[0, 2], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_157 s_COVER_Q3_158

theorem s_COVER_Q3_699 : FcLB (evalCNF [[0, 2], [9, 11], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_700 : FcLB (evalCNF [[0], [9, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_163

theorem s_COVER_Q3_701 : FcLB (evalCNF [[0, 2], [9, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_700

theorem s_COVER_Q3_702 : FcLB (evalCNF [[8], [0, 2], [9, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_701

theorem s_COVER_Q3_703 : FcLB (evalCNF [[0, 2], [8, 10], [9, 11], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_160 s_COVER_Q3_699 s_COVER_Q3_166 s_COVER_Q3_702 s_COVER_Q3_170

theorem s_COVER_Q3_704 : FcLB (evalCNF [[0, 2], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_698 s_COVER_Q3_703

theorem s_COVER_Q3_705 : FcLB (evalCNF [[0, 2], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_704

theorem s_COVER_Q3_706 : FcLB (evalCNF [[0, 2], [5, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_705

theorem s_COVER_Q3_707 : FcLB (evalCNF [[3], [7, 10], [8, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_603

theorem s_COVER_Q3_708 : FcLB (evalCNF [[2], [3], [7, 10], [8, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_707

theorem s_COVER_Q3_709 : FcLB (evalCNF [[2, 8], [3, 7], [7, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_710 : FcLB (evalCNF [[0, 3], [3, 7], [7, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_711 : FcLB (evalCNF [[0, 2], [2, 8], [7, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_712 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_713 : FcLB (evalCNF [[0, 2], [0, 3], [3, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_714 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_715 : FcLB (evalCNF [[3, 7], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_716 : FcLB (evalCNF [[8], [3, 7], [7, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_715

theorem s_COVER_Q3_717 : FcLB (evalCNF [[0], [8], [3, 7], [7, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_716

theorem s_COVER_Q3_718 : FcLB (evalCNF [[7], [2, 8], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_144

theorem s_COVER_Q3_719 : FcLB (evalCNF [[0], [7], [2, 8], [8, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_718

theorem s_COVER_Q3_720 : FcLB (evalCNF [[0, 2], [2, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_721 : FcLB (evalCNF [[10], [0, 2], [2, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_720

theorem s_COVER_Q3_722 : FcLB (evalCNF [[3], [10], [0, 2], [2, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_721

theorem s_COVER_Q3_723 : FcLB (evalCNF [[0, 3], [3, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_724 : FcLB (evalCNF [[10], [0, 3], [3, 7]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_723

theorem s_COVER_Q3_725 : FcLB (evalCNF [[2], [10], [0, 3], [3, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_724

theorem s_COVER_Q3_726 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 0 false = [[2], [3], [7, 10], [8, 10]] := rfl
  have hn0_0 : isNormCNF [[2], [3], [7, 10], [8, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 0 true = [[2, 8], [3, 7], [7, 10], [8, 10]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 2 false = [[0], [8], [3, 7], [7, 10]] := rfl
  have hn0_2 : isNormCNF [[0], [8], [3, 7], [7, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 2 true = [[0, 3], [3, 7], [7, 10], [8, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [3, 7], [7, 10], [8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 3 false = [[0], [7], [2, 8], [8, 10]] := rfl
  have hn0_3 : isNormCNF [[0], [7], [2, 8], [8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 3 true = [[0, 2], [2, 8], [7, 10], [8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 8], [7, 10], [8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 7 false = [[3], [10], [0, 2], [2, 8]] := rfl
  have hn0_7 : isNormCNF [[3], [10], [0, 2], [2, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 7 true = [[0, 2], [0, 3], [2, 8], [8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 3], [2, 8], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 8 false = [[2], [10], [0, 3], [3, 7]] := rfl
  have hn0_8 : isNormCNF [[2], [10], [0, 3], [3, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 8 true = [[0, 2], [0, 3], [3, 7], [7, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [0, 3], [3, 7], [7, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 10 false = [[7], [8], [0, 2], [0, 3]] := rfl
  have hn0_10 : isNormCNF [[7], [8], [0, 2], [0, 3]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 10 true = [[0, 2], [0, 3], [2, 8], [3, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_708 rfl (le_of_ble rfl) s_COVER_Q3_709) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_710) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_709) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_709)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_708 rfl (le_of_ble rfl) s_COVER_Q3_709) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_711) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_709) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_709)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_708 rfl (le_of_ble rfl) s_COVER_Q3_709) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_712) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_709) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_709)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_708 rfl (le_of_ble rfl) s_COVER_Q3_709) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_713) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_709) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_709)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_708 rfl (le_of_ble rfl) s_COVER_Q3_709) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_714) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_709) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_709)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_717 rfl (le_of_ble rfl) s_COVER_Q3_710) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_711) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_710) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_710)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_717 rfl (le_of_ble rfl) s_COVER_Q3_710) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_712) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_710) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_710)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_717 rfl (le_of_ble rfl) s_COVER_Q3_710) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_713) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_710) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_710)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_717 rfl (le_of_ble rfl) s_COVER_Q3_710) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_714) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_710) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_710)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_719 rfl (le_of_ble rfl) s_COVER_Q3_711) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_712) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_711) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_711)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_719 rfl (le_of_ble rfl) s_COVER_Q3_711) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_713) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_711) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_711)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_719 rfl (le_of_ble rfl) s_COVER_Q3_711) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_714) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_711) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_711)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_722 rfl (le_of_ble rfl) s_COVER_Q3_712) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_713) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_712) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_712)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_722 rfl (le_of_ble rfl) s_COVER_Q3_712) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_714) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_712) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_712)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_725 rfl (le_of_ble rfl) s_COVER_Q3_713) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_714) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_713) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_713)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_727 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 7], [8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_726

theorem s_COVER_Q3_728 : FcLB (evalCNF [[0, 2], [0, 3], [3, 7], [8, 10], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_727

theorem s_COVER_Q3_729 : FcLB (evalCNF [[6], [0, 2], [0, 3], [3, 7], [8, 10], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_728

theorem s_COVER_Q3_730 : FcLB (evalCNF [[0, 2], [0, 3], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_705

theorem s_COVER_Q3_731 : FcLB (evalCNF [[0, 2], [0, 3], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_704

theorem s_COVER_Q3_732 : FcLB (evalCNF [[5], [0, 2], [0, 3], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_731

theorem s_COVER_Q3_733 : FcLB (evalCNF [[0, 2], [0, 3], [8, 10], [2, 8, 9], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_728

theorem s_COVER_Q3_734 : FcLB (evalCNF [[5, 6], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_735 : FcLB (evalCNF [[3], [5, 6], [6, 11], [8, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_734

theorem s_COVER_Q3_736 : FcLB (evalCNF [[2], [3], [5, 6], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_735

theorem s_COVER_Q3_737 : FcLB (evalCNF [[6, 11], [8, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_738 : FcLB (evalCNF [[5], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_737

theorem s_COVER_Q3_739 : FcLB (evalCNF [[3, 5], [5, 6], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_738 s_COVER_Q3_734

theorem s_COVER_Q3_740 : FcLB (evalCNF [[2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_739

theorem s_COVER_Q3_741 : FcLB (evalCNF [[0, 3], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_739

theorem s_COVER_Q3_742 : FcLB (evalCNF [[5, 6], [6, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_743 : FcLB (evalCNF [[8], [5, 6], [6, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_742

theorem s_COVER_Q3_744 : FcLB (evalCNF [[2, 8], [5, 6], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_743 s_COVER_Q3_734

theorem s_COVER_Q3_745 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [6, 11], [8, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_744

theorem s_COVER_Q3_746 : FcLB (evalCNF [[2], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_737

theorem s_COVER_Q3_747 : FcLB (evalCNF [[0, 2], [2, 8], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_746 s_COVER_Q3_136

theorem s_COVER_Q3_748 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [6, 11], [8, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_747

theorem s_COVER_Q3_749 : FcLB (evalCNF [[2, 8], [8, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
