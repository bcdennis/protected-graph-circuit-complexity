import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3
import FcKernel.Certs.M8_rim_p_c4
import FcKernel.Certs.M8_rim_p_c5
import FcKernel.Certs.M8_rim_p_c6
import FcKernel.Certs.M8_rim_p_c7
import FcKernel.Certs.M8_rim_p_c8
import FcKernel.Certs.M8_rim_p_c9
import FcKernel.Certs.M8_rim_p_c10
import FcKernel.Certs.M8_rim_p_c11
import FcKernel.Certs.M8_rim_p_c12
import FcKernel.Certs.M8_rim_p_c13

namespace FcKernel.Certs

theorem s_M8_rim_p_3500 : FcLB (evalCNF [[6, 12], [11, 15]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2471

theorem s_M8_rim_p_3501 : FcLB (evalCNF [[16], [6, 12], [11, 15]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3500

theorem s_M8_rim_p_3502 : FcLB (evalCNF [[6, 12], [8, 16], [11, 15], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3487 s_M8_rim_p_3499 s_M8_rim_p_3490 s_M8_rim_p_3501 s_M8_rim_p_3495

theorem s_M8_rim_p_3503 : FcLB (evalCNF [[6, 12], [8, 16], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3502

theorem s_M8_rim_p_3504 : FcLB (evalCNF [[6, 12], [8, 16], [9, 10], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3503

theorem s_M8_rim_p_3505 : FcLB (evalCNF [[15], [6, 12], [8, 16], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3487

theorem s_M8_rim_p_3506 : FcLB (evalCNF [[6, 12], [8, 16], [14, 15], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3505

theorem s_M8_rim_p_3507 : FcLB (evalCNF [[10], [6, 12], [8, 16], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3506

theorem s_M8_rim_p_3508 : FcLB (evalCNF [[9], [6, 12], [8, 16], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3487

theorem s_M8_rim_p_3509 : FcLB (evalCNF [[6, 12], [8, 16], [9, 10], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3508

theorem s_M8_rim_p_3510 : FcLB (evalCNF [[15], [6, 12], [8, 16], [9, 10], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3509

theorem s_M8_rim_p_3511 : FcLB (evalCNF [[6, 12], [8, 16], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3512 : FcLB (evalCNF [[10], [6, 12], [8, 16], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3511

theorem s_M8_rim_p_3513 : FcLB (evalCNF [[10], [15], [6, 12], [8, 16], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3512

theorem s_M8_rim_p_3514 : FcLB (evalCNF [[6, 12], [8, 16], [9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3498 s_M8_rim_p_3504 s_M8_rim_p_3507 s_M8_rim_p_3510 s_M8_rim_p_3513

theorem s_M8_rim_p_3515 : FcLB (evalCNF [[6, 12], [8, 16], [9, 10], [14, 15], [2, 8, 9], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3486 s_M8_rim_p_3514

theorem s_M8_rim_p_3516 : FcLB (evalCNF [[6, 12], [8, 16], [14, 15], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3515

theorem s_M8_rim_p_3517 : FcLB (evalCNF [[6, 12], [14, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3516

theorem s_M8_rim_p_3518 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_517

theorem s_M8_rim_p_3519 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3518

theorem s_M8_rim_p_3520 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2592

theorem s_M8_rim_p_3521 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [12, 17], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3520

theorem s_M8_rim_p_3522 : FcLB (evalCNF [[15], [8, 16], [8, 17], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_494

theorem s_M8_rim_p_3523 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [14, 15], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3522

theorem s_M8_rim_p_3524 : FcLB (evalCNF [[10], [8, 16], [8, 17], [12, 17], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3523

theorem s_M8_rim_p_3525 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [12, 17], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_495

theorem s_M8_rim_p_3526 : FcLB (evalCNF [[15], [8, 16], [8, 17], [10, 18], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3525

theorem s_M8_rim_p_3527 : FcLB (evalCNF [[10], [15], [8, 16], [8, 17], [12, 17], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3522

theorem s_M8_rim_p_3528 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3519 s_M8_rim_p_3521 s_M8_rim_p_3524 s_M8_rim_p_3526 s_M8_rim_p_3527

theorem s_M8_rim_p_3529 : FcLB (evalCNF [[10, 18], [14, 15]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1757

theorem s_M8_rim_p_3530 : FcLB (evalCNF [[11], [10, 18], [14, 15]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3529

theorem s_M8_rim_p_3531 : FcLB (evalCNF [[10, 18], [11, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2438

theorem s_M8_rim_p_3532 : FcLB (evalCNF [[15], [10, 18], [11, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3531

theorem s_M8_rim_p_3533 : FcLB (evalCNF [[11], [15], [10, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2295

theorem s_M8_rim_p_3534 : FcLB (evalCNF [[10, 18], [11, 16], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1141 s_M8_rim_p_2115 s_M8_rim_p_3530 s_M8_rim_p_3532 s_M8_rim_p_3533

theorem s_M8_rim_p_3535 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3534

theorem s_M8_rim_p_3536 : FcLB (evalCNF [[10, 18], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3535

theorem s_M8_rim_p_3537 : FcLB (evalCNF [[10, 18], [11, 12]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2428

theorem s_M8_rim_p_3538 : FcLB (evalCNF [[15], [10, 18], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3537

theorem s_M8_rim_p_3539 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1141 s_M8_rim_p_1796 s_M8_rim_p_3530 s_M8_rim_p_3538 s_M8_rim_p_3533

theorem s_M8_rim_p_3540 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3539

theorem s_M8_rim_p_3541 : FcLB (evalCNF [[8, 16], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3540

theorem s_M8_rim_p_3542 : FcLB (evalCNF [[12], [10, 18], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1141

theorem s_M8_rim_p_3543 : FcLB (evalCNF [[10, 18], [12, 17], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3542

theorem s_M8_rim_p_3544 : FcLB (evalCNF [[16], [10, 18], [12, 17], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3543

theorem s_M8_rim_p_3545 : FcLB (evalCNF [[8], [10, 18], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1141

theorem s_M8_rim_p_3546 : FcLB (evalCNF [[8, 16], [10, 18], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3545

theorem s_M8_rim_p_3547 : FcLB (evalCNF [[12], [8, 16], [10, 18], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3546

theorem s_M8_rim_p_3548 : FcLB (evalCNF [[16], [10, 18], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1444

theorem s_M8_rim_p_3549 : FcLB (evalCNF [[12], [16], [10, 18], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3548

theorem s_M8_rim_p_3550 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3536 s_M8_rim_p_3541 s_M8_rim_p_3544 s_M8_rim_p_3547 s_M8_rim_p_3549

theorem s_M8_rim_p_3551 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [14, 15], [2, 8, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3528 s_M8_rim_p_3550

theorem s_M8_rim_p_3552 : FcLB (evalCNF [[10, 18], [12, 17], [14, 15], [1, 8, 16], [2, 8, 17], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3551

theorem s_M8_rim_p_3553 : FcLB (evalCNF [[10, 18], [14, 15], [1, 8, 16], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3552

theorem s_M8_rim_p_3554 : FcLB (evalCNF [[6, 12], [9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3469

theorem s_M8_rim_p_3555 : FcLB (evalCNF [[6], [9, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1752

theorem s_M8_rim_p_3556 : FcLB (evalCNF [[6, 12], [9, 10], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3555

theorem s_M8_rim_p_3557 : FcLB (evalCNF [[16], [6, 12], [9, 10], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3556

theorem s_M8_rim_p_3558 : FcLB (evalCNF [[1, 16], [6, 12], [9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3468 s_M8_rim_p_3554 s_M8_rim_p_3473 s_M8_rim_p_3557 s_M8_rim_p_3479

theorem s_M8_rim_p_3559 : FcLB (evalCNF [[1, 16], [6, 12], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3558

theorem s_M8_rim_p_3560 : FcLB (evalCNF [[6, 12], [14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3559

theorem s_M8_rim_p_3561 : FcLB (evalCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3560

theorem s_M8_rim_p_3562 : FcLB (evalCNF [[9, 10], [10, 11], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3283

theorem s_M8_rim_p_3563 : FcLB (evalCNF [[10, 11], [1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3562

theorem s_M8_rim_p_3564 : FcLB (evalCNF [[1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3563

theorem s_M8_rim_p_3565 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [2, 8, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2630 s_M8_rim_p_2637

theorem s_M8_rim_p_3566 : FcLB (evalCNF [[11, 15], [12, 17], [1, 8, 16], [2, 8, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3565

theorem s_M8_rim_p_3567 : FcLB (evalCNF [[11, 15], [1, 8, 16], [2, 8, 17], [6, 12, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3566

theorem s_M8_rim_p_3568 : FcLB (evalCNF [[1, 8, 16], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3567

theorem s_M8_rim_p_3569 : FcLB (evalCNF [[14, 15], [1, 8, 16], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3568

theorem s_M8_rim_p_3570 : FcLB (evalCNF [[14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3569

theorem s_M8_rim_p_3571 : FcLB (evalCNF [[8], [11], [9, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_503

theorem s_M8_rim_p_3572 : FcLB (evalCNF [[10], [16], [8, 9]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1619

theorem s_M8_rim_p_3573 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 false = [[9], [16], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 true = [[9, 10], [10, 11], [11, 16]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 false = [[8], [10], [11, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [11, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 true = [[8, 16], [10, 11], [11, 16]] := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 false = [[9], [11], [8, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 true = [[8, 9], [8, 16], [11, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [11, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 false = [[10], [16], [8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 true = [[8, 9], [8, 16], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 16], [9, 10]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 false = [[8], [11], [9, 10]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 10]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 true = [[8, 9], [9, 10], [10, 11]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2969 rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2970 rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3572 rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3571 rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2969 rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2969 rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2969 rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_449)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2970 rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3571 rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3571 rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3574 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11], [11, 16], [1, 8, 16]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3573

theorem s_M8_rim_p_3575 : FcLB (evalCNF [[9, 10], [10, 11], [11, 16], [1, 8, 16], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3574

theorem s_M8_rim_p_3576 : FcLB (evalCNF [[9, 10], [11, 16], [1, 8, 16], [2, 8, 9], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3575

theorem s_M8_rim_p_3577 : FcLB (evalCNF [[11, 16], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3576

theorem s_M8_rim_p_3578 : FcLB (evalCNF [[1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3577

theorem s_M8_rim_p_3579 : FcLB (evalCNF [[14, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3578

theorem s_M8_rim_p_3580 : FcLB (evalCNF [[14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3579

theorem s_M8_rim_p_3581 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12], [6, 12, 17]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1236

theorem s_M8_rim_p_3582 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [6, 12, 17], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3581

theorem s_M8_rim_p_3583 : FcLB (evalCNF [[9, 10], [11, 12], [6, 12, 17], [8, 9, 17], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3582

theorem s_M8_rim_p_3584 : FcLB (evalCNF [[11, 12], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3583

theorem s_M8_rim_p_3585 : FcLB (evalCNF [[6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3584

theorem s_M8_rim_p_3586 : FcLB (evalCNF [[14, 15], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3585

theorem s_M8_rim_p_3587 : FcLB (evalCNF [[14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3586

theorem s_M8_rim_p_3588 : FcLB (evalCNF [[8, 16], [12, 16], [6, 12, 17], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_129 s_M8_rim_p_131

theorem s_M8_rim_p_3589 : FcLB (evalCNF [[10], [8, 16], [12, 16], [6, 12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3588

theorem s_M8_rim_p_3590 : FcLB (evalCNF [[8, 16], [12, 16], [6, 12, 17]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2615

theorem s_M8_rim_p_3591 : FcLB (evalCNF [[8, 16], [12, 16], [6, 12, 17], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3428 s_M8_rim_p_3590

theorem s_M8_rim_p_3592 : FcLB (evalCNF [[8, 16], [9, 10], [12, 16], [6, 12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3591

theorem s_M8_rim_p_3593 : FcLB (evalCNF [[8, 16], [9, 10], [10, 15], [12, 16], [6, 12, 17], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3589 s_M8_rim_p_3592

theorem s_M8_rim_p_3594 : FcLB (evalCNF [[8, 16], [9, 10], [10, 15], [12, 16], [6, 12, 17], [2, 8, 9, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3593

theorem s_M8_rim_p_3595 : FcLB (evalCNF [[9, 10], [10, 15], [12, 16], [1, 8, 16], [6, 12, 17], [2, 8, 9, 17]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3594

theorem s_M8_rim_p_3596 : FcLB (evalCNF [[10, 15], [12, 16], [1, 8, 16], [6, 12, 17], [9, 10, 18], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3595

theorem s_M8_rim_p_3597 : FcLB (evalCNF [[10, 15], [12, 16], [14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3596

theorem s_M8_rim_p_3598 : FcLB (evalCNF [[8, 16], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3328

theorem s_M8_rim_p_3599 : FcLB (evalCNF [[1, 8, 16], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3598

theorem s_M8_rim_p_3600 : FcLB (evalCNF [[14, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3599

theorem s_M8_rim_p_3601 : FcLB (evalCNF [[8, 16], [12, 17], [8, 9, 17], [11, 12, 16]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_129 s_M8_rim_p_501

theorem s_M8_rim_p_3602 : FcLB (evalCNF [[8, 16], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_509

theorem s_M8_rim_p_3603 : FcLB (evalCNF [[17], [8, 16], [9, 10]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3602

theorem s_M8_rim_p_3604 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3351 s_M8_rim_p_1208 s_M8_rim_p_3603 s_M8_rim_p_1213 s_M8_rim_p_1214

theorem s_M8_rim_p_3605 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3606 : FcLB (evalCNF [[16], [9, 10], [9, 17], [10, 11], [12, 17]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3605

theorem s_M8_rim_p_3607 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  have hn : isNormCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 8 false = [[16], [9, 10], [9, 17], [10, 11], [12, 17]] := rfl
  have hn0_8 : isNormCNF [[16], [9, 10], [9, 17], [10, 11], [12, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 8 true = [[9, 10], [10, 11], [12, 17], [11, 12, 16]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 11], [12, 17], [11, 12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 9 false = [[10], [8, 16], [8, 17], [12, 17], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[10], [8, 16], [8, 17], [12, 17], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 9 true = [[8, 16], [10, 11], [12, 17], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 11], [12, 17], [11, 12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 10 false = [[9], [11], [8, 16], [12, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 16], [12, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 10 true = [[8, 16], [12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 11 false = [[10], [8, 16], [12, 16], [12, 17], [8, 9, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [8, 16], [12, 16], [12, 17], [8, 9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 11 true = [[8, 16], [9, 10], [12, 17], [8, 9, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 12 false = [[17], [8, 16], [9, 10], [10, 11], [11, 16]] := rfl
  have hn0_12 : isNormCNF [[17], [8, 16], [9, 10], [10, 11], [11, 16]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 12 true = [[8, 16], [9, 10], [10, 11], [8, 9, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [9, 10], [10, 11], [8, 9, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 16 false = [[8], [9, 10], [10, 11], [11, 12], [12, 17]] := rfl
  have hn0_16 : isNormCNF [[8], [9, 10], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 16 true = [[9, 10], [10, 11], [12, 17], [8, 9, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 11], [12, 17], [8, 9, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 17 false = [[12], [8, 9], [8, 16], [9, 10], [10, 11]] := rfl
  have hr1_17 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 17 true = [[8, 16], [9, 10], [10, 11], [11, 12, 16]] := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3606) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3606) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3606) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3601) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3606) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3606) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_495) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3601) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_525) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_513) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3604) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_513) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3604)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_513) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3604) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3601) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3601) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3601) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3608 : FcLB (evalCNF [[8, 16], [9, 10], [12, 16], [12, 17], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2616 s_M8_rim_p_512

theorem s_M8_rim_p_3609 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3608 s_M8_rim_p_511

theorem s_M8_rim_p_3610 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3607 s_M8_rim_p_3609

theorem s_M8_rim_p_3611 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3610

theorem s_M8_rim_p_3612 : FcLB (evalCNF [[8, 16], [9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3611

theorem s_M8_rim_p_3613 : FcLB (evalCNF [[9, 10], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3612

theorem s_M8_rim_p_3614 : FcLB (evalCNF [[9, 10], [14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3613

theorem s_M8_rim_p_3615 : FcLB (evalCNF [[8, 16], [10, 11], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3386

theorem s_M8_rim_p_3616 : FcLB (evalCNF [[8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3615

theorem s_M8_rim_p_3617 : FcLB (evalCNF [[8, 16], [14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3616

theorem s_M8_rim_p_3618 : FcLB (evalCNF [[10, 11], [12, 17], [1, 8, 16], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3283

theorem s_M8_rim_p_3619 : FcLB (evalCNF [[12, 17], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3618

theorem s_M8_rim_p_3620 : FcLB (evalCNF [[12, 17], [14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3619

theorem s_M8_rim_p_3621 : FcLB (evalCNF [[8, 16], [9, 18], [12, 17], [11, 12, 16], [2, 8, 9, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3456

theorem s_M8_rim_p_3622 : FcLB (evalCNF [[9, 18], [12, 17], [1, 8, 16], [11, 12, 16], [2, 8, 9, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3621

theorem s_M8_rim_p_3623 : FcLB (evalCNF [[9, 18], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3622

theorem s_M8_rim_p_3624 : FcLB (evalCNF [[1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3623

theorem s_M8_rim_p_3625 : FcLB (evalCNF [[15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3624

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3626 : FcLB (evalCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 17 :=
  have hn : isNormCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_1 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 1 false = [[8, 16], [14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_1 : isNormCNF [[8, 16], [14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_1 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 1 true = [[14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_1 : isNormCNF [[14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_2 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 2 false = [[14, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_2 : isNormCNF [[14, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_2 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 2 true = [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_2 : isNormCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_6 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 6 false = [[12, 17], [14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hr1_6 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 6 true = [[14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_6 : isNormCNF [[14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_8 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 8 false = [[1, 16], [14, 15], [2, 9, 17], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_8 : isNormCNF [[1, 16], [14, 15], [2, 9, 17], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_8 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 8 true = [[14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_8 : isNormCNF [[14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 9 false = [[10, 18], [14, 15], [1, 8, 16], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[10, 18], [14, 15], [1, 8, 16], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 9 true = [[14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 10 false = [[9, 18], [11, 15], [14, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_10 : isNormCNF [[9, 18], [11, 15], [14, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_10 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 10 true = [[14, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_10 : isNormCNF [[14, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_11 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 11 false = [[10, 15], [12, 16], [14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [2, 8, 9, 17]] := rfl
  have hn0_11 : isNormCNF [[10, 15], [12, 16], [14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [2, 8, 9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 11 true = [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [2, 8, 9, 17]] := rfl
  have hn1_11 : isNormCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [2, 8, 9, 17]] = true := rfl
  have hr0_12 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 12 false = [[6, 17], [11, 16], [14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17]] := rfl
  have hn0_12 : isNormCNF [[6, 17], [11, 16], [14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17]] = true := rfl
  have hr1_12 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 12 true = [[14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17]] := rfl
  have hn1_12 : isNormCNF [[14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17]] = true := rfl
  have hr0_14 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 14 false = [[15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_14 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 14 true = [[1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_15 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 15 false = [[14], [10, 11], [1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [10, 11], [1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_15 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 15 true = [[1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_15 : isNormCNF [[1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_16 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 16 false = [[1, 8], [11, 12], [14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 8], [11, 12], [14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17]] = true := rfl
  have hr1_16 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 16 true = [[14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17]] := rfl
  have hn1_16 : isNormCNF [[14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17]] = true := rfl
  have hr0_17 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 17 false = [[6, 12], [14, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_17 : isNormCNF [[6, 12], [14, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 17 true = [[14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_18 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 18 false = [[9, 10], [14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_18 : isNormCNF [[9, 10], [14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_18 : restrictCNF [[14, 15], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 18 true = [[14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_18 : isNormCNF [[14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn0_1 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn1_1 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km2_d2 hn hn1_1 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km4 hn hn1_1 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3617) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3587)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn0_1 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570) (fg_km2_d2 hn hn1_1 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn1_1 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3561) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3561)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3561) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3561)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3561) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3561)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn0_2 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn1_2 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3561) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3561)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km2_d2 hn hn1_2 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3561)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_3600) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3561) (fg_km4 hn hn1_2 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn0_2 hr0_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570) (fg_km2_d2 hn hn1_2 hr1_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn1_2 hr1_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km4 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn1_18 hr0_6 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3620) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580) (fg_km1_d2 hn hn1_18 hr1_6 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3580)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3597) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km3 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km4 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517) (fg_km3 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3483)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3597) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km4 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570) (fg_km2_d1 hn hr0_18 rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3553)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3597) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463) (fg_km2_d1 hn hr0_18 rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3463)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3597) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3597) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km4 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3597) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3597) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517) (fg_km4 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km4 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_M8_rim_p_3564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3625) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3564)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3517) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3384) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3614) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3570)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3627 : FcLB (evalCNF [[14, 15], [1, 8, 16], [6, 12, 17], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 19 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3366 s_M8_rim_p_3626

theorem s_M8_rim_p_3628 : FcLB (evalCNF [[14, 15], [1, 8, 16], [6, 12, 17], [7, 14, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [3, 9, 10, 18]]) 20 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3627

theorem s_M8_rim_p_3629 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [6, 12, 17], [7, 14, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [3, 9, 10, 18]]) 21 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3628

theorem s_M8_rim_p_3630 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3368

theorem s_M8_rim_p_3631 : FcLB (evalCNF [[8, 16], [9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3630

theorem s_M8_rim_p_3632 : FcLB (evalCNF [[8, 16], [9, 10], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3631

theorem s_M8_rim_p_3633 : FcLB (evalCNF [[8, 16], [9, 10], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1218 s_M8_rim_p_3351 s_M8_rim_p_1278 s_M8_rim_p_3356 s_M8_rim_p_1284

theorem s_M8_rim_p_3634 : FcLB (evalCNF [[14], [8, 16], [9, 10], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3633

theorem s_M8_rim_p_3635 : FcLB (evalCNF [[8, 16], [9, 10], [13, 14], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3633

theorem s_M8_rim_p_3636 : FcLB (evalCNF [[8, 16], [9, 10], [13, 14], [13, 17], [14, 15], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3634 s_M8_rim_p_3635

theorem s_M8_rim_p_3637 : FcLB (evalCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3636

theorem s_M8_rim_p_3638 : FcLB (evalCNF [[8, 16], [9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3361

theorem s_M8_rim_p_3639 : FcLB (evalCNF [[10, 15], [14, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_3640 : FcLB (evalCNF [[9], [10, 15], [14, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3639

theorem s_M8_rim_p_3641 : FcLB (evalCNF [[9], [13], [10, 15], [14, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3640

theorem s_M8_rim_p_3642 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 9 false = [[10], [17], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[10], [17], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 9 true = [[10, 15], [13, 14], [13, 17], [14, 15]] := rfl
  have hn1_9 : isNormCNF [[10, 15], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 10 false = [[9], [15], [13, 14], [13, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [15], [13, 14], [13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 10 true = [[9, 17], [13, 14], [13, 17], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 13 false = [[14], [17], [9, 10], [10, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [17], [9, 10], [10, 15]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 13 true = [[9, 10], [9, 17], [10, 15], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 17], [10, 15], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 14 false = [[13], [15], [9, 10], [9, 17]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [9, 10], [9, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 14 true = [[9, 10], [9, 17], [10, 15], [13, 17]] := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 15 false = [[10], [14], [9, 17], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[10], [14], [9, 17], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 15 true = [[9, 10], [9, 17], [13, 14], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 17], [13, 14], [13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 17 false = [[9], [13], [10, 15], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [13], [10, 15], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 17 true = [[9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_279 rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_282 rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_272)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_279 rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_282 rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_272)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_282 rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_272)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_279 rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_276 rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_270)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3641 rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_279 rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_279 rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_216)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3641 rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3643 : FcLB (evalCNF [[9, 10], [9, 17], [13, 14], [13, 17], [14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3642

theorem s_M8_rim_p_3644 : FcLB (evalCNF [[9, 10], [9, 17], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3643

theorem s_M8_rim_p_3645 : FcLB (evalCNF [[9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3644

theorem s_M8_rim_p_3646 : FcLB (evalCNF [[13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1327

theorem s_M8_rim_p_3647 : FcLB (evalCNF [[9, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3646

theorem s_M8_rim_p_3648 : FcLB (evalCNF [[8, 16], [12, 16], [12, 13, 17]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2615

theorem s_M8_rim_p_3649 : FcLB (evalCNF [[8, 16], [12, 16], [8, 9, 17], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_139 s_M8_rim_p_3648

theorem s_M8_rim_p_3650 : FcLB (evalCNF [[14], [8, 16], [12, 16], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3649

theorem s_M8_rim_p_3651 : FcLB (evalCNF [[8, 16], [12, 16], [13, 14], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_132

theorem s_M8_rim_p_3652 : FcLB (evalCNF [[8, 16], [12, 16], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3650 s_M8_rim_p_3651

theorem s_M8_rim_p_3653 : FcLB (evalCNF [[8, 16], [13, 14], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3652

theorem s_M8_rim_p_3654 : FcLB (evalCNF [[13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1261

theorem s_M8_rim_p_3655 : FcLB (evalCNF [[8, 16], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3654

theorem s_M8_rim_p_3656 : FcLB (evalCNF [[8, 16], [9, 10], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3307

theorem s_M8_rim_p_3657 : FcLB (evalCNF [[8, 16], [9, 10], [13, 14], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3656

theorem s_M8_rim_p_3658 : FcLB (evalCNF [[16], [9, 10], [9, 17], [13, 14], [13, 17], [14, 15], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3643

theorem s_M8_rim_p_3659 : FcLB (evalCNF [[9, 10], [11, 16], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2177 s_M8_rim_p_791 s_M8_rim_p_2309 s_M8_rim_p_794 s_M8_rim_p_787

theorem s_M8_rim_p_3660 : FcLB (evalCNF [[13], [9, 10], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3659

theorem s_M8_rim_p_3661 : FcLB (evalCNF [[9, 10], [11, 16], [13, 14], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3659

theorem s_M8_rim_p_3662 : FcLB (evalCNF [[9, 10], [11, 16], [13, 14], [13, 17], [14, 15], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3660 s_M8_rim_p_3661

theorem s_M8_rim_p_3663 : FcLB (evalCNF [[8, 16], [9, 10], [11, 16], [13, 14], [13, 17], [14, 15], [8, 9, 17], [10, 11, 15]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3658 s_M8_rim_p_3662

theorem s_M8_rim_p_3664 : FcLB (evalCNF [[8, 16], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_250

theorem s_M8_rim_p_3665 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [14, 15]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1322 s_M8_rim_p_44

theorem s_M8_rim_p_3666 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16], [14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3665

theorem s_M8_rim_p_3667 : FcLB (evalCNF [[16], [10, 15], [12, 13], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_249

theorem s_M8_rim_p_3668 : FcLB (evalCNF [[9], [16], [10, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3667

theorem s_M8_rim_p_3669 : FcLB (evalCNF [[8], [12, 13], [12, 16], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_17

theorem s_M8_rim_p_3670 : FcLB (evalCNF [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3669

theorem s_M8_rim_p_3671 : FcLB (evalCNF [[14], [8, 9], [8, 16], [9, 10], [10, 15]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_51

theorem s_M8_rim_p_3672 : FcLB (evalCNF [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3671

theorem s_M8_rim_p_3673 : FcLB (evalCNF [[16], [8, 9], [9, 10], [10, 15], [14, 15]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_44

theorem s_M8_rim_p_3674 : FcLB (evalCNF [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3673

theorem s_M8_rim_p_3675 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3676 : FcLB (evalCNF [[13], [8, 9], [8, 16], [9, 10], [12, 16]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3675

theorem s_M8_rim_p_3677 : FcLB (evalCNF [[13], [15], [8, 9], [8, 16], [9, 10], [12, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3676

theorem s_M8_rim_p_3678 : FcLB (evalCNF [[9], [8, 16], [12, 13], [12, 16], [13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_12

theorem s_M8_rim_p_3679 : FcLB (evalCNF [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3678

theorem s_M8_rim_p_3680 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 8 false = [[9], [16], [10, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 8 true = [[9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 9 false = [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 9 true = [[8, 16], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 10 false = [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 10 true = [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 12 false = [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 12 true = [[8, 9], [8, 16], [9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 13 false = [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 13 true = [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 14 false = [[13], [15], [8, 9], [8, 16], [9, 10], [12, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 9], [8, 16], [9, 10], [12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 14 true = [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 15 false = [[10], [14], [8, 9], [8, 16], [12, 13], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[10], [14], [8, 9], [8, 16], [12, 13], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 15 true = [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16], [13, 14]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 16 false = [[8], [12], [9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 16 true = [[8, 9], [9, 10], [10, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 12, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3668 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3668 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3668 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3668 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3668 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3668 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3668 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3679 rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3674 rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_34)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3670 rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3677 rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3670 rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_48 rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3679 rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3679 rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3679 rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3679 rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3679 rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_29)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3674 rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_34)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3677 rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3674 rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_34)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_48 rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3677 rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3672 rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_48 rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3677 rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_39)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_48 rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_48 rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3681 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3680

theorem s_M8_rim_p_3682 : FcLB (evalCNF [[14], [8, 16], [9, 10], [12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3610

theorem s_M8_rim_p_3683 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3684 : FcLB (evalCNF [[10, 15], [13, 14], [13, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3685 : FcLB (evalCNF [[9, 10], [9, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_3686 : FcLB (evalCNF [[15], [9, 10], [9, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3685

theorem s_M8_rim_p_3687 : FcLB (evalCNF [[13], [15], [9, 10], [9, 17]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3686

theorem s_M8_rim_p_3688 : FcLB (evalCNF [[13, 14], [14, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_3689 : FcLB (evalCNF [[17], [13, 14], [14, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3688

theorem s_M8_rim_p_3690 : FcLB (evalCNF [[10], [17], [13, 14], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3689

theorem s_M8_rim_p_3691 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 9 false = [[10], [17], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[10], [17], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 9 true = [[10, 15], [13, 14], [13, 17], [14, 15]] := rfl
  have hn1_9 : isNormCNF [[10, 15], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 10 false = [[9], [15], [13, 14], [13, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [15], [13, 14], [13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 10 true = [[9, 17], [13, 14], [13, 17], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 13 false = [[14], [17], [9, 10], [10, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [17], [9, 10], [10, 15]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 13 true = [[9, 10], [9, 17], [10, 15], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 17], [10, 15], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 14 false = [[13], [15], [9, 10], [9, 17]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [9, 10], [9, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 14 true = [[9, 10], [9, 17], [10, 15], [13, 17]] := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 15 false = [[10], [14], [9, 17], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[10], [14], [9, 17], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 15 true = [[9, 10], [9, 17], [13, 14], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 17], [13, 14], [13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 17 false = [[9], [13], [10, 15], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [13], [10, 15], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 17 true = [[9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3690 rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3690 rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3687 rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3690 rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3690 rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_282 rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_272)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3687 rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_282 rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_272)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3641 rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3687 rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_285 rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3641 rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3687 rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3687 rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3641 rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3692 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [13, 14], [14, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3691

theorem s_M8_rim_p_3693 : FcLB (evalCNF [[9, 10], [9, 17], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3692

theorem s_M8_rim_p_3694 : FcLB (evalCNF [[16], [9, 10], [9, 17], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3693

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3695 : FcLB (evalCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 14 :=
  have hn : isNormCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 8 false = [[16], [9, 10], [9, 17], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] := rfl
  have hn0_8 : isNormCNF [[16], [9, 10], [9, 17], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 8 true = [[9, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 9 false = [[10], [8, 16], [8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [8, 16], [8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 9 true = [[8, 16], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 10 false = [[9], [8, 16], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [8, 16], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 10 true = [[8, 16], [13, 14], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [13, 14], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 11 false = [[8, 16], [9, 10], [10, 15], [12, 16], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]] := rfl
  have hr1_11 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 11 true = [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]] := rfl
  have hr0_12 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 12 false = [[8, 16], [9, 10], [11, 16], [13, 14], [13, 17], [14, 15], [8, 9, 17], [10, 11, 15]] := rfl
  have hn0_12 : isNormCNF [[8, 16], [9, 10], [11, 16], [13, 14], [13, 17], [14, 15], [8, 9, 17], [10, 11, 15]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 12 true = [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 13 false = [[14], [8, 16], [9, 10], [12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[14], [8, 16], [9, 10], [12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 13 true = [[8, 16], [9, 10], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [9, 10], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 14 false = [[13], [15], [8, 16], [9, 10], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 16], [9, 10], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 14 true = [[8, 16], [9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 15 false = [[14], [8, 16], [9, 10], [10, 11], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [8, 16], [9, 10], [10, 11], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 15 true = [[8, 16], [9, 10], [13, 14], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [9, 10], [13, 14], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 16 false = [[8], [9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] := rfl
  have hn0_16 : isNormCNF [[8], [9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 16 true = [[9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 17 false = [[8, 9], [8, 16], [9, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_17 : isNormCNF [[8, 9], [8, 16], [9, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 17 true = [[8, 16], [9, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [9, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3694) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3647)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3655) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3638) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3655) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3638)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3645) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3645)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3681) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3681) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3655)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3653)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_57) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3637)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3682) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3638)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3645)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3681) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3663)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3682) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3638) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3632) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3638)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3645) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3645)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3681) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3682) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3681) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3632)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3645) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3645)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3681) (fg_km4 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3681) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3681) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3638)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2975) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3657)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3681) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3681) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3645)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3696 : FcLB (evalCNF [[8, 16], [13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3695

theorem s_M8_rim_p_3697 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1821

theorem s_M8_rim_p_3698 : FcLB (evalCNF [[9, 17], [10, 11], [3, 9, 10], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3697

theorem s_M8_rim_p_3699 : FcLB (evalCNF [[10, 11], [3, 9, 10], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3698

theorem s_M8_rim_p_3700 : FcLB (evalCNF [[3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3699

theorem s_M8_rim_p_3701 : FcLB (evalCNF [[15], [3, 10]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2311

theorem s_M8_rim_p_3702 : FcLB (evalCNF [[3, 10], [14, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3701

theorem s_M8_rim_p_3703 : FcLB (evalCNF [[11], [3, 10], [14, 15]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3702

theorem s_M8_rim_p_3704 : FcLB (evalCNF [[3, 10], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1472 s_M8_rim_p_2450 s_M8_rim_p_1474 s_M8_rim_p_3703 s_M8_rim_p_1477

theorem s_M8_rim_p_3705 : FcLB (evalCNF [[17], [3, 10], [11, 12], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3704

theorem s_M8_rim_p_3706 : FcLB (evalCNF [[3, 10], [8, 17], [11, 12], [14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3705

theorem s_M8_rim_p_3707 : FcLB (evalCNF [[3, 10], [8, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3706

theorem s_M8_rim_p_3708 : FcLB (evalCNF [[8, 17], [11, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3709 : FcLB (evalCNF [[10], [8, 17], [11, 12], [12, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3708

theorem s_M8_rim_p_3710 : FcLB (evalCNF [[8, 17], [10, 11], [11, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3711 : FcLB (evalCNF [[3, 10], [8, 17], [10, 11], [11, 12], [12, 17]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3709 s_M8_rim_p_3710

theorem s_M8_rim_p_3712 : FcLB (evalCNF [[3, 10], [8, 17], [11, 12], [12, 17], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3711

theorem s_M8_rim_p_3713 : FcLB (evalCNF [[3, 10], [8, 17], [11, 12], [10, 11, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3712

theorem s_M8_rim_p_3714 : FcLB (evalCNF [[3, 10], [8, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3713

theorem s_M8_rim_p_3715 : FcLB (evalCNF [[8, 17], [13, 14], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3716 : FcLB (evalCNF [[11, 12], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_625

theorem s_M8_rim_p_3717 : FcLB (evalCNF [[17], [11, 12], [13, 14]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3716

theorem s_M8_rim_p_3718 : FcLB (evalCNF [[13], [8, 17]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_345

theorem s_M8_rim_p_3719 : FcLB (evalCNF [[8, 17], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3718

theorem s_M8_rim_p_3720 : FcLB (evalCNF [[12], [8, 17], [13, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3719

theorem s_M8_rim_p_3721 : FcLB (evalCNF [[12], [17], [13, 14]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_356

theorem s_M8_rim_p_3722 : FcLB (evalCNF [[8, 17], [11, 12], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1249 s_M8_rim_p_3715 s_M8_rim_p_3717 s_M8_rim_p_3720 s_M8_rim_p_3721

theorem s_M8_rim_p_3723 : FcLB (evalCNF [[3], [8, 17], [11, 12], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3722

theorem s_M8_rim_p_3724 : FcLB (evalCNF [[3, 10], [8, 17], [11, 12], [13, 14], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3723

theorem s_M8_rim_p_3725 : FcLB (evalCNF [[3, 10], [8, 17], [13, 14], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3724

theorem s_M8_rim_p_3726 : FcLB (evalCNF [[8, 17], [13, 14], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3727 : FcLB (evalCNF [[8, 17], [13, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1256

theorem s_M8_rim_p_3728 : FcLB (evalCNF [[12], [8, 17], [13, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3727

theorem s_M8_rim_p_3729 : FcLB (evalCNF [[8, 17], [12, 16], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3726 s_M8_rim_p_2822 s_M8_rim_p_3728 s_M8_rim_p_3269 s_M8_rim_p_3271

theorem s_M8_rim_p_3730 : FcLB (evalCNF [[15], [8, 17], [12, 16], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3729

theorem s_M8_rim_p_3731 : FcLB (evalCNF [[8, 17], [12, 16], [13, 14], [14, 15], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3729

theorem s_M8_rim_p_3732 : FcLB (evalCNF [[8, 17], [10, 15], [12, 16], [13, 14], [14, 15], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3730 s_M8_rim_p_3731

theorem s_M8_rim_p_3733 : FcLB (evalCNF [[3, 10], [8, 17], [10, 15], [12, 16], [13, 14], [14, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3732

theorem s_M8_rim_p_3734 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 false = [[12], [15], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 true = [[12, 13], [13, 14], [14, 15]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 false = [[11], [13], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 true = [[11, 15], [13, 14], [14, 15]] := rfl
  have hn1_12 : isNormCNF [[11, 15], [13, 14], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 false = [[12], [14], [11, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 true = [[11, 12], [11, 15], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 15], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 false = [[13], [15], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 true = [[11, 12], [11, 15], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 15], [12, 13]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 false = [[11], [14], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2516 rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_20)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2516 rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_20)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2516 rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_20)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2516 rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_20)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1268 rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1269 rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2515 rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1268 rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_943)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1268 rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_943)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2515 rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3735 : FcLB (evalCNF [[11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3734

theorem s_M8_rim_p_3736 : FcLB (evalCNF [[11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3735

theorem s_M8_rim_p_3737 : FcLB (evalCNF [[8, 17], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3736

theorem s_M8_rim_p_3738 : FcLB (evalCNF [[3], [8, 17], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3737

theorem s_M8_rim_p_3739 : FcLB (evalCNF [[3, 10], [8, 17], [11, 16], [13, 14], [13, 17], [14, 15], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2318

theorem s_M8_rim_p_3740 : FcLB (evalCNF [[8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3654

theorem s_M8_rim_p_3741 : FcLB (evalCNF [[3, 10], [10, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_21 s_M8_rim_p_22

theorem s_M8_rim_p_3742 : FcLB (evalCNF [[3, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3741

theorem s_M8_rim_p_3743 : FcLB (evalCNF [[3, 10], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3742

theorem s_M8_rim_p_3744 : FcLB (evalCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3743

theorem s_M8_rim_p_3745 : FcLB (evalCNF [[3, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3646

theorem s_M8_rim_p_3746 : FcLB (evalCNF [[3, 10], [8, 17], [12, 17], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3712

theorem s_M8_rim_p_3747 : FcLB (evalCNF [[14], [3, 10], [8, 17], [12, 17], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3746

theorem s_M8_rim_p_3748 : FcLB (evalCNF [[8], [3, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2422

theorem s_M8_rim_p_3749 : FcLB (evalCNF [[3, 10], [10, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
