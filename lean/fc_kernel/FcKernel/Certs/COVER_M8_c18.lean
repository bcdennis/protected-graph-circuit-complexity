import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c4
import FcKernel.Certs.COVER_M8_c5
import FcKernel.Certs.COVER_M8_c6
import FcKernel.Certs.COVER_M8_c7
import FcKernel.Certs.COVER_M8_c8
import FcKernel.Certs.COVER_M8_c9
import FcKernel.Certs.COVER_M8_c10
import FcKernel.Certs.COVER_M8_c11
import FcKernel.Certs.COVER_M8_c12
import FcKernel.Certs.COVER_M8_c13
import FcKernel.Certs.COVER_M8_c14
import FcKernel.Certs.COVER_M8_c15
import FcKernel.Certs.COVER_M8_c16
import FcKernel.Certs.COVER_M8_c17

namespace FcKernel.Certs

theorem s_COVER_M8_4500 : FcLB (evalCNF [[2, 11], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4499

theorem s_COVER_M8_4501 : FcLB (evalCNF [[2, 11], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4500

theorem s_COVER_M8_4502 : FcLB (evalCNF [[2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4470

theorem s_COVER_M8_4503 : FcLB (evalCNF [[0, 9], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4489

theorem s_COVER_M8_4504 : FcLB (evalCNF [[2, 10], [2, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4505 : FcLB (evalCNF [[8], [2, 10], [2, 11], [7, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4504

theorem s_COVER_M8_4506 : FcLB (evalCNF [[2, 10], [2, 11], [7, 8], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4507 : FcLB (evalCNF [[2, 10], [2, 11], [4, 8], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4505 s_COVER_M8_4506

theorem s_COVER_M8_4508 : FcLB (evalCNF [[2, 10], [2, 11], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4507

theorem s_COVER_M8_4509 : FcLB (evalCNF [[2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4508

theorem s_COVER_M8_4510 : FcLB (evalCNF [[0, 9], [4, 8], [4, 9], [7, 11], [0, 7, 8]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3017 s_COVER_M8_1517

theorem s_COVER_M8_4511 : FcLB (evalCNF [[4, 8], [7, 11], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4512 : FcLB (evalCNF [[4, 8], [7, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4049

theorem s_COVER_M8_4513 : FcLB (evalCNF [[0], [4, 8], [7, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4512

theorem s_COVER_M8_4514 : FcLB (evalCNF [[0, 9], [4, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4511 s_COVER_M8_1498 s_COVER_M8_4513 s_COVER_M8_2315 s_COVER_M8_2316

theorem s_COVER_M8_4515 : FcLB (evalCNF [[0, 9], [4, 8], [7, 11], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4510 s_COVER_M8_4514

theorem s_COVER_M8_4516 : FcLB (evalCNF [[0, 9], [2, 11], [4, 8], [7, 11], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4515

theorem s_COVER_M8_4517 : FcLB (evalCNF [[0, 9], [2, 10], [4, 8], [5, 10], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4489

theorem s_COVER_M8_4518 : FcLB (evalCNF [[2, 10], [2, 11], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4519 : FcLB (evalCNF [[4], [2, 10], [2, 11], [5, 10]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4518

theorem s_COVER_M8_4520 : FcLB (evalCNF [[2, 10], [2, 11], [4, 5], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4521 : FcLB (evalCNF [[2, 10], [2, 11], [4, 5], [4, 8], [5, 10]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4519 s_COVER_M8_4520

theorem s_COVER_M8_4522 : FcLB (evalCNF [[2, 10], [2, 11], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4521

theorem s_COVER_M8_4523 : FcLB (evalCNF [[2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4522

theorem s_COVER_M8_4524 : FcLB (evalCNF [[2], [0, 9], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4514

theorem s_COVER_M8_4525 : FcLB (evalCNF [[0, 9], [2, 11], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4514

theorem s_COVER_M8_4526 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [4, 8], [7, 11], [0, 7, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4524 s_COVER_M8_4525

theorem s_COVER_M8_4527 : FcLB (evalCNF [[9], [2, 10], [2, 11], [5, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4518

theorem s_COVER_M8_4528 : FcLB (evalCNF [[2, 10], [2, 11], [5, 9], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4529 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [5, 9], [5, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4527 s_COVER_M8_4528

theorem s_COVER_M8_4530 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4529

theorem s_COVER_M8_4531 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [5, 10], [7, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4530

theorem s_COVER_M8_4532 : FcLB (evalCNF [[2], [0, 9], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4488

theorem s_COVER_M8_4533 : FcLB (evalCNF [[0, 9], [2, 10], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4488

theorem s_COVER_M8_4534 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4532 s_COVER_M8_4533

theorem s_COVER_M8_4535 : FcLB (evalCNF [[2, 10], [2, 11], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4536 : FcLB (evalCNF [[7], [2, 10], [2, 11], [5, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4535

theorem s_COVER_M8_4537 : FcLB (evalCNF [[2, 10], [2, 11], [5, 10], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4538 : FcLB (evalCNF [[2, 10], [2, 11], [5, 10], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4536 s_COVER_M8_4537

theorem s_COVER_M8_4539 : FcLB (evalCNF [[2, 10], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4538

theorem s_COVER_M8_4540 : FcLB (evalCNF [[9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4539

theorem s_COVER_M8_4541 : FcLB (evalCNF [[4, 8], [7, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1596

theorem s_COVER_M8_4542 : FcLB (evalCNF [[0], [4, 8], [7, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4541

theorem s_COVER_M8_4543 : FcLB (evalCNF [[0, 9], [4, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_146 s_COVER_M8_4043 s_COVER_M8_149 s_COVER_M8_4542 s_COVER_M8_87

theorem s_COVER_M8_4544 : FcLB (evalCNF [[5], [0, 9], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4543

theorem s_COVER_M8_4545 : FcLB (evalCNF [[2], [5], [0, 9], [4, 8], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4544

theorem s_COVER_M8_4546 : FcLB (evalCNF [[0, 9], [2, 11], [4, 8], [4, 9], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4465

theorem s_COVER_M8_4547 : FcLB (evalCNF [[10], [0, 9], [2, 11], [4, 8], [4, 9], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4546

theorem s_COVER_M8_4548 : FcLB (evalCNF [[2, 10], [2, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4549 : FcLB (evalCNF [[5], [2, 10], [2, 11], [7, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4548

theorem s_COVER_M8_4550 : FcLB (evalCNF [[2, 10], [2, 11], [5, 10], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4551 : FcLB (evalCNF [[2, 10], [2, 11], [4, 5], [5, 10], [7, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4549 s_COVER_M8_4550

theorem s_COVER_M8_4552 : FcLB (evalCNF [[2, 10], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4551

theorem s_COVER_M8_4553 : FcLB (evalCNF [[0], [2, 10], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4552

theorem s_COVER_M8_4554 : FcLB (evalCNF [[0, 7], [2, 10], [2, 11], [5, 10], [7, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4536 s_COVER_M8_4537

theorem s_COVER_M8_4555 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [2, 11], [5, 10], [7, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4554

theorem s_COVER_M8_4556 : FcLB (evalCNF [[4], [0, 7], [0, 9], [2, 10], [2, 11], [5, 10], [7, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4555

theorem s_COVER_M8_4557 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4450

theorem s_COVER_M8_4558 : FcLB (evalCNF [[11], [0, 8], [0, 9], [2, 10], [4, 8], [5, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4557

theorem s_COVER_M8_4559 : FcLB (evalCNF [[7], [0, 9], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4454

theorem s_COVER_M8_4560 : FcLB (evalCNF [[2], [7], [0, 9], [4, 8], [5, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4559

theorem s_COVER_M8_4561 : FcLB (evalCNF [[10], [0, 9], [4, 8], [0, 7, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2304

theorem s_COVER_M8_4562 : FcLB (evalCNF [[10], [11], [0, 9], [4, 8], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4561

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4563 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]]) 12 :=
  have hn : isNormCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 0 false = [[9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 0 true = [[2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 2 false = [[10], [11], [0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[10], [11], [0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 2 true = [[0, 9], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 4 false = [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 4 true = [[0, 9], [2, 10], [2, 11], [5, 10], [7, 11], [0, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [2, 10], [2, 11], [5, 10], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 5 false = [[10], [0, 9], [2, 11], [4, 8], [4, 9], [7, 11], [0, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[10], [0, 9], [2, 11], [4, 8], [4, 9], [7, 11], [0, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 5 true = [[0, 9], [2, 10], [2, 11], [4, 8], [7, 11], [0, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 10], [2, 11], [4, 8], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 7 false = [[11], [0, 8], [0, 9], [2, 10], [4, 8], [5, 10], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 8], [0, 9], [2, 10], [4, 8], [5, 10], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 7 true = [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 8 false = [[4], [0, 7], [0, 9], [2, 10], [2, 11], [5, 10], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 7], [0, 9], [2, 10], [2, 11], [5, 10], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 8 true = [[0, 9], [2, 10], [2, 11], [5, 10], [7, 11], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 10], [2, 11], [5, 10], [7, 11], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 9 false = [[0], [2, 10], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [2, 10], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 9 true = [[2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_10 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 10 false = [[2], [5], [0, 9], [4, 8], [7, 11], [0, 7, 8]] := rfl
  have hr1_10 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 10 true = [[0, 9], [2, 11], [4, 8], [7, 11], [0, 7, 8], [4, 5, 9]] := rfl
  have hr0_11 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 11 false = [[2], [7], [0, 9], [4, 8], [5, 10], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [7], [0, 9], [4, 8], [5, 10], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 11 true = [[0, 9], [2, 10], [4, 8], [5, 10], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 9], [2, 10], [4, 8], [5, 10], [0, 7, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4503) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4540) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4540) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4523) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4523)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4526) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4540) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4540) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4523) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4540) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4540) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4523) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4540) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4540) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4523) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4523)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4540) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4540) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4523) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4523)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4503) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4503) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4503) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4503) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4503) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4503)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4562) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4503) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4503)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4526) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4526)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4558) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4534) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4558) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4534)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4556) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4531) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4556) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4531)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4553) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4509) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4553) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4509)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4560) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4517) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4560) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4517)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4526) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4526) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4526) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4526)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4547) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4526) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4526)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4558) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4558) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4534) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4534)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4553) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4509) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4553) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4509)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4560) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4517) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4560) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4517)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4553) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4509) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4553) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4509)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4560) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4517) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4560) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4517)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4516)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4560) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4517) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4560) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4517)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4545) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4516) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4516)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4564 : FcLB (evalCNF [[0, 1], [2, 11], [7, 11], [0, 7, 8], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3990

theorem s_COVER_M8_4565 : FcLB (evalCNF [[2, 11], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4564

theorem s_COVER_M8_4566 : FcLB (evalCNF [[2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4565

theorem s_COVER_M8_4567 : FcLB (evalCNF [[0, 8], [1, 10], [4, 8], [5, 10], [0, 1, 9], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3374

theorem s_COVER_M8_4568 : FcLB (evalCNF [[1, 10], [4, 8], [5, 10], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4567

theorem s_COVER_M8_4569 : FcLB (evalCNF [[11], [1, 10], [4, 8], [5, 10], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4568

theorem s_COVER_M8_4570 : FcLB (evalCNF [[11], [0, 8], [4, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3616

theorem s_COVER_M8_4571 : FcLB (evalCNF [[11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2369

theorem s_COVER_M8_4572 : FcLB (evalCNF [[4, 8], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2366

theorem s_COVER_M8_4573 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4571 s_COVER_M8_4572

theorem s_COVER_M8_4574 : FcLB (evalCNF [[10], [2, 11], [4, 8], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4573

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4575 : FcLB (evalCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]]) 14 :=
  have hn : isNormCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 0 false = [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_0 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 0 true = [[2, 11], [4, 8], [5, 10], [7, 11], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 11], [4, 8], [5, 10], [7, 11], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 1 false = [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_1 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 1 true = [[2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 2 false = [[11], [1, 10], [4, 8], [5, 10], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[11], [1, 10], [4, 8], [5, 10], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 2 true = [[4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 4 false = [[8], [2, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hr1_4 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 4 true = [[2, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10]] := rfl
  have hr0_5 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 5 false = [[10], [2, 11], [4, 8], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[10], [2, 11], [4, 8], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 5 true = [[2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_5 : isNormCNF [[2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr0_7 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 7 false = [[11], [0, 8], [4, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 8], [4, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 7 true = [[2, 11], [4, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[2, 11], [4, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 8 false = [[4], [0, 7], [2, 11], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 7], [2, 11], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_8 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 8 true = [[2, 11], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[2, 11], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 9 false = [[0, 1], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr1_9 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 9 true = [[2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_9 : isNormCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 10 false = [[5], [1, 2], [2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[5], [1, 2], [2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 10 true = [[2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 11 false = [[2], [7], [4, 8], [5, 10], [0, 1, 9], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [7], [4, 8], [5, 10], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] 11 true = [[4, 8], [5, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[4, 8], [5, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km4 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4563)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4569) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4569) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4484)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4498) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4498)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4566) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4570) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4495)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4501) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3736) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3736) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310) (fg_km4 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4569) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4484)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4498) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4498)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4566) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4570) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3736) (fg_km3 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4563)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km3 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4563) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4498) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4498)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4566) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4569) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4569) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4569) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4569) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4484)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3736) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4569) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3736) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4484)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4569) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4498) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4498) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4498) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4498) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4498) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4498) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4498)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4566) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4566) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4566) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4566)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4566) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4566)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4501) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3736) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4570) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3736) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4495)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4570) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4495) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3736) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3736) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4501) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3736) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310) (fg_km4 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4310)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4502) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4502)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4576 : FcLB (evalCNF [[0, 9], [2, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4298

theorem s_COVER_M8_4577 : FcLB (evalCNF [[2, 10], [3, 4], [5, 10], [2, 3, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4175

theorem s_COVER_M8_4578 : FcLB (evalCNF [[2, 10], [5, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4577

theorem s_COVER_M8_4579 : FcLB (evalCNF [[2, 10], [5, 10], [7, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4578

theorem s_COVER_M8_4580 : FcLB (evalCNF [[2, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1262

theorem s_COVER_M8_4581 : FcLB (evalCNF [[2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4580

theorem s_COVER_M8_4582 : FcLB (evalCNF [[0, 9], [2, 10], [5, 10], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4490

theorem s_COVER_M8_4583 : FcLB (evalCNF [[0, 9], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4469

theorem s_COVER_M8_4584 : FcLB (evalCNF [[0, 9], [2, 10], [4, 8], [5, 10], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4455

theorem s_COVER_M8_4585 : FcLB (evalCNF [[0, 9], [2, 11], [4, 8], [7, 11], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4469

theorem s_COVER_M8_4586 : FcLB (evalCNF [[0], [2, 10], [2, 11], [7, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4504

theorem s_COVER_M8_4587 : FcLB (evalCNF [[0, 7], [2, 10], [2, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4588 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [2, 11], [7, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4586 s_COVER_M8_4587

theorem s_COVER_M8_4589 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4588

theorem s_COVER_M8_4590 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [5, 10], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4589

theorem s_COVER_M8_4591 : FcLB (evalCNF [[2], [0, 9], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4454

theorem s_COVER_M8_4592 : FcLB (evalCNF [[0, 9], [2, 10], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4454

theorem s_COVER_M8_4593 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4591 s_COVER_M8_4592

theorem s_COVER_M8_4594 : FcLB (evalCNF [[2], [0, 9], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4468

theorem s_COVER_M8_4595 : FcLB (evalCNF [[0, 9], [2, 11], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4468

theorem s_COVER_M8_4596 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [4, 8], [7, 11], [0, 7, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4594 s_COVER_M8_4595

theorem s_COVER_M8_4597 : FcLB (evalCNF [[2, 10], [2, 11], [5, 9], [5, 10], [7, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4549 s_COVER_M8_4550

theorem s_COVER_M8_4598 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4597

theorem s_COVER_M8_4599 : FcLB (evalCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4598

theorem s_COVER_M8_4600 : FcLB (evalCNF [[0, 9], [5, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2113

theorem s_COVER_M8_4601 : FcLB (evalCNF [[4], [0, 9], [5, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4600

theorem s_COVER_M8_4602 : FcLB (evalCNF [[0, 9], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4348 s_COVER_M8_4424 s_COVER_M8_4350 s_COVER_M8_4601 s_COVER_M8_2988

theorem s_COVER_M8_4603 : FcLB (evalCNF [[7], [0, 9], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4602

theorem s_COVER_M8_4604 : FcLB (evalCNF [[2], [7], [0, 9], [4, 8], [5, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4603

theorem s_COVER_M8_4605 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4485

theorem s_COVER_M8_4606 : FcLB (evalCNF [[11], [0, 8], [0, 9], [2, 10], [4, 8], [5, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4605

theorem s_COVER_M8_4607 : FcLB (evalCNF [[0, 9], [2, 11], [4, 8], [4, 9], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4510

theorem s_COVER_M8_4608 : FcLB (evalCNF [[10], [0, 9], [2, 11], [4, 8], [4, 9], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4607

theorem s_COVER_M8_4609 : FcLB (evalCNF [[5], [0, 9], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4514

theorem s_COVER_M8_4610 : FcLB (evalCNF [[2], [5], [0, 9], [4, 8], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4609

theorem s_COVER_M8_4611 : FcLB (evalCNF [[11], [0, 9], [4, 8], [0, 7, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1499

theorem s_COVER_M8_4612 : FcLB (evalCNF [[10], [11], [0, 9], [4, 8], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4611

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4613 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]]) 12 :=
  have hn : isNormCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 0 false = [[9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 0 true = [[2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 2 false = [[10], [11], [0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[10], [11], [0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 2 true = [[0, 9], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 4 false = [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 4 true = [[0, 9], [2, 10], [2, 11], [5, 10], [7, 11], [0, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [2, 10], [2, 11], [5, 10], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 5 false = [[10], [0, 9], [2, 11], [4, 8], [4, 9], [7, 11], [0, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[10], [0, 9], [2, 11], [4, 8], [4, 9], [7, 11], [0, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 5 true = [[0, 9], [2, 10], [2, 11], [4, 8], [7, 11], [0, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 10], [2, 11], [4, 8], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 7 false = [[11], [0, 8], [0, 9], [2, 10], [4, 8], [5, 10], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 8], [0, 9], [2, 10], [4, 8], [5, 10], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 7 true = [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 8 false = [[4], [0, 7], [0, 9], [2, 10], [2, 11], [5, 10], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 7], [0, 9], [2, 10], [2, 11], [5, 10], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 8 true = [[0, 9], [2, 10], [2, 11], [5, 10], [7, 11], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 10], [2, 11], [5, 10], [7, 11], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 9 false = [[0], [2, 10], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [2, 10], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 9 true = [[2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_10 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 10 false = [[2], [5], [0, 9], [4, 8], [7, 11], [0, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [0, 9], [4, 8], [7, 11], [0, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 10 true = [[0, 9], [2, 11], [4, 8], [7, 11], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 9], [2, 11], [4, 8], [7, 11], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 11 false = [[2], [7], [0, 9], [4, 8], [5, 10], [4, 5, 9]] := rfl
  have hr1_11 : restrictCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] 11 true = [[0, 9], [2, 10], [4, 8], [5, 10], [0, 7, 8], [4, 5, 9]] := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4583) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4583)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4599) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4590) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4599) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4590)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4608) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4596) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4608) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4596)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4593) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4556) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4531) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4556) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4531)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4553) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4509) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4553) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4509)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4610) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4585) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4610) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4583) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4583) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4583) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4583) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4583) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4612) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4583) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4583)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4599) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4599) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4590) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4590)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4593) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4599) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4599) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4590) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4599) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4599) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4590) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4599) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4599) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4590) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4590)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4593) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4556) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4531) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4556) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4608) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4608) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4596) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4596)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4610) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4585) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4610) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4593) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4593) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4606) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4593) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4556) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4556) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4531) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4531)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4610) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4585) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4610) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4610) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4585) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4610) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4604) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4584)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4614 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]]) 7 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 false = [[3], [10], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 true = [[3, 4], [4, 5], [5, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 false = [[2], [4], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 true = [[2, 10], [4, 5], [5, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 false = [[3], [5], [2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 true = [[2, 3], [2, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [2, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 false = [[4], [10], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 true = [[2, 3], [2, 10], [3, 4]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [2, 10], [3, 4]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 false = [[2], [5], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 true = [[2, 3], [3, 4], [4, 5]] := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3035 rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3032)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4173 rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3035 rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3032)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3034 rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4173 rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4172 rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3033)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3034 rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4173 rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3714)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3034 rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3034 rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_4615 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4614

theorem s_COVER_M8_4616 : FcLB (evalCNF [[2, 10], [3, 4], [5, 10], [2, 3, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4615

theorem s_COVER_M8_4617 : FcLB (evalCNF [[2, 10], [5, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4616

theorem s_COVER_M8_4618 : FcLB (evalCNF [[0, 9], [2, 10], [5, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4617

theorem s_COVER_M8_4619 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]]) 8 :=
  have hn : isNormCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 0 false = [[7], [9], [3, 4], [3, 11]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [3, 4], [3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 0 true = [[3, 4], [3, 11], [4, 9], [7, 11]] := rfl
  have hn1_0 : isNormCNF [[3, 4], [3, 11], [4, 9], [7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 3 false = [[4], [11], [0, 7], [0, 9]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [0, 7], [0, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 3 true = [[0, 7], [0, 9], [4, 9], [7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [0, 9], [4, 9], [7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 4 false = [[3], [9], [0, 7], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 4 true = [[0, 7], [0, 9], [3, 11], [7, 11]] := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 7 false = [[0], [11], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 7 true = [[0, 9], [3, 4], [3, 11], [4, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [3, 4], [3, 11], [4, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 9 false = [[0], [4], [3, 11], [7, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [3, 11], [7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 9 true = [[0, 7], [3, 4], [3, 11], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [3, 4], [3, 11], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 11 false = [[3], [7], [0, 9], [4, 9]] := rfl
  have hn0_11 : isNormCNF [[3], [7], [0, 9], [4, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 11 true = [[0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 7, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4208 rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4196)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4272 rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4266)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4269 rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4208 rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4196)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4275 rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4272 rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4266)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4269 rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4211 rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4275 rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4272 rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4266)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4272 rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4266)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4272 rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4266)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4269 rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4269 rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4265)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4275 rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4620 : FcLB (evalCNF [[0, 9], [3, 11], [4, 9], [7, 11], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4619

theorem s_COVER_M8_4621 : FcLB (evalCNF [[0, 9], [3, 11], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4620

theorem s_COVER_M8_4622 : FcLB (evalCNF [[10], [0, 9], [3, 11], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4621

theorem s_COVER_M8_4623 : FcLB (evalCNF [[10], [0, 9], [4, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4297

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4624 : FcLB (evalCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 14 :=
  have hn : isNormCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 0 false = [[9], [2, 10], [5, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 0 true = [[2, 10], [5, 10], [7, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 2 false = [[10], [0, 9], [3, 11], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[10], [0, 9], [3, 11], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 2 true = [[0, 9], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 3 false = [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_3 : isNormCNF [[0, 9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 3 true = [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 4 false = [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 4 true = [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 5 false = [[10], [0, 9], [4, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[10], [0, 9], [4, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 5 true = [[0, 9], [2, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 7 false = [[11], [0, 8], [0, 9], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 8], [0, 9], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 7 true = [[0, 9], [2, 10], [5, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 10], [5, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 8 false = [[0, 7], [0, 9], [2, 10], [3, 4], [5, 10], [7, 11], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [0, 9], [2, 10], [3, 4], [5, 10], [7, 11], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 8 true = [[0, 9], [2, 10], [5, 10], [7, 11], [2, 3, 11], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 10], [5, 10], [7, 11], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 9 false = [[0], [2, 10], [4, 5], [5, 10], [7, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_9 : isNormCNF [[0], [2, 10], [4, 5], [5, 10], [7, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 9 true = [[2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_10 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 10 false = [[2], [5], [0, 9], [7, 11], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [0, 9], [7, 11], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 10 true = [[0, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 11 false = [[7], [0, 9], [2, 3], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 9], [2, 3], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 11 true = [[0, 9], [2, 10], [5, 10], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 9], [2, 10], [5, 10], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4579) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4579) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4579) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4579) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4579) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4579) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4579) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4579) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4579) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4579)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4622) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4622) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4622) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4622) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4622) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4491)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4618) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4618)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4622) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4622) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4622) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4622) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_212) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4623) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4576)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4618) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4618)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3799) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km3 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4613) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_212) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_212) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4623) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4576)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4618) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4618)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_212) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3799) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4581) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3799) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_212) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299) (fg_km4 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4618) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4618)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4623) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4576)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3799) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4581) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3799) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4623) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4576) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4618) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4618)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4618) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4618)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4618) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4618)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3799) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299) (fg_km4 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3799) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4581) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4299)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4582)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4625 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4626 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4627 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4628 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4629 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4630 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4631 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4632 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4633 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4634 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4635 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4636 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4637 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4638 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4639 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4640 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4641 : FcLB (evalCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4146

theorem s_COVER_M8_4642 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]]) 8 :=
  have hn : isNormCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 0 false = [[7], [9], [3, 4], [3, 11]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [3, 4], [3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 0 true = [[3, 4], [3, 11], [4, 9], [7, 11]] := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 3 false = [[4], [11], [0, 7], [0, 9]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [0, 7], [0, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 3 true = [[0, 7], [0, 9], [4, 9], [7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [0, 9], [4, 9], [7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 4 false = [[3], [9], [0, 7], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 4 true = [[0, 7], [0, 9], [3, 11], [7, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [0, 9], [3, 11], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 7 false = [[0], [11], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 7 true = [[0, 9], [3, 4], [3, 11], [4, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [3, 4], [3, 11], [4, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 9 false = [[0], [4], [3, 11], [7, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [3, 11], [7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 9 true = [[0, 7], [3, 4], [3, 11], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [3, 4], [3, 11], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 11 false = [[3], [7], [0, 9], [4, 9]] := rfl
  have hn0_11 : isNormCNF [[3], [7], [0, 9], [4, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 11 true = [[0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 7, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4291 rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4282)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4291 rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4282)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4291 rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4282)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4291 rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4282)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4291 rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4282)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4288 rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4281)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4288 rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4281)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4288 rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4281)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4288 rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4281)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4294 rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4285 rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4294 rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4294 rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4643 : FcLB (evalCNF [[0, 9], [3, 11], [4, 9], [7, 11], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4642

theorem s_COVER_M8_4644 : FcLB (evalCNF [[3, 11], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4643

theorem s_COVER_M8_4645 : FcLB (evalCNF [[4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4644

theorem s_COVER_M8_4646 : FcLB (evalCNF [[10], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4645

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4647 : FcLB (evalCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 16 :=
  have hn : isNormCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 0 false = [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hr1_0 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 0 true = [[5, 10], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[5, 10], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 1 false = [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 10], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_1 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 1 true = [[5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 2 false = [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 2 true = [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 3 false = [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_3 : isNormCNF [[2, 11], [4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_3 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 3 true = [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 4 false = [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_4 : isNormCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_4 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 4 true = [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_4 : isNormCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 5 false = [[10], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[10], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 5 true = [[7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 7 false = [[11], [0, 8], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 8], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 7 true = [[5, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[5, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 8 false = [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 8 true = [[5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 9 false = [[0, 1], [4, 5], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [4, 5], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_9 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 9 true = [[5, 10], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[5, 10], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_10 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 10 false = [[5], [1, 2], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[5], [1, 2], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 10 true = [[7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 11 false = [[7], [2, 3], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [2, 3], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 11 true = [[5, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[5, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4624) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4421)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4625) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4421)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4421)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km3 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4422)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km3 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4421)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4421)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4421) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4637) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4494) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4631) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4624) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km4 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4575)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4624) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km4 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4624) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4422) (fg_km3 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4624) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4422)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4624) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4302) (fg_km3 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4624) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4624) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4624) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4636) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4633) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4494) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4640) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4626) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4494) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4638) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4632) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4494) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4635) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4627) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4494) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4639) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4628) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4494) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4634) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4630) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4494) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4641) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4629) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4494) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4494)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km4 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4422) (fg_km3 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4422)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km3 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km4 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4575) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4575)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4422) (fg_km3 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4422)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km3 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4171)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4171) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4646 rfl (le_of_ble rfl) s_COVER_M8_4422) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4302) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4422) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4422)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4422) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4422)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km4 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4422) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4422)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4422) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4422)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km4 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km4 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4280)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4280) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4311)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4300) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4300)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4648 : FcLB (evalCNF [[1, 9], [1, 10], [7, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2971

theorem s_COVER_M8_4649 : FcLB (evalCNF [[4, 9], [7, 8], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4650 : FcLB (evalCNF [[4, 9], [7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2955

theorem s_COVER_M8_4651 : FcLB (evalCNF [[3], [4, 9], [7, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4650

theorem s_COVER_M8_4652 : FcLB (evalCNF [[3, 11], [4, 9], [7, 8], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4649 s_COVER_M8_1884 s_COVER_M8_4651 s_COVER_M8_1962 s_COVER_M8_1963

theorem s_COVER_M8_4653 : FcLB (evalCNF [[1], [3, 11], [4, 9], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4652

theorem s_COVER_M8_4654 : FcLB (evalCNF [[1, 9], [3, 11], [4, 9], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4652

theorem s_COVER_M8_4655 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [4, 9], [7, 8], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4653 s_COVER_M8_4654

theorem s_COVER_M8_4656 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4655

theorem s_COVER_M8_4657 : FcLB (evalCNF [[3, 11], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4138

theorem s_COVER_M8_4658 : FcLB (evalCNF [[1, 9], [3, 11], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4657

theorem s_COVER_M8_4659 : FcLB (evalCNF [[3, 11], [6, 10], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4660 : FcLB (evalCNF [[11], [6, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2533

theorem s_COVER_M8_4661 : FcLB (evalCNF [[3, 11], [6, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4660

theorem s_COVER_M8_4662 : FcLB (evalCNF [[7], [3, 11], [6, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4661

theorem s_COVER_M8_4663 : FcLB (evalCNF [[3, 11], [6, 10], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4659 s_COVER_M8_1911 s_COVER_M8_4662 s_COVER_M8_1916 s_COVER_M8_1918

theorem s_COVER_M8_4664 : FcLB (evalCNF [[1], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4663

theorem s_COVER_M8_4665 : FcLB (evalCNF [[1, 10], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4663

theorem s_COVER_M8_4666 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4664 s_COVER_M8_4665

theorem s_COVER_M8_4667 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4666

theorem s_COVER_M8_4668 : FcLB (evalCNF [[3, 11], [7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2078

theorem s_COVER_M8_4669 : FcLB (evalCNF [[1, 10], [3, 11], [7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4668

theorem s_COVER_M8_4670 : FcLB (evalCNF [[8], [1, 9], [1, 10], [4, 5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2969

theorem s_COVER_M8_4671 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [4, 5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2966

theorem s_COVER_M8_4672 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [7, 8], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4670 s_COVER_M8_4671

theorem s_COVER_M8_4673 : FcLB (evalCNF [[1, 9], [1, 10], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4672

theorem s_COVER_M8_4674 : FcLB (evalCNF [[3], [1, 9], [1, 10], [4, 5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2969

theorem s_COVER_M8_4675 : FcLB (evalCNF [[1, 9], [1, 10], [3, 4], [4, 5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2966

theorem s_COVER_M8_4676 : FcLB (evalCNF [[1, 9], [1, 10], [3, 4], [3, 11], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4674 s_COVER_M8_4675

theorem s_COVER_M8_4677 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4676

theorem s_COVER_M8_4678 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [4, 5, 9], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3587

theorem s_COVER_M8_4679 : FcLB (evalCNF [[3, 11], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2079

theorem s_COVER_M8_4680 : FcLB (evalCNF [[11], [1, 9], [1, 10], [4, 8], [7, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4672

theorem s_COVER_M8_4681 : FcLB (evalCNF [[3, 11], [4, 9], [7, 8], [7, 11], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4103 s_COVER_M8_1904

theorem s_COVER_M8_4682 : FcLB (evalCNF [[3, 11], [4, 9], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4681 s_COVER_M8_4652

theorem s_COVER_M8_4683 : FcLB (evalCNF [[3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4682

theorem s_COVER_M8_4684 : FcLB (evalCNF [[1, 9], [1, 10], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4685 : FcLB (evalCNF [[7], [1, 9], [1, 10], [6, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4684

theorem s_COVER_M8_4686 : FcLB (evalCNF [[1, 9], [1, 10], [6, 7], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4687 : FcLB (evalCNF [[1, 9], [1, 10], [6, 7], [6, 10], [7, 8]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4685 s_COVER_M8_4686

theorem s_COVER_M8_4688 : FcLB (evalCNF [[1, 9], [1, 10], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4687

theorem s_COVER_M8_4689 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9], [6, 10], [7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4688

theorem s_COVER_M8_4690 : FcLB (evalCNF [[3, 8], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2076 s_COVER_M8_661

theorem s_COVER_M8_4691 : FcLB (evalCNF [[6, 10], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4692 : FcLB (evalCNF [[6, 10], [7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2534

theorem s_COVER_M8_4693 : FcLB (evalCNF [[11], [6, 10], [7, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4692

theorem s_COVER_M8_4694 : FcLB (evalCNF [[3, 11], [6, 10], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4691 s_COVER_M8_2040 s_COVER_M8_4693 s_COVER_M8_2045 s_COVER_M8_2047

theorem s_COVER_M8_4695 : FcLB (evalCNF [[3, 11], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4690 s_COVER_M8_4694

theorem s_COVER_M8_4696 : FcLB (evalCNF [[1, 10], [3, 11], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4695

theorem s_COVER_M8_4697 : FcLB (evalCNF [[1, 9], [3, 11], [4, 9], [7, 8], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4682

theorem s_COVER_M8_4698 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4699 : FcLB (evalCNF [[8], [1, 9], [1, 10], [4, 9]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4698

theorem s_COVER_M8_4700 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4701 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [4, 9], [7, 8]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4699 s_COVER_M8_4700

theorem s_COVER_M8_4702 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4701

theorem s_COVER_M8_4703 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9], [6, 10], [7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4702

theorem s_COVER_M8_4704 : FcLB (evalCNF [[1], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4694

theorem s_COVER_M8_4705 : FcLB (evalCNF [[1, 10], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4694

theorem s_COVER_M8_4706 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4704 s_COVER_M8_4705

theorem s_COVER_M8_4707 : FcLB (evalCNF [[3], [1, 9], [1, 10], [4, 9]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4698

theorem s_COVER_M8_4708 : FcLB (evalCNF [[1, 9], [1, 10], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4709 : FcLB (evalCNF [[1, 9], [1, 10], [3, 4], [3, 11], [4, 9]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4707 s_COVER_M8_4708

theorem s_COVER_M8_4710 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [4, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4709

theorem s_COVER_M8_4711 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4710

theorem s_COVER_M8_4712 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4713 : FcLB (evalCNF [[6], [1, 9], [1, 10], [4, 9]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4712

theorem s_COVER_M8_4714 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4715 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9], [6, 7], [6, 10]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4713 s_COVER_M8_4714

theorem s_COVER_M8_4716 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9], [6, 7], [6, 10], [7, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4715

theorem s_COVER_M8_4717 : FcLB (evalCNF [[3], [1, 9], [1, 10], [4, 9], [6, 7], [6, 10], [7, 8]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4716

theorem s_COVER_M8_4718 : FcLB (evalCNF [[3, 11], [6, 10], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4719 : FcLB (evalCNF [[6, 10], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4720 : FcLB (evalCNF [[3, 11], [6, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1917

theorem s_COVER_M8_4721 : FcLB (evalCNF [[7], [3, 11], [6, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4720

theorem s_COVER_M8_4722 : FcLB (evalCNF [[6, 10], [7, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1939

theorem s_COVER_M8_4723 : FcLB (evalCNF [[11], [6, 10], [7, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4722

theorem s_COVER_M8_4724 : FcLB (evalCNF [[7], [11], [6, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4660

theorem s_COVER_M8_4725 : FcLB (evalCNF [[3, 11], [6, 10], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4718 s_COVER_M8_4719 s_COVER_M8_4721 s_COVER_M8_4723 s_COVER_M8_4724

theorem s_COVER_M8_4726 : FcLB (evalCNF [[4], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4725

theorem s_COVER_M8_4727 : FcLB (evalCNF [[1], [4], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4726

theorem s_COVER_M8_4728 : FcLB (evalCNF [[3, 8], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1966 s_COVER_M8_1000

theorem s_COVER_M8_4729 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4728

theorem s_COVER_M8_4730 : FcLB (evalCNF [[9], [1, 10], [3, 8], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4729

theorem s_COVER_M8_4731 : FcLB (evalCNF [[1, 9], [1, 10], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4732 : FcLB (evalCNF [[4], [1, 9], [1, 10], [6, 10]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4731

theorem s_COVER_M8_4733 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4734 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [4, 9], [6, 10]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4732 s_COVER_M8_4733

theorem s_COVER_M8_4735 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [4, 9], [6, 10], [7, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4734

theorem s_COVER_M8_4736 : FcLB (evalCNF [[11], [1, 9], [1, 10], [4, 8], [4, 9], [6, 10], [7, 8]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4735

theorem s_COVER_M8_4737 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4713 s_COVER_M8_4714

theorem s_COVER_M8_4738 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4737

theorem s_COVER_M8_4739 : FcLB (evalCNF [[8], [1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4738

theorem s_COVER_M8_4740 : FcLB (evalCNF [[3, 11], [4, 9], [7, 8], [7, 11], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4136 s_COVER_M8_1883

theorem s_COVER_M8_4741 : FcLB (evalCNF [[1, 9], [3, 11], [4, 9], [7, 8], [7, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4740

theorem s_COVER_M8_4742 : FcLB (evalCNF [[10], [1, 9], [3, 11], [4, 9], [7, 8], [7, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4741

theorem s_COVER_M8_4743 : FcLB (evalCNF [[3, 11], [4, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1414

theorem s_COVER_M8_4744 : FcLB (evalCNF [[8], [3, 11], [4, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4743

theorem s_COVER_M8_4745 : FcLB (evalCNF [[3, 11], [4, 9], [7, 8], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3152 s_COVER_M8_2026 s_COVER_M8_4744 s_COVER_M8_2072 s_COVER_M8_2073

theorem s_COVER_M8_4746 : FcLB (evalCNF [[6], [3, 11], [4, 9], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4745

theorem s_COVER_M8_4747 : FcLB (evalCNF [[1], [6], [3, 11], [4, 9], [7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4746

theorem s_COVER_M8_4748 : FcLB (evalCNF [[9], [3, 11], [7, 8], [3, 4, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2027

theorem s_COVER_M8_4749 : FcLB (evalCNF [[9], [10], [3, 11], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4748

end FcKernel.Certs
