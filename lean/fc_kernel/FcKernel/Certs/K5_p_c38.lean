import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c10
import FcKernel.Certs.K5_p_c12
import FcKernel.Certs.K5_p_c13
import FcKernel.Certs.K5_p_c15
import FcKernel.Certs.K5_p_c17
import FcKernel.Certs.K5_p_c18
import FcKernel.Certs.K5_p_c23
import FcKernel.Certs.K5_p_c24
import FcKernel.Certs.K5_p_c25
import FcKernel.Certs.K5_p_c26
import FcKernel.Certs.K5_p_c27
import FcKernel.Certs.K5_p_c30
import FcKernel.Certs.K5_p_c34
import FcKernel.Certs.K5_p_c36
import FcKernel.Certs.K5_p_c37

namespace FcKernel.Certs

theorem s_K5_p_9500 : FcLB (evalCNF [[3, 10], [4, 11], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9501 : FcLB (evalCNF [[5], [3, 10], [4, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5859

theorem s_K5_p_9502 : FcLB (evalCNF [[10], [0, 5], [4, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7666

theorem s_K5_p_9503 : FcLB (evalCNF [[5], [10], [4, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5864

theorem s_K5_p_9504 : FcLB (evalCNF [[0, 5], [3, 10], [4, 11], [5, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_9500 s_K5_p_6293 s_K5_p_9501 s_K5_p_9502 s_K5_p_9503

theorem s_K5_p_9505 : FcLB (evalCNF [[0, 5], [3, 10], [4, 11], [1, 5, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9504

theorem s_K5_p_9506 : FcLB (evalCNF [[0, 5], [3, 10], [4, 11, 13], [1, 5, 10, 11]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9505

theorem s_K5_p_9507 : FcLB (evalCNF [[0, 5], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9506

theorem s_K5_p_9508 : FcLB (evalCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9507

theorem s_K5_p_9509 : FcLB (evalCNF [[3, 10], [5, 6], [2, 6, 13], [4, 11, 13], [5, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9437

theorem s_K5_p_9510 : FcLB (evalCNF [[3, 10], [5, 6], [2, 6, 13], [4, 11, 13], [1, 5, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9509

theorem s_K5_p_9511 : FcLB (evalCNF [[3, 10], [0, 5, 6], [2, 6, 13], [4, 11, 13], [1, 5, 10, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9510

theorem s_K5_p_9512 : FcLB (evalCNF [[4, 11], [5, 6], [2, 6, 12], [3, 10, 12], [5, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9467

theorem s_K5_p_9513 : FcLB (evalCNF [[4, 11], [5, 6], [2, 6, 12], [3, 10, 12], [1, 5, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9512

theorem s_K5_p_9514 : FcLB (evalCNF [[4, 11], [0, 5, 6], [2, 6, 12], [3, 10, 12], [1, 5, 10, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9513

theorem s_K5_p_9515 : FcLB (evalCNF [[5, 6], [10, 12], [4, 11, 13], [5, 10, 11], [2, 6, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9475

theorem s_K5_p_9516 : FcLB (evalCNF [[5, 6], [10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9515

theorem s_K5_p_9517 : FcLB (evalCNF [[10, 12], [0, 5, 6], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9516

theorem s_K5_p_9518 : FcLB (evalCNF [[5, 6], [5, 11], [6, 13], [4, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9519 : FcLB (evalCNF [[4, 11], [5, 6], [5, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9520 : FcLB (evalCNF [[5, 6], [5, 11], [4, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9519

theorem s_K5_p_9521 : FcLB (evalCNF [[5, 6], [5, 11], [2, 6, 13], [4, 11, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9518 s_K5_p_9520

theorem s_K5_p_9522 : FcLB (evalCNF [[5, 6], [1, 5, 11], [2, 6, 13], [4, 11, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9521

theorem s_K5_p_9523 : FcLB (evalCNF [[0, 5, 6], [1, 5, 11], [2, 6, 13], [4, 11, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9522

theorem s_K5_p_9524 : FcLB (evalCNF [[0, 5, 6], [1, 5, 11], [4, 11, 13], [2, 6, 12, 13]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9523

theorem s_K5_p_9525 : FcLB (evalCNF [[0, 5, 6], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9524

theorem s_K5_p_9526 : FcLB (evalCNF [[5, 6], [11, 13], [3, 10, 12], [5, 10, 11], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_559

theorem s_K5_p_9527 : FcLB (evalCNF [[5, 6], [11, 13], [3, 10, 12], [5, 10, 11], [2, 6, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9526

theorem s_K5_p_9528 : FcLB (evalCNF [[5, 6], [11, 13], [3, 10, 12], [1, 5, 10, 11], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9527

theorem s_K5_p_9529 : FcLB (evalCNF [[11, 13], [0, 5, 6], [3, 10, 12], [1, 5, 10, 11], [2, 6, 12, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9528

theorem s_K5_p_9530 : FcLB (evalCNF [[5, 6], [5, 10], [6, 12], [3, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9531 : FcLB (evalCNF [[3, 10], [5, 6], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9532 : FcLB (evalCNF [[5, 6], [5, 10], [3, 10, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9531

theorem s_K5_p_9533 : FcLB (evalCNF [[5, 6], [5, 10], [2, 6, 12], [3, 10, 12]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9530 s_K5_p_9532

theorem s_K5_p_9534 : FcLB (evalCNF [[5, 6], [1, 5, 10], [2, 6, 12], [3, 10, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9533

theorem s_K5_p_9535 : FcLB (evalCNF [[0, 5, 6], [1, 5, 10], [2, 6, 12], [3, 10, 12]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9534

theorem s_K5_p_9536 : FcLB (evalCNF [[0, 5, 6], [1, 5, 10], [3, 10, 12], [2, 6, 12, 13]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9535

theorem s_K5_p_9537 : FcLB (evalCNF [[0, 5, 6], [3, 10, 12], [1, 5, 10, 11], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9536

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9538 : FcLB (evalCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]]) 14 :=
  have hn : isNormCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 0 false = [[5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 0 true = [[3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 1 false = [[0, 5, 6], [3, 10, 12], [4, 11, 13], [5, 10, 11], [2, 6, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [5, 10, 11], [2, 6, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 1 true = [[0, 5, 6], [3, 10, 12], [4, 11, 13], [2, 6, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [2, 6, 12, 13]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 2 false = [[0, 5, 6], [3, 10, 12], [4, 11, 13], [6, 12, 13], [1, 5, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [6, 12, 13], [1, 5, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 2 true = [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 3 false = [[10, 12], [0, 5, 6], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[10, 12], [0, 5, 6], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 3 true = [[0, 5, 6], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 6], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 4 false = [[11, 13], [0, 5, 6], [3, 10, 12], [1, 5, 10, 11], [2, 6, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[11, 13], [0, 5, 6], [3, 10, 12], [1, 5, 10, 11], [2, 6, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 4 true = [[0, 5, 6], [3, 10, 12], [1, 5, 10, 11], [2, 6, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 6], [3, 10, 12], [1, 5, 10, 11], [2, 6, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 5 false = [[0, 6], [1, 10, 11], [3, 10, 12], [4, 11, 13], [2, 6, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [1, 10, 11], [3, 10, 12], [4, 11, 13], [2, 6, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 5 true = [[3, 10, 12], [4, 11, 13], [2, 6, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 10, 12], [4, 11, 13], [2, 6, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 6 false = [[0, 5], [2, 12, 13], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [2, 12, 13], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 6 true = [[3, 10, 12], [4, 11, 13], [1, 5, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 10, 12], [4, 11, 13], [1, 5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 10 false = [[3, 12], [0, 5, 6], [1, 5, 11], [4, 11, 13], [2, 6, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[3, 12], [0, 5, 6], [1, 5, 11], [4, 11, 13], [2, 6, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 10 true = [[0, 5, 6], [4, 11, 13], [2, 6, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 6], [4, 11, 13], [2, 6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 11 false = [[4, 13], [0, 5, 6], [1, 5, 10], [3, 10, 12], [2, 6, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[4, 13], [0, 5, 6], [1, 5, 10], [3, 10, 12], [2, 6, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 11 true = [[0, 5, 6], [3, 10, 12], [2, 6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6], [3, 10, 12], [2, 6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 12 false = [[3, 10], [0, 5, 6], [2, 6, 13], [4, 11, 13], [1, 5, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[3, 10], [0, 5, 6], [2, 6, 13], [4, 11, 13], [1, 5, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 12 true = [[0, 5, 6], [4, 11, 13], [1, 5, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 6], [4, 11, 13], [1, 5, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 13 false = [[4, 11], [0, 5, 6], [2, 6, 12], [3, 10, 12], [1, 5, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[4, 11], [0, 5, 6], [2, 6, 12], [3, 10, 12], [1, 5, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] 13 true = [[0, 5, 6], [3, 10, 12], [1, 5, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 6], [3, 10, 12], [1, 5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9480) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9480) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9480) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9480) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9480) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9480) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9480) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9480) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9480) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9478) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9480) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9480)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9491) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9491) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9491) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9491) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9491) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9491) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9491) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9491) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9483) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9491) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9491)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9508) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9508) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9508) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9508) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9508) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9508) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9508) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9499) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9508) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9514)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9525) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9525)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9525) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9525)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9525) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9525)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9525) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9525) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9525)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9525) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9517) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9525) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9525)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9537) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9537) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9537) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9537) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9537) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9529) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9537) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9514)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9481) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9481) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9482) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9481) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9481) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9494) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9481) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9481) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9497) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9481) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9481) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9511) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9481) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9481) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9514) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9481)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9482) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9482) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9494) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9482) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9482) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9497) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9482) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9482) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9511) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9482) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9482) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9514) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9482)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9494) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9494) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9497) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9494) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9494) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9511) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9494) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9494) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9514) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9494)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9497) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9497) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9511) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9497) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9497) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9514) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9497)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9511) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9511) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9514) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9511)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9539 : FcLB (evalCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 0 false = [[5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 0 true = [[1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 1 false = [[0, 5, 6], [5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 6], [5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 1 true = [[0, 5, 6], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 6], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 2 false = [[0, 5, 6], [6, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 5, 6], [6, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 2 true = [[0, 5, 6], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 6], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 3 false = [[0, 5, 6], [10, 12, 14], [1, 5, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 5, 6], [10, 12, 14], [1, 5, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 3 true = [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 4 false = [[0, 5, 6], [11, 13, 14], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 5, 6], [11, 13, 14], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 4 true = [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 5 false = [[0, 6], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 5 true = [[2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 6 false = [[0, 5], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 6 true = [[1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 10 false = [[0, 5, 6], [1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 10 true = [[0, 5, 6], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 6], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 11 false = [[0, 5, 6], [1, 5, 10], [4, 13, 14], [2, 6, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [2, 6, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 11 true = [[0, 5, 6], [2, 6, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6], [2, 6, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 12 false = [[0, 5, 6], [2, 6, 13], [3, 10, 14], [1, 5, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [1, 5, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 12 true = [[0, 5, 6], [1, 5, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 6], [1, 5, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 13 false = [[0, 5, 6], [2, 6, 12], [4, 11, 14], [1, 5, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [1, 5, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 13 true = [[0, 5, 6], [1, 5, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 6], [1, 5, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 14 false = [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 14 true = [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 6], [1, 5, 10, 11], [2, 6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9331) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9333) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9333)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9334)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9336) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9336) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9444)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9336) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9336) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9336)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9339) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9339) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9444)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9339) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9339) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9343) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9343) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9343) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9343) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3465)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6654)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9377)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9413) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9413)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9444)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9444) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9444)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9474) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9538) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9474)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9540 : FcLB (evalCNF [[12, 14], [11, 13, 14], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3032

theorem s_K5_p_9541 : FcLB (evalCNF [[14], [5, 6], [5, 9, 11], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9142

theorem s_K5_p_9542 : FcLB (evalCNF [[5, 6], [5, 9, 11], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9181

theorem s_K5_p_9543 : FcLB (evalCNF [[5, 11], [12, 14], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9544 : FcLB (evalCNF [[12, 14], [5, 9, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9543

theorem s_K5_p_9545 : FcLB (evalCNF [[5, 6], [11, 13], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9546 : FcLB (evalCNF [[5, 6], [5, 9, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9545

theorem s_K5_p_9547 : FcLB (evalCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]]) 10 :=
  have hn : isNormCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 5 false = [[6], [9, 11], [12, 14], [11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[6], [9, 11], [12, 14], [11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 5 true = [[12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 6 false = [[5], [12, 14], [9, 12, 13], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[5], [12, 14], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 6 true = [[12, 14], [5, 9, 11], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[12, 14], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 9 false = [[5, 6], [5, 11], [12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 6], [5, 11], [12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 9 true = [[5, 6], [12, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 6], [12, 14], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 11 false = [[5, 6], [5, 9], [12, 14], [13, 14], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 6], [5, 9], [12, 14], [13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 11 true = [[5, 6], [12, 14], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 6], [12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 12 false = [[14], [5, 6], [5, 9, 11], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[14], [5, 6], [5, 9, 11], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 12 true = [[5, 6], [5, 9, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 6], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 13 false = [[5, 6], [11, 14], [12, 14], [5, 9, 11], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[5, 6], [11, 14], [12, 14], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 13 true = [[5, 6], [12, 14], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[5, 6], [12, 14], [5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 14 false = [[12], [5, 6], [11, 13], [5, 9, 11]] := rfl
  have hn0_14 : isNormCNF [[12], [5, 6], [11, 13], [5, 9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6], [12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]] 14 true = [[5, 6], [5, 9, 11], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 6], [5, 9, 11], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km5 hn hn1_6 hr0_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4384 rfl (le_of_ble rfl) s_K5_p_9540) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9540) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9540)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km4 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9540) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9540)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km4 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9540) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9540)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9541) (fg_km5 hn hn1_12 hr0_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4384 rfl (le_of_ble rfl) s_K5_p_9540) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9540) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9540)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9540) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9540)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4384 rfl (le_of_ble rfl) s_K5_p_9540) (fg_km2_d2 hn hn0_5 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9542) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9540) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9540)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9541) (fg_km5 hn hn1_12 hr1_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9544 rfl (le_of_ble rfl) s_K5_p_284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km5 hn hn0_14 hr1_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9544 rfl (le_of_ble rfl) s_K5_p_284) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9542)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9541) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9542)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9541) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9542)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9541) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9541) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9541) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9541) (fg_km5 hn hn0_14 hr1_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9546 rfl (le_of_ble rfl) s_K5_p_9541) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9542)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9542)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9548 : FcLB (evalCNF [[5, 6], [12, 14], [5, 9, 11], [4, 11, 13, 14], [6, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9547

theorem s_K5_p_9549 : FcLB (evalCNF [[5, 6], [3, 12, 14], [5, 9, 11], [4, 11, 13, 14], [6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9548

theorem s_K5_p_9550 : FcLB (evalCNF [[5, 6], [3, 12, 14], [5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9549

theorem s_K5_p_9551 : FcLB (evalCNF [[5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9550

theorem s_K5_p_9552 : FcLB (evalCNF [[1, 9, 11], [3, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2509

theorem s_K5_p_9553 : FcLB (evalCNF [[3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9552

theorem s_K5_p_9554 : FcLB (evalCNF [[0, 5, 6], [3, 12, 14], [5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9550

theorem s_K5_p_9555 : FcLB (evalCNF [[5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9549

theorem s_K5_p_9556 : FcLB (evalCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9555

theorem s_K5_p_9557 : FcLB (evalCNF [[5, 6], [12, 14], [5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9548

theorem s_K5_p_9558 : FcLB (evalCNF [[5, 6], [12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9557

theorem s_K5_p_9559 : FcLB (evalCNF [[12, 14], [0, 5, 6], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9558

theorem s_K5_p_9560 : FcLB (evalCNF [[5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 13]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9135 s_K5_p_9142

theorem s_K5_p_9561 : FcLB (evalCNF [[5, 6], [4, 11, 13], [5, 9, 11], [2, 6, 9, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9560

theorem s_K5_p_9562 : FcLB (evalCNF [[5, 6], [4, 11, 13], [1, 5, 9, 11], [2, 6, 9, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9561

theorem s_K5_p_9563 : FcLB (evalCNF [[0, 5, 6], [4, 11, 13], [1, 5, 9, 11], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9562

theorem s_K5_p_9564 : FcLB (evalCNF [[0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9563

theorem s_K5_p_9565 : FcLB (evalCNF [[0, 5, 6], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9564

theorem s_K5_p_9566 : FcLB (evalCNF [[5, 6], [3, 12, 14], [5, 9, 11], [11, 13, 14], [6, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9547

theorem s_K5_p_9567 : FcLB (evalCNF [[5, 6], [3, 12, 14], [5, 9, 11], [11, 13, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9566

theorem s_K5_p_9568 : FcLB (evalCNF [[5, 6], [3, 12, 14], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9567

theorem s_K5_p_9569 : FcLB (evalCNF [[0, 5, 6], [3, 12, 14], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9568

theorem s_K5_p_9570 : FcLB (evalCNF [[5, 6], [5, 9], [12, 14], [4, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9232

theorem s_K5_p_9571 : FcLB (evalCNF [[4, 13], [5, 6], [5, 9], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9231

theorem s_K5_p_9572 : FcLB (evalCNF [[5, 6], [5, 9], [4, 13, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9571

theorem s_K5_p_9573 : FcLB (evalCNF [[14], [5, 6], [5, 9], [6, 9]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9140

theorem s_K5_p_9574 : FcLB (evalCNF [[5, 6], [5, 9], [13, 14], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9573

theorem s_K5_p_9575 : FcLB (evalCNF [[3, 14], [5, 6], [5, 9], [13, 14], [6, 9, 13]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9229 s_K5_p_9574

theorem s_K5_p_9576 : FcLB (evalCNF [[3, 14], [5, 6], [5, 9], [4, 13, 14], [6, 9, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9575

theorem s_K5_p_9577 : FcLB (evalCNF [[3, 12], [5, 6], [5, 9], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9231

theorem s_K5_p_9578 : FcLB (evalCNF [[3, 12], [4, 13], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9484

theorem s_K5_p_9579 : FcLB (evalCNF [[5], [3, 12], [4, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6413

theorem s_K5_p_9580 : FcLB (evalCNF [[5], [3, 12], [4, 13], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9484

theorem s_K5_p_9581 : FcLB (evalCNF [[4, 13], [5, 6], [5, 9], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9141

theorem s_K5_p_9582 : FcLB (evalCNF [[3], [4, 13], [5, 6], [5, 9], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9581

theorem s_K5_p_9583 : FcLB (evalCNF [[3, 12], [5, 6], [5, 9], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9180

theorem s_K5_p_9584 : FcLB (evalCNF [[4], [3, 12], [5, 6], [5, 9], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9583

theorem s_K5_p_9585 : FcLB (evalCNF [[6], [9], [3, 12], [4, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8617

theorem s_K5_p_9586 : FcLB (evalCNF [[5], [3, 12], [4, 13]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8616

theorem s_K5_p_9587 : FcLB (evalCNF [[3, 12], [4, 13], [5, 9]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9586

theorem s_K5_p_9588 : FcLB (evalCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 3 false = [[12], [4, 13], [5, 6], [5, 9]] := rfl
  have hn0_3 : isNormCNF [[12], [4, 13], [5, 6], [5, 9]] = true := rfl
  have hr1_3 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 3 true = [[4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] := rfl
  have hr0_4 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 4 false = [[13], [3, 12], [5, 6], [5, 9]] := rfl
  have hn0_4 : isNormCNF [[13], [3, 12], [5, 6], [5, 9]] = true := rfl
  have hr1_4 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 4 true = [[3, 12], [5, 6], [5, 9], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[3, 12], [5, 6], [5, 9], [6, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 5 false = [[6], [9], [3, 12], [4, 13]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [3, 12], [4, 13]] = true := rfl
  have hr1_5 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 5 true = [[3, 12], [4, 13], [6, 9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 12], [4, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 6 false = [[5], [3, 12], [4, 13], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[5], [3, 12], [4, 13], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 6 true = [[3, 12], [4, 13], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[3, 12], [4, 13], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 9 false = [[5], [3, 12], [4, 13], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[5], [3, 12], [4, 13], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 9 true = [[3, 12], [4, 13], [5, 6]] := rfl
  have hn1_9 : isNormCNF [[3, 12], [4, 13], [5, 6]] = true := rfl
  have hr0_12 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 12 false = [[3], [4, 13], [5, 6], [5, 9], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [4, 13], [5, 6], [5, 9], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 12 true = [[4, 13], [5, 6], [5, 9]] := rfl
  have hn1_12 : isNormCNF [[4, 13], [5, 6], [5, 9]] = true := rfl
  have hr0_13 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 13 false = [[4], [3, 12], [5, 6], [5, 9], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[4], [3, 12], [5, 6], [5, 9], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] 13 true = [[3, 12], [5, 6], [5, 9]] := rfl
  have hn1_13 : isNormCNF [[3, 12], [5, 6], [5, 9]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 9, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9577) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9571)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9578) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9571)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9579) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9571)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9580) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9571)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9582) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9582) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_9571)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9584) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9571) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9571)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9577) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9578) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9577) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9579) (fg_km3 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9577) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9577) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9580) (fg_km3 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9577) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9577) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9582) (fg_km3 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9577) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9577) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9584) (fg_km4 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9584) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9577) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_9577)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9579) (fg_km5 hn hn1_6 hr0_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9585 rfl (le_of_ble rfl) s_K5_p_9578) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9578) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9578)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9580) (fg_km5 hn hn1_9 hr0_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9585 rfl (le_of_ble rfl) s_K5_p_9578) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9578) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9578)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9582) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9582) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9578) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9578)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9584) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9584) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9578) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9578)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9579) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9579) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9580) (fg_km5 hn hn1_9 hr1_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9587 rfl (le_of_ble rfl) s_K5_p_9579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9579) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9579) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9582) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9579) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9579) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9584) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9584)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9580) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9580) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9582) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9580) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9580) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9584) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9584)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9582) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9582) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9584) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9582)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9589 : FcLB (evalCNF [[5, 6], [5, 9], [13, 14], [3, 12, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9232

theorem s_K5_p_9590 : FcLB (evalCNF [[5, 6], [5, 9], [3, 12, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9577

theorem s_K5_p_9591 : FcLB (evalCNF [[5, 6], [5, 9], [12, 14], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9573

theorem s_K5_p_9592 : FcLB (evalCNF [[4, 14], [5, 6], [5, 9], [12, 14], [6, 9, 12]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9230 s_K5_p_9591

theorem s_K5_p_9593 : FcLB (evalCNF [[4, 14], [5, 6], [5, 9], [3, 12, 14], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9592

theorem s_K5_p_9594 : FcLB (evalCNF [[5], [3, 12, 14], [4, 13, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2526

theorem s_K5_p_9595 : FcLB (evalCNF [[3, 12, 14], [4, 13, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3025

theorem s_K5_p_9596 : FcLB (evalCNF [[5], [3, 12, 14], [4, 13, 14], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3025

theorem s_K5_p_9597 : FcLB (evalCNF [[5], [12, 13], [3, 12, 14], [4, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6225

theorem s_K5_p_9598 : FcLB (evalCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]]) 11 :=
  have hn : isNormCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 3 false = [[5, 6], [5, 9], [12, 14], [4, 13, 14], [6, 9, 12, 13]] := rfl
  have hr1_3 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 3 true = [[5, 6], [5, 9], [4, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[5, 6], [5, 9], [4, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 4 false = [[5, 6], [5, 9], [13, 14], [3, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[5, 6], [5, 9], [13, 14], [3, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 4 true = [[5, 6], [5, 9], [3, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[5, 6], [5, 9], [3, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 5 false = [[6], [9], [3, 12, 14], [4, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [3, 12, 14], [4, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 5 true = [[3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 6 false = [[5], [3, 12, 14], [4, 13, 14], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[5], [3, 12, 14], [4, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 6 true = [[5, 9], [3, 12, 14], [4, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 9], [3, 12, 14], [4, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 9 false = [[5], [3, 12, 14], [4, 13, 14], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[5], [3, 12, 14], [4, 13, 14], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 9 true = [[5, 6], [3, 12, 14], [4, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 6], [3, 12, 14], [4, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 12 false = [[3, 14], [5, 6], [5, 9], [4, 13, 14], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[3, 14], [5, 6], [5, 9], [4, 13, 14], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 12 true = [[5, 6], [5, 9], [4, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 6], [5, 9], [4, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 13 false = [[4, 14], [5, 6], [5, 9], [3, 12, 14], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[4, 14], [5, 6], [5, 9], [3, 12, 14], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 13 true = [[5, 6], [5, 9], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 6], [5, 9], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 14 false = [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [4, 13], [5, 6], [5, 9], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [6, 9, 12, 13]] 14 true = [[5, 6], [5, 9], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 6], [5, 9], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9572) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9572) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9572) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9572) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9572) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9572) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9570) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9572) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9588)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9590) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9590) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9590) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9590) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9590) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9589) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9590) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9588)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9594) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_5 hr0_5 hr1_6 hr1_5 rfl (Or.inr ⟨rfl, hn1_6, rfl⟩) (Or.inr ⟨rfl, hn0_5, rfl⟩) rfl (le_of_ble rfl) s_K5_p_2526) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9595) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9595)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9596) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_5 hr0_5 hr1_9 hr1_5 rfl (Or.inr ⟨rfl, hn1_9, rfl⟩) (Or.inr ⟨rfl, hn0_5, rfl⟩) rfl (le_of_ble rfl) s_K5_p_3025) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9595) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9595)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9576) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9576) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9595) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9595)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9593) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9593) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9595) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9595)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9588) (fg_km4 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9588) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9595) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9595)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9594) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9594) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9596) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_6 hr1_6 hr1_9 hr0_6 rfl (Or.inr ⟨rfl, hn1_9, rfl⟩) (Or.inr ⟨rfl, hn1_6, rfl⟩) rfl (le_of_ble rfl) s_K5_p_9597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9594) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9594) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9576) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9594) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9594) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9593) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9594) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9594) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9588) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9588)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9596) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9596) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9576) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9596) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9596) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9593) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9596) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9596) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9588) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9588)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9576) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9576) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9593) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9576) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9576) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9588) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9576)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9593) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9593) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9588) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9593)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9599 : FcLB (evalCNF [[5, 6], [5, 9], [3, 12, 14], [4, 13, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9598

theorem s_K5_p_9600 : FcLB (evalCNF [[5, 6], [1, 5, 9], [3, 12, 14], [4, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9599

theorem s_K5_p_9601 : FcLB (evalCNF [[0, 5, 6], [1, 5, 9], [3, 12, 14], [4, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9600

theorem s_K5_p_9602 : FcLB (evalCNF [[3, 14], [5, 6], [5, 9, 11], [6, 9, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9143

theorem s_K5_p_9603 : FcLB (evalCNF [[3, 14], [5, 6], [5, 9, 11], [11, 13, 14], [2, 6, 9, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9602

theorem s_K5_p_9604 : FcLB (evalCNF [[3, 14], [5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9603

theorem s_K5_p_9605 : FcLB (evalCNF [[3, 14], [1, 9, 11], [2, 9, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6378

theorem s_K5_p_9606 : FcLB (evalCNF [[3, 14], [1, 9, 11], [11, 13, 14], [2, 6, 9, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9605

theorem s_K5_p_9607 : FcLB (evalCNF [[3, 14], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9606

theorem s_K5_p_9608 : FcLB (evalCNF [[0, 6], [3, 14], [1, 9, 11], [11, 13, 14], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3203

theorem s_K5_p_9609 : FcLB (evalCNF [[0, 5], [3, 14], [2, 9, 13], [11, 13, 14], [1, 5, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6404

theorem s_K5_p_9610 : FcLB (evalCNF [[3, 14], [0, 5, 6], [5, 9, 11], [11, 13, 14], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9603

theorem s_K5_p_9611 : FcLB (evalCNF [[3, 14], [5, 6], [6, 9, 13], [11, 13, 14], [1, 5, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9602

theorem s_K5_p_9612 : FcLB (evalCNF [[3, 14], [0, 5, 6], [6, 9, 13], [11, 13, 14], [1, 5, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9611

theorem s_K5_p_9613 : FcLB (evalCNF [[5, 6], [5, 9], [2, 6, 9]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9140

theorem s_K5_p_9614 : FcLB (evalCNF [[5, 6], [1, 5, 9], [2, 6, 9]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9613

theorem s_K5_p_9615 : FcLB (evalCNF [[0, 5, 6], [1, 5, 9], [2, 6, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9614

theorem s_K5_p_9616 : FcLB (evalCNF [[0, 5, 6], [1, 5, 9], [2, 6, 9, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9615

theorem s_K5_p_9617 : FcLB (evalCNF [[0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9616

theorem s_K5_p_9618 : FcLB (evalCNF [[14], [0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9617

theorem s_K5_p_9619 : FcLB (evalCNF [[5, 6], [5, 9, 11], [11, 13, 14], [2, 6, 9, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9143

theorem s_K5_p_9620 : FcLB (evalCNF [[5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9619

theorem s_K5_p_9621 : FcLB (evalCNF [[0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9620

theorem s_K5_p_9622 : FcLB (evalCNF [[3, 14], [0, 5, 6], [1, 5, 11], [2, 6, 13], [11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9432

theorem s_K5_p_9623 : FcLB (evalCNF [[3, 14], [5, 6], [5, 9], [13, 14], [2, 6, 9, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9575

theorem s_K5_p_9624 : FcLB (evalCNF [[3, 14], [5, 6], [13, 14], [1, 5, 9], [2, 6, 9, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9623

theorem s_K5_p_9625 : FcLB (evalCNF [[3, 14], [13, 14], [0, 5, 6], [1, 5, 9], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9624

theorem s_K5_p_9626 : FcLB (evalCNF [[5, 6], [6, 9], [11, 14], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9573

theorem s_K5_p_9627 : FcLB (evalCNF [[3, 14], [5, 6], [6, 9], [11, 14], [5, 9, 11]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9275 s_K5_p_9626

theorem s_K5_p_9628 : FcLB (evalCNF [[3, 14], [5, 6], [11, 14], [2, 6, 9], [5, 9, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9627

theorem s_K5_p_9629 : FcLB (evalCNF [[3, 14], [5, 6], [11, 14], [2, 6, 9], [1, 5, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9628

theorem s_K5_p_9630 : FcLB (evalCNF [[3, 14], [11, 14], [0, 5, 6], [2, 6, 9], [1, 5, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9629

theorem s_K5_p_9631 : FcLB (evalCNF [[11, 13], [5, 9, 11], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_950

theorem s_K5_p_9632 : FcLB (evalCNF [[11, 13], [0, 5, 6], [5, 9, 11], [6, 9, 13]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9135 s_K5_p_9631

theorem s_K5_p_9633 : FcLB (evalCNF [[11, 13], [0, 5, 6], [5, 9, 11], [2, 6, 9, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9632

theorem s_K5_p_9634 : FcLB (evalCNF [[11, 13], [0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9633

theorem s_K5_p_9635 : FcLB (evalCNF [[3], [11, 13], [0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9634

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9636 : FcLB (evalCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]]) 13 :=
  have hn : isNormCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] = true := rfl
  have hr0_0 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 0 false = [[3, 14], [5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] := rfl
  have hr1_0 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 0 true = [[3, 14], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] := rfl
  have hn1_0 : isNormCNF [[3, 14], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] = true := rfl
  have hr0_1 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 1 false = [[3, 14], [0, 5, 6], [5, 9, 11], [11, 13, 14], [2, 6, 9, 13]] := rfl
  have hn0_1 : isNormCNF [[3, 14], [0, 5, 6], [5, 9, 11], [11, 13, 14], [2, 6, 9, 13]] = true := rfl
  have hr1_1 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 1 true = [[3, 14], [0, 5, 6], [11, 13, 14], [2, 6, 9, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 14], [0, 5, 6], [11, 13, 14], [2, 6, 9, 13]] = true := rfl
  have hr0_2 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 2 false = [[3, 14], [0, 5, 6], [6, 9, 13], [11, 13, 14], [1, 5, 9, 11]] := rfl
  have hn0_2 : isNormCNF [[3, 14], [0, 5, 6], [6, 9, 13], [11, 13, 14], [1, 5, 9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 2 true = [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 3 false = [[14], [0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13]] := rfl
  have hn0_3 : isNormCNF [[14], [0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13]] = true := rfl
  have hr1_3 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 3 true = [[0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] = true := rfl
  have hr0_5 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 5 false = [[0, 6], [3, 14], [1, 9, 11], [11, 13, 14], [2, 6, 9, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [3, 14], [1, 9, 11], [11, 13, 14], [2, 6, 9, 13]] = true := rfl
  have hr1_5 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 5 true = [[3, 14], [11, 13, 14], [2, 6, 9, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 14], [11, 13, 14], [2, 6, 9, 13]] = true := rfl
  have hr0_6 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 6 false = [[0, 5], [3, 14], [2, 9, 13], [11, 13, 14], [1, 5, 9, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [3, 14], [2, 9, 13], [11, 13, 14], [1, 5, 9, 11]] = true := rfl
  have hr1_6 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 6 true = [[3, 14], [11, 13, 14], [1, 5, 9, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 14], [11, 13, 14], [1, 5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 9 false = [[3, 14], [0, 5, 6], [1, 5, 11], [2, 6, 13], [11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[3, 14], [0, 5, 6], [1, 5, 11], [2, 6, 13], [11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 9 true = [[3, 14], [0, 5, 6], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[3, 14], [0, 5, 6], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 11 false = [[3, 14], [13, 14], [0, 5, 6], [1, 5, 9], [2, 6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[3, 14], [13, 14], [0, 5, 6], [1, 5, 9], [2, 6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 11 true = [[3, 14], [0, 5, 6], [2, 6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 14], [0, 5, 6], [2, 6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 13 false = [[3, 14], [11, 14], [0, 5, 6], [2, 6, 9], [1, 5, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[3, 14], [11, 14], [0, 5, 6], [2, 6, 9], [1, 5, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 13 true = [[3, 14], [0, 5, 6], [1, 5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 14], [0, 5, 6], [1, 5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 14 false = [[3], [11, 13], [0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [11, 13], [0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13]] = true := rfl
  have hr1_14 : restrictCNF [[3, 14], [0, 5, 6], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 13]] 14 true = [[0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9607) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9607) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9607) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9607) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9607) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9607) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9607) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9607) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9604) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9607) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9607)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9610) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9610) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9622) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9610) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9625) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9630) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9610) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9635) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9610)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9612) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9612) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9622) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9625) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9612) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9630) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9612) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9635) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9612)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9621) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9621) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9621) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9621) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9621) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9618) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9635) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9621) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_9621)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9622) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9625) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9630) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9608) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9635) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9608)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9622) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9625) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9630) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9609) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9635) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9609)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9622) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9622) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9625) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9622) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9622) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9630) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9622) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9622) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9635) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9622)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9625) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9625) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9630) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9625) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9625) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9635) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9625)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9630) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9630) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9635) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9630)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9637 : FcLB (evalCNF [[3, 14], [0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9636

theorem s_K5_p_9638 : FcLB (evalCNF [[5, 6], [12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9273

theorem s_K5_p_9639 : FcLB (evalCNF [[5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9638

theorem s_K5_p_9640 : FcLB (evalCNF [[11, 14], [12, 14], [6, 9, 12]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_512

theorem s_K5_p_9641 : FcLB (evalCNF [[11, 14], [12, 14], [5, 9, 11], [6, 9, 12]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3204 s_K5_p_9640

theorem s_K5_p_9642 : FcLB (evalCNF [[12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9641

theorem s_K5_p_9643 : FcLB (evalCNF [[3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9642

theorem s_K5_p_9644 : FcLB (evalCNF [[12, 14], [0, 5, 6], [4, 11, 14], [5, 9, 11], [6, 9, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9638

theorem s_K5_p_9645 : FcLB (evalCNF [[4, 11], [5, 6], [5, 9, 11], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9181

theorem s_K5_p_9646 : FcLB (evalCNF [[4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9645

theorem s_K5_p_9647 : FcLB (evalCNF [[0, 5, 6], [4, 11, 14], [5, 9, 11], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9646

theorem s_K5_p_9648 : FcLB (evalCNF [[3, 14], [5, 6], [6, 9], [4, 11, 14], [5, 9, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9627

theorem s_K5_p_9649 : FcLB (evalCNF [[3, 14], [6, 9], [0, 5, 6], [4, 11, 14], [5, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9648

theorem s_K5_p_9650 : FcLB (evalCNF [[3, 12], [4, 11], [5, 6], [5, 9, 11], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9645

theorem s_K5_p_9651 : FcLB (evalCNF [[3, 12], [4, 11], [5, 9, 11], [6, 9, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9652 : FcLB (evalCNF [[4, 11], [0, 5, 6], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6420

theorem s_K5_p_9653 : FcLB (evalCNF [[12], [4, 11], [0, 5, 6], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9652

theorem s_K5_p_9654 : FcLB (evalCNF [[4, 11], [5, 6], [6, 9], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9175

theorem s_K5_p_9655 : FcLB (evalCNF [[4, 11], [6, 9], [0, 5, 6], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9654

theorem s_K5_p_9656 : FcLB (evalCNF [[3], [4, 11], [6, 9], [0, 5, 6], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9655

theorem s_K5_p_9657 : FcLB (evalCNF [[3, 12], [0, 5, 6], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3213

theorem s_K5_p_9658 : FcLB (evalCNF [[11], [3, 12], [0, 5, 6], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9657

theorem s_K5_p_9659 : FcLB (evalCNF [[3, 12], [5, 6], [5, 9, 11], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9181

theorem s_K5_p_9660 : FcLB (evalCNF [[3, 12], [0, 5, 6], [5, 9, 11], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9659

theorem s_K5_p_9661 : FcLB (evalCNF [[3, 12], [5, 9], [0, 5, 6], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9583

theorem s_K5_p_9662 : FcLB (evalCNF [[4], [3, 12], [5, 9], [0, 5, 6], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9661

theorem s_K5_p_9663 : FcLB (evalCNF [[12], [4, 11], [5, 6], [5, 11]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9519

theorem s_K5_p_9664 : FcLB (evalCNF [[4, 11], [5, 6], [5, 11], [6, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9665 : FcLB (evalCNF [[3, 12], [4, 11], [5, 6], [5, 11], [6, 12]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9663 s_K5_p_9664

theorem s_K5_p_9666 : FcLB (evalCNF [[3, 12], [4, 11], [5, 11], [6, 12], [0, 5, 6]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9665

theorem s_K5_p_9667 : FcLB (evalCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]]) 10 :=
  have hn : isNormCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr0_0 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 0 false = [[3, 12], [4, 11], [5, 6], [5, 9, 11], [6, 9, 12]] := rfl
  have hr1_0 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 0 true = [[3, 12], [4, 11], [5, 9, 11], [6, 9, 12]] := rfl
  have hn1_0 : isNormCNF [[3, 12], [4, 11], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr0_3 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 3 false = [[12], [4, 11], [0, 5, 6], [5, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[12], [4, 11], [0, 5, 6], [5, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 3 true = [[4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] := rfl
  have hn1_3 : isNormCNF [[4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr0_4 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 4 false = [[11], [3, 12], [0, 5, 6], [6, 9, 12]] := rfl
  have hn0_4 : isNormCNF [[11], [3, 12], [0, 5, 6], [6, 9, 12]] = true := rfl
  have hr1_4 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 4 true = [[3, 12], [0, 5, 6], [5, 9, 11], [6, 9, 12]] := rfl
  have hn1_4 : isNormCNF [[3, 12], [0, 5, 6], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr0_5 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 5 false = [[0, 6], [3, 12], [4, 11], [9, 11], [6, 9, 12]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [3, 12], [4, 11], [9, 11], [6, 9, 12]] = true := rfl
  have hr1_5 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 5 true = [[3, 12], [4, 11], [6, 9, 12]] := rfl
  have hn1_5 : isNormCNF [[3, 12], [4, 11], [6, 9, 12]] = true := rfl
  have hr0_6 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 6 false = [[0, 5], [3, 12], [4, 11], [9, 12], [5, 9, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [3, 12], [4, 11], [9, 12], [5, 9, 11]] = true := rfl
  have hr1_6 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 6 true = [[3, 12], [4, 11], [5, 9, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 12], [4, 11], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 9 false = [[3, 12], [4, 11], [5, 11], [6, 12], [0, 5, 6]] := rfl
  have hn0_9 : isNormCNF [[3, 12], [4, 11], [5, 11], [6, 12], [0, 5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 9 true = [[3, 12], [4, 11], [0, 5, 6]] := rfl
  have hn1_9 : isNormCNF [[3, 12], [4, 11], [0, 5, 6]] = true := rfl
  have hr0_11 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 11 false = [[4], [3, 12], [5, 9], [0, 5, 6], [6, 9, 12]] := rfl
  have hn0_11 : isNormCNF [[4], [3, 12], [5, 9], [0, 5, 6], [6, 9, 12]] = true := rfl
  have hr1_11 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 11 true = [[3, 12], [0, 5, 6], [6, 9, 12]] := rfl
  have hn1_11 : isNormCNF [[3, 12], [0, 5, 6], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 12 false = [[3], [4, 11], [6, 9], [0, 5, 6], [5, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[3], [4, 11], [6, 9], [0, 5, 6], [5, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] 12 true = [[4, 11], [0, 5, 6], [5, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[4, 11], [0, 5, 6], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 6, 9, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9651) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9651)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9651) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9651)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9651) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9651) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9651) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9651)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9651) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9651)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9650) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9651) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9651)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9646) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9646) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9646) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9646) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9646) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9653) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9656) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9646) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_9646)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9658) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9658) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9660) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9658) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9658) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9660) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9658) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9658) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9660) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9658) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9662) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9660) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_9660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9658) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9658) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9660) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9660)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9666) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9662) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9656) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3413)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9666) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9662) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9656) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6452)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9666) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9666) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9662) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9666) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9666) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9656) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9666)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9662) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9662) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9656) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9662)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9668 : FcLB (evalCNF [[5, 6], [11, 14], [3, 12, 14], [5, 9, 11], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9273

theorem s_K5_p_9669 : FcLB (evalCNF [[11, 14], [0, 5, 6], [3, 12, 14], [5, 9, 11], [6, 9, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9668

theorem s_K5_p_9670 : FcLB (evalCNF [[0, 5, 6], [3, 12, 14], [5, 9, 11], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9660

theorem s_K5_p_9671 : FcLB (evalCNF [[4, 14], [5, 9], [0, 5, 6], [3, 12, 14], [6, 9, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9593

theorem s_K5_p_9672 : FcLB (evalCNF [[5, 6], [5, 11], [6, 12], [3, 12, 14], [4, 11, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9469

theorem s_K5_p_9673 : FcLB (evalCNF [[5, 11], [6, 12], [0, 5, 6], [3, 12, 14], [4, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9672

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9674 : FcLB (evalCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]]) 12 :=
  have hn : isNormCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 0 false = [[5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 0 true = [[3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] := rfl
  have hn1_0 : isNormCNF [[3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 3 false = [[12, 14], [0, 5, 6], [4, 11, 14], [5, 9, 11], [6, 9, 12]] := rfl
  have hn0_3 : isNormCNF [[12, 14], [0, 5, 6], [4, 11, 14], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 3 true = [[0, 5, 6], [4, 11, 14], [5, 9, 11], [6, 9, 12]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 6], [4, 11, 14], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 4 false = [[11, 14], [0, 5, 6], [3, 12, 14], [5, 9, 11], [6, 9, 12]] := rfl
  have hn0_4 : isNormCNF [[11, 14], [0, 5, 6], [3, 12, 14], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 4 true = [[0, 5, 6], [3, 12, 14], [5, 9, 11], [6, 9, 12]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 6], [3, 12, 14], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 5 false = [[0, 6], [9, 11], [3, 12, 14], [4, 11, 14], [6, 9, 12]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [9, 11], [3, 12, 14], [4, 11, 14], [6, 9, 12]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 5 true = [[3, 12, 14], [4, 11, 14], [6, 9, 12]] := rfl
  have hn1_5 : isNormCNF [[3, 12, 14], [4, 11, 14], [6, 9, 12]] = true := rfl
  have hr0_6 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 6 false = [[0, 5], [9, 12], [3, 12, 14], [4, 11, 14], [5, 9, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [9, 12], [3, 12, 14], [4, 11, 14], [5, 9, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 6 true = [[3, 12, 14], [4, 11, 14], [5, 9, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 12, 14], [4, 11, 14], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 9 false = [[5, 11], [6, 12], [0, 5, 6], [3, 12, 14], [4, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 11], [6, 12], [0, 5, 6], [3, 12, 14], [4, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 9 true = [[0, 5, 6], [3, 12, 14], [4, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 11 false = [[4, 14], [5, 9], [0, 5, 6], [3, 12, 14], [6, 9, 12]] := rfl
  have hn0_11 : isNormCNF [[4, 14], [5, 9], [0, 5, 6], [3, 12, 14], [6, 9, 12]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 11 true = [[0, 5, 6], [3, 12, 14], [6, 9, 12]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6], [3, 12, 14], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 12 false = [[3, 14], [6, 9], [0, 5, 6], [4, 11, 14], [5, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[3, 14], [6, 9], [0, 5, 6], [4, 11, 14], [5, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 12 true = [[0, 5, 6], [4, 11, 14], [5, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 6], [4, 11, 14], [5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 14 false = [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [6, 9, 12]] 14 true = [[0, 5, 6], [5, 9, 11], [6, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 6], [5, 9, 11], [6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 6, 9, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9643) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9643) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9643) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9643) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6411)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9643) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9643) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9643) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9639) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9643) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9643)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9647) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9647) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9647) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9647) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9647) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9647) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9644) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9647) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9667)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9670) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9670) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9670) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9670) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9670) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9669) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9670) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9667)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3393) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3393) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6411) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3393) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3393) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9673) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3393) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3393) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9671) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3393) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3393) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9649) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3393) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3393) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3393)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6411) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6411) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9673) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6411)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6411) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6411) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9671) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6411)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6411) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6411) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9649) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6411)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6411) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6411) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6411)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9673) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9673) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9671) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9673)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9673) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9673) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9649) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9673)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9673) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9673) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9673)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9671) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9671) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9649) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9671) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9671) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9671)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9649) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9649) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9649)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9675 : FcLB (evalCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [5, 9, 11], [2, 6, 9, 12]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9674

theorem s_K5_p_9676 : FcLB (evalCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [1, 5, 9, 11], [2, 6, 9, 12]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9675

theorem s_K5_p_9677 : FcLB (evalCNF [[5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9560

theorem s_K5_p_9678 : FcLB (evalCNF [[3, 12], [5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9677

theorem s_K5_p_9679 : FcLB (evalCNF [[4, 11, 13], [5, 9, 11], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9631

theorem s_K5_p_9680 : FcLB (evalCNF [[4, 11, 13], [5, 9, 11], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9679

theorem s_K5_p_9681 : FcLB (evalCNF [[3, 12], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9680

theorem s_K5_p_9682 : FcLB (evalCNF [[12], [5, 6], [11, 13], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9545

theorem s_K5_p_9683 : FcLB (evalCNF [[5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9135

theorem s_K5_p_9684 : FcLB (evalCNF [[3], [5, 6], [11, 13], [5, 9, 11], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9135

theorem s_K5_p_9685 : FcLB (evalCNF [[3, 12], [11, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9686 : FcLB (evalCNF [[5], [3, 12], [11, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9685

theorem s_K5_p_9687 : FcLB (evalCNF [[3, 12], [11, 13], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3059

theorem s_K5_p_9688 : FcLB (evalCNF [[3, 12], [5, 6], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9689 : FcLB (evalCNF [[3, 12], [5, 6], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9688

theorem s_K5_p_9690 : FcLB (evalCNF [[11], [3, 12], [5, 6], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9688

theorem s_K5_p_9691 : FcLB (evalCNF [[3], [5, 11], [11, 13]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9126

theorem s_K5_p_9692 : FcLB (evalCNF [[3, 12], [5, 11], [11, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9691

theorem s_K5_p_9693 : FcLB (evalCNF [[3, 12], [11, 13], [5, 9, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9692

theorem s_K5_p_9694 : FcLB (evalCNF [[3], [5, 6], [5, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9131

theorem s_K5_p_9695 : FcLB (evalCNF [[3, 12], [5, 6], [5, 9]]) 4 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9694

theorem s_K5_p_9696 : FcLB (evalCNF [[13], [3, 12], [5, 6], [5, 9]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9695

theorem s_K5_p_9697 : FcLB (evalCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 3 false = [[12], [5, 6], [11, 13], [5, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[12], [5, 6], [11, 13], [5, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 3 true = [[5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] := rfl
  have hr0_5 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 5 false = [[6], [3, 12], [9, 11], [11, 13]] := rfl
  have hn0_5 : isNormCNF [[6], [3, 12], [9, 11], [11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 5 true = [[3, 12], [11, 13], [6, 9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 12], [11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 6 false = [[5], [3, 12], [11, 13], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[5], [3, 12], [11, 13], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 6 true = [[3, 12], [11, 13], [5, 9, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 12], [11, 13], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 9 false = [[3, 12], [5, 6], [5, 11], [11, 13], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[3, 12], [5, 6], [5, 11], [11, 13], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 9 true = [[3, 12], [5, 6], [11, 13]] := rfl
  have hn1_9 : isNormCNF [[3, 12], [5, 6], [11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 11 false = [[13], [3, 12], [5, 6], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[13], [3, 12], [5, 6], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 11 true = [[3, 12], [5, 6], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 12], [5, 6], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 12 false = [[3], [5, 6], [11, 13], [5, 9, 11], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [5, 6], [11, 13], [5, 9, 11], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 12 true = [[5, 6], [11, 13], [5, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[5, 6], [11, 13], [5, 9, 11]] = true := rfl
  have hr0_13 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 13 false = [[11], [3, 12], [5, 6], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[11], [3, 12], [5, 6], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[3, 12], [5, 6], [11, 13], [5, 9, 11], [6, 9, 12, 13]] 13 true = [[3, 12], [5, 6], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 12], [5, 6], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [3, 5, 6, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9683) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9683)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9683) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9683)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9683) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9683)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9683) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9683)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9684) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9683) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_9683)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9682) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9683) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9683)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9686) (fg_km5 hn hn1_6 hr0_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3815 rfl (le_of_ble rfl) s_K5_p_9687) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9687) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9367) (fg_km4 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9367) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9687) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9687)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3815 rfl (le_of_ble rfl) s_K5_p_9687) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9689) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9687) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9684) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9684) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9687) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9690) (fg_km5 hn hn1_13 hr0_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3815 rfl (le_of_ble rfl) s_K5_p_9687) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9687) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9687)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9686) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9686) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9367) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9686) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9686) (fg_km5 hn hn0_11 hr1_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9693 rfl (le_of_ble rfl) s_K5_p_9686) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9686) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9686) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9684) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9686) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9686) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9690) (fg_km5 hn hn1_13 hr1_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9693 rfl (le_of_ble rfl) s_K5_p_9686)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9367) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9367) (fg_km3 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9367) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9367) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9367) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9684) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9367) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9367) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9690) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9367)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9684) (fg_km4 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9684) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9689) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9689)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9690) (fg_km5 hn hn1_13 hr0_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9696 rfl (le_of_ble rfl) s_K5_p_9689) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9689) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9689)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9684) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9684) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9690) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9684)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9698 : FcLB (evalCNF [[3, 12], [11, 13], [0, 5, 6], [5, 9, 11], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9697

theorem s_K5_p_9699 : FcLB (evalCNF [[3, 12], [5, 6], [5, 9, 11], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9542

theorem s_K5_p_9700 : FcLB (evalCNF [[3, 12], [0, 5, 6], [5, 9, 11], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9699

theorem s_K5_p_9701 : FcLB (evalCNF [[0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9677

theorem s_K5_p_9702 : FcLB (evalCNF [[5, 6], [5, 11], [6, 12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_516

theorem s_K5_p_9703 : FcLB (evalCNF [[5, 6], [5, 11], [4, 11, 13], [6, 12, 13]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9210 s_K5_p_9702

theorem s_K5_p_9704 : FcLB (evalCNF [[3, 12], [5, 6], [5, 11], [4, 11, 13], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9703

theorem s_K5_p_9705 : FcLB (evalCNF [[3, 12], [5, 11], [0, 5, 6], [4, 11, 13], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9704

theorem s_K5_p_9706 : FcLB (evalCNF [[3, 12], [4, 13], [5, 9], [0, 5, 6], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9588

theorem s_K5_p_9707 : FcLB (evalCNF [[0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9560

theorem s_K5_p_9708 : FcLB (evalCNF [[3], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9707

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9709 : FcLB (evalCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]]) 12 :=
  have hn : isNormCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 0 false = [[3, 12], [5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 0 true = [[3, 12], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[3, 12], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 3 false = [[12], [0, 5, 6], [4, 11, 13], [5, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[12], [0, 5, 6], [4, 11, 13], [5, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 3 true = [[0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 4 false = [[3, 12], [11, 13], [0, 5, 6], [5, 9, 11], [6, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[3, 12], [11, 13], [0, 5, 6], [5, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 4 true = [[3, 12], [0, 5, 6], [5, 9, 11], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[3, 12], [0, 5, 6], [5, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 5 false = [[0, 6], [3, 12], [9, 11], [4, 11, 13], [6, 9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [3, 12], [9, 11], [4, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 5 true = [[3, 12], [4, 11, 13], [6, 9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 12], [4, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 6 false = [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 6 true = [[3, 12], [4, 11, 13], [5, 9, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 12], [4, 11, 13], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 9 false = [[3, 12], [5, 11], [0, 5, 6], [4, 11, 13], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[3, 12], [5, 11], [0, 5, 6], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 9 true = [[3, 12], [0, 5, 6], [4, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[3, 12], [0, 5, 6], [4, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 11 false = [[3, 12], [4, 13], [5, 9], [0, 5, 6], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[3, 12], [4, 13], [5, 9], [0, 5, 6], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 11 true = [[3, 12], [0, 5, 6], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 12], [0, 5, 6], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 12 false = [[3], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 12 true = [[0, 5, 6], [4, 11, 13], [5, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 6], [4, 11, 13], [5, 9, 11]] = true := rfl
  have hr0_13 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 13 false = [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[3, 12], [4, 11], [0, 5, 6], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [6, 9, 12, 13]] 13 true = [[3, 12], [0, 5, 6], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 12], [0, 5, 6], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 6, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9681) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9681) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9681) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9681) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9681) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9681) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9681) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9678) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9681) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9681)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9700) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9701)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km3 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9701)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9701)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9705) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9701)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9706) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9701)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9708) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9708) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_9701)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9701) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9701)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9700) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9700) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9700) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9700) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9700) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9698) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9700) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9667)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9705) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9706) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9708) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3440)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9705) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9706) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9708) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6458)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9705) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9705) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9706) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9705) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9705) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9708) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9705) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9705) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9667)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9706) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9706) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9708) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9706) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9706) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9706)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9708) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9708) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9667) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9708)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9710 : FcLB (evalCNF [[3, 12], [0, 5, 6], [4, 11, 13], [5, 9, 11], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9709

theorem s_K5_p_9711 : FcLB (evalCNF [[3, 12], [0, 5, 6], [4, 11, 13], [1, 5, 9, 11], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9710

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9712 : FcLB (evalCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 16 :=
  have hn : isNormCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 0 false = [[5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 0 true = [[3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 1 false = [[0, 5, 6], [3, 12, 14], [5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 6], [3, 12, 14], [5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 1 true = [[0, 5, 6], [3, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 6], [3, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 2 false = [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_2 : isNormCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 2 true = [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 3 false = [[12, 14], [0, 5, 6], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[12, 14], [0, 5, 6], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 3 true = [[0, 5, 6], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 6], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 4 false = [[0, 5, 6], [3, 12, 14], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 5, 6], [3, 12, 14], [11, 13, 14], [1, 5, 9, 11], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 4 true = [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [2, 6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 5 false = [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 5 true = [[3, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 6 false = [[0, 5], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 6 true = [[3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 9 false = [[0, 5, 6], [1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 9 true = [[0, 5, 6], [3, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 6], [3, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 11 false = [[0, 5, 6], [1, 5, 9], [3, 12, 14], [4, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 5, 6], [1, 5, 9], [3, 12, 14], [4, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 11 true = [[0, 5, 6], [3, 12, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6], [3, 12, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 12 false = [[3, 14], [0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[3, 14], [0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 12 true = [[0, 5, 6], [1, 5, 9, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 6], [1, 5, 9, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 13 false = [[0, 5, 6], [3, 12, 14], [4, 11, 14], [1, 5, 9, 11], [2, 6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[0, 5, 6], [3, 12, 14], [4, 11, 14], [1, 5, 9, 11], [2, 6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 13 true = [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 14 false = [[3, 12], [0, 5, 6], [4, 11, 13], [1, 5, 9, 11], [2, 6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [0, 5, 6], [4, 11, 13], [1, 5, 9, 11], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 6], [3, 12, 14], [1, 5, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 14 true = [[0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 6], [1, 5, 9, 11], [2, 6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9551) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9553) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9553)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9554) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9554) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9554) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9676) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9554) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9554)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9556) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9556) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9556) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9556) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9676) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9556) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9556)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9565) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9565) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9565) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9565) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9565) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9565) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9565) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9559) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9565) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9676) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9569) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9676) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4394)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9676) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6860)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9676) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9377)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9676) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9601) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9601)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9676) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9637) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9637)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9676) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9676) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9711) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9676)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9713 : FcLB (evalCNF [[5, 6], [4, 13, 14], [5, 9, 10], [10, 12, 14], [6, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9241

theorem s_K5_p_9714 : FcLB (evalCNF [[5, 6], [4, 13, 14], [5, 9, 10], [3, 10, 12, 14], [6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9713

theorem s_K5_p_9715 : FcLB (evalCNF [[5, 6], [4, 13, 14], [5, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9714

theorem s_K5_p_9716 : FcLB (evalCNF [[5, 6], [4, 13, 14], [1, 5, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9715

theorem s_K5_p_9717 : FcLB (evalCNF [[1, 9, 10], [4, 13, 14], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2652

theorem s_K5_p_9718 : FcLB (evalCNF [[4, 13, 14], [1, 5, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9717

theorem s_K5_p_9719 : FcLB (evalCNF [[0, 5, 6], [4, 13, 14], [5, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9715

theorem s_K5_p_9720 : FcLB (evalCNF [[5, 6], [4, 13, 14], [1, 5, 9, 10], [3, 10, 12, 14], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9714

theorem s_K5_p_9721 : FcLB (evalCNF [[0, 5, 6], [4, 13, 14], [1, 5, 9, 10], [3, 10, 12, 14], [6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9720

theorem s_K5_p_9722 : FcLB (evalCNF [[5, 6], [4, 13, 14], [5, 9, 10], [10, 12, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9713

theorem s_K5_p_9723 : FcLB (evalCNF [[5, 6], [4, 13, 14], [10, 12, 14], [1, 5, 9, 10], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9722

theorem s_K5_p_9724 : FcLB (evalCNF [[0, 5, 6], [4, 13, 14], [10, 12, 14], [1, 5, 9, 10], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9723

theorem s_K5_p_9725 : FcLB (evalCNF [[5, 6], [13, 14], [5, 9, 10], [3, 10, 12, 14], [6, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9241

theorem s_K5_p_9726 : FcLB (evalCNF [[5, 6], [13, 14], [5, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9725

theorem s_K5_p_9727 : FcLB (evalCNF [[5, 6], [13, 14], [1, 5, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9726

theorem s_K5_p_9728 : FcLB (evalCNF [[13, 14], [0, 5, 6], [1, 5, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9727

theorem s_K5_p_9729 : FcLB (evalCNF [[6, 12], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_9730 : FcLB (evalCNF [[10, 12], [6, 9, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9729

theorem s_K5_p_9731 : FcLB (evalCNF [[5, 10], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_9732 : FcLB (evalCNF [[10, 12], [5, 9, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9731

theorem s_K5_p_9733 : FcLB (evalCNF [[5, 6], [5, 10], [6, 12], [10, 12]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_9734 : FcLB (evalCNF [[12], [5, 6], [5, 9]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9131

theorem s_K5_p_9735 : FcLB (evalCNF [[5, 6], [6, 9, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9133

theorem s_K5_p_9736 : FcLB (evalCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]]) 6 :=
  have hn : isNormCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] 5 false = [[6], [9, 10], [10, 12]] := rfl
  have hr1_5 : restrictCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] 5 true = [[10, 12], [6, 9, 12]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] 6 false = [[5], [9, 12], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[5], [9, 12], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] 6 true = [[10, 12], [5, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[10, 12], [5, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] 9 false = [[5, 6], [5, 10], [6, 12], [10, 12]] := rfl
  have hn0_9 : isNormCNF [[5, 6], [5, 10], [6, 12], [10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] 9 true = [[5, 6], [10, 12]] := rfl
  have hn1_9 : isNormCNF [[5, 6], [10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] 10 false = [[12], [5, 6], [5, 9]] := rfl
  have hn0_10 : isNormCNF [[12], [5, 6], [5, 9]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] 10 true = [[5, 6], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[5, 6], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] 12 false = [[10], [5, 6], [6, 9]] := rfl
  have hn0_12 : isNormCNF [[10], [5, 6], [6, 9]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6], [10, 12], [5, 9, 10], [6, 9, 12]] 12 true = [[5, 6], [5, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[5, 6], [5, 9, 10]] = true := rfl
  cnf_first_gate (vs := [5, 6, 9, 10, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9730) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9730) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9730) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9730) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9730)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9732) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9732) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9732) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9732)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9733) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9733) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9403) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9733) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9733) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9403) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9403)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9734) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9734) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9735) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9735)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_9737 : FcLB (evalCNF [[5, 6], [3, 10, 12], [5, 9, 10], [6, 9, 12]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9736 s_K5_p_9234

theorem s_K5_p_9738 : FcLB (evalCNF [[5, 6], [3, 10, 12], [5, 9, 10], [2, 6, 9, 12]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9737

theorem s_K5_p_9739 : FcLB (evalCNF [[5, 6], [3, 10, 12], [1, 5, 9, 10], [2, 6, 9, 12]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9738

theorem s_K5_p_9740 : FcLB (evalCNF [[0, 5, 6], [3, 10, 12], [1, 5, 9, 10], [2, 6, 9, 12]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9739

theorem s_K5_p_9741 : FcLB (evalCNF [[0, 5, 6], [1, 5, 9, 10], [2, 6, 9, 12], [3, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9740

theorem s_K5_p_9742 : FcLB (evalCNF [[0, 5, 6], [1, 5, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9741

theorem s_K5_p_9743 : FcLB (evalCNF [[5, 6], [10, 14], [4, 13, 14], [5, 9, 10], [6, 9, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9233

theorem s_K5_p_9744 : FcLB (evalCNF [[5, 6], [3, 10, 14], [4, 13, 14], [5, 9, 10], [6, 9, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9743

theorem s_K5_p_9745 : FcLB (evalCNF [[10, 14], [13, 14], [6, 9, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_527

theorem s_K5_p_9746 : FcLB (evalCNF [[10, 14], [13, 14], [5, 9, 10], [6, 9, 13]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3241 s_K5_p_9745

theorem s_K5_p_9747 : FcLB (evalCNF [[10, 14], [4, 13, 14], [5, 9, 10], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9746

theorem s_K5_p_9748 : FcLB (evalCNF [[3, 10, 14], [4, 13, 14], [5, 9, 10], [6, 9, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9747

theorem s_K5_p_9749 : FcLB (evalCNF [[10, 14], [0, 5, 6], [4, 13, 14], [5, 9, 10], [6, 9, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9743

end FcKernel.Certs
