import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c7
import FcKernel.Certs.K5_p_c8
import FcKernel.Certs.K5_p_c10
import FcKernel.Certs.K5_p_c13
import FcKernel.Certs.K5_p_c16
import FcKernel.Certs.K5_p_c17

namespace FcKernel.Certs

theorem s_K5_p_4500 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4499

theorem s_K5_p_4501 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [2, 6, 9, 13], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4500

theorem s_K5_p_4502 : FcLB (evalCNF [[6, 7], [9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_863

theorem s_K5_p_4503 : FcLB (evalCNF [[6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4502

theorem s_K5_p_4504 : FcLB (evalCNF [[9, 11], [11, 14], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_147

theorem s_K5_p_4505 : FcLB (evalCNF [[9, 11], [11, 14], [6, 9, 12], [7, 12, 14]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2023 s_K5_p_4504

theorem s_K5_p_4506 : FcLB (evalCNF [[9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4505

theorem s_K5_p_4507 : FcLB (evalCNF [[1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4506

theorem s_K5_p_4508 : FcLB (evalCNF [[0, 6], [12, 14], [1, 9, 11], [4, 11, 14], [6, 9, 12]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3392

theorem s_K5_p_4509 : FcLB (evalCNF [[9, 11], [0, 6, 7], [4, 11, 14], [6, 9, 12], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4502

theorem s_K5_p_4510 : FcLB (evalCNF [[0, 6, 7], [4, 11, 14], [6, 9, 12], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4430

theorem s_K5_p_4511 : FcLB (evalCNF [[1, 11], [6, 12], [0, 6, 7], [4, 11, 14], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4340

theorem s_K5_p_4512 : FcLB (evalCNF [[6, 7], [11, 14], [1, 9, 11], [6, 9, 12], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_863

theorem s_K5_p_4513 : FcLB (evalCNF [[11, 14], [0, 6, 7], [1, 9, 11], [6, 9, 12], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4512

theorem s_K5_p_4514 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [6, 9, 12], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4436

theorem s_K5_p_4515 : FcLB (evalCNF [[6, 7], [7, 12], [9, 11], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4343

theorem s_K5_p_4516 : FcLB (evalCNF [[4, 11], [6, 7], [7, 12], [9, 11], [6, 9, 12]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_956 s_K5_p_4515

theorem s_K5_p_4517 : FcLB (evalCNF [[4, 11], [6, 7], [7, 12], [1, 9, 11], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4516

theorem s_K5_p_4518 : FcLB (evalCNF [[4, 11], [7, 12], [0, 6, 7], [1, 9, 11], [6, 9, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4517

theorem s_K5_p_4519 : FcLB (evalCNF [[6, 7], [6, 9], [7, 14], [9, 11], [4, 11, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_160

theorem s_K5_p_4520 : FcLB (evalCNF [[6, 7], [6, 9], [7, 14], [1, 9, 11], [4, 11, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4519

theorem s_K5_p_4521 : FcLB (evalCNF [[6, 9], [7, 14], [0, 6, 7], [1, 9, 11], [4, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4520

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4522 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]]) 12 :=
  have hn : isNormCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 0 false = [[6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 0 true = [[1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 1 false = [[9, 11], [0, 6, 7], [4, 11, 14], [6, 9, 12], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 11], [0, 6, 7], [4, 11, 14], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 1 true = [[0, 6, 7], [4, 11, 14], [6, 9, 12], [7, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [4, 11, 14], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 4 false = [[11, 14], [0, 6, 7], [1, 9, 11], [6, 9, 12], [7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[11, 14], [0, 6, 7], [1, 9, 11], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 4 true = [[0, 6, 7], [1, 9, 11], [6, 9, 12], [7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 7], [1, 9, 11], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 6 false = [[0, 7], [9, 12], [1, 9, 11], [4, 11, 14], [7, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [9, 12], [1, 9, 11], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 6 true = [[1, 9, 11], [4, 11, 14], [7, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 11], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 7 false = [[0, 6], [12, 14], [1, 9, 11], [4, 11, 14], [6, 9, 12]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [12, 14], [1, 9, 11], [4, 11, 14], [6, 9, 12]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 7 true = [[1, 9, 11], [4, 11, 14], [6, 9, 12]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 11], [4, 11, 14], [6, 9, 12]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 9 false = [[1, 11], [6, 12], [0, 6, 7], [4, 11, 14], [7, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [6, 12], [0, 6, 7], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 9 true = [[0, 6, 7], [4, 11, 14], [7, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 7], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 11 false = [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 11 true = [[0, 6, 7], [6, 9, 12], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 7], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 12 false = [[6, 9], [7, 14], [0, 6, 7], [1, 9, 11], [4, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 9], [7, 14], [0, 6, 7], [1, 9, 11], [4, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 12 true = [[0, 6, 7], [1, 9, 11], [4, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 14 false = [[4, 11], [7, 12], [0, 6, 7], [1, 9, 11], [6, 9, 12]] := rfl
  have hn0_14 : isNormCNF [[4, 11], [7, 12], [0, 6, 7], [1, 9, 11], [6, 9, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [7, 12, 14]] 14 true = [[0, 6, 7], [1, 9, 11], [6, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 7], [1, 9, 11], [6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 9, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4507) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4507) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4507) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4507) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4507) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4507) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4507) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4503) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4507) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4507)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4510) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4510)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4510) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4510)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4510) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4510)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4510) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4510) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4510) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4510)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4509) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4510) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4510)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4514) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4514) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4514) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4514) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4514) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4513) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4514) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4518)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2028) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2028) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4508) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2028) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2028) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4511) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2028) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2028) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2028) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2028) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4521) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2028) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2028) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4518) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2028)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4508) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4508) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4511) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4508) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4508) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4508) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4508) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4521) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4508) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4508) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4518) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4508)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4511) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4511) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4511) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4511) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4521) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4511) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4511) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4518) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4511)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4521) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4518) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4445)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4521) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4521) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4518) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4521)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4523 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [6, 9, 12], [3, 7, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4522

theorem s_K5_p_4524 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [2, 6, 9, 12], [3, 7, 12, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4523

theorem s_K5_p_4525 : FcLB (evalCNF [[6, 7], [7, 12], [9, 11], [4, 11, 13], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_957

theorem s_K5_p_4526 : FcLB (evalCNF [[6, 7], [7, 12], [4, 11, 13], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4446

theorem s_K5_p_4527 : FcLB (evalCNF [[6, 7], [7, 12], [11, 13], [1, 9, 11], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_957

theorem s_K5_p_4528 : FcLB (evalCNF [[6, 7], [7, 12], [1, 9, 11], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4447

theorem s_K5_p_4529 : FcLB (evalCNF [[9, 11], [4, 11, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_240

theorem s_K5_p_4530 : FcLB (evalCNF [[1, 9, 11], [4, 11, 13], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4529

theorem s_K5_p_4531 : FcLB (evalCNF [[7], [1, 9, 11], [4, 11, 13], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4530

theorem s_K5_p_4532 : FcLB (evalCNF [[1, 9, 11], [4, 11, 13], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3303

theorem s_K5_p_4533 : FcLB (evalCNF [[7], [1, 9, 11], [4, 11, 13], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3303

theorem s_K5_p_4534 : FcLB (evalCNF [[9, 13], [1, 9, 11], [4, 11, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1946

theorem s_K5_p_4535 : FcLB (evalCNF [[7], [9, 13], [1, 9, 11], [4, 11, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4534

theorem s_K5_p_4536 : FcLB (evalCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]]) 11 :=
  have hn : isNormCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 1 false = [[6, 7], [7, 12], [9, 11], [4, 11, 13], [6, 9, 12, 13]] := rfl
  have hr1_1 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 1 true = [[6, 7], [7, 12], [4, 11, 13], [6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[6, 7], [7, 12], [4, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 4 false = [[6, 7], [7, 12], [11, 13], [1, 9, 11], [6, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[6, 7], [7, 12], [11, 13], [1, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 4 true = [[6, 7], [7, 12], [1, 9, 11], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[6, 7], [7, 12], [1, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 6 false = [[7], [1, 9, 11], [4, 11, 13], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[7], [1, 9, 11], [4, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 6 true = [[7, 12], [1, 9, 11], [4, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[7, 12], [1, 9, 11], [4, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 7 false = [[6], [12], [1, 9, 11], [4, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[6], [12], [1, 9, 11], [4, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 7 true = [[1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 9 false = [[1, 11], [6, 7], [7, 12], [4, 11, 13], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [6, 7], [7, 12], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 9 true = [[6, 7], [7, 12], [4, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [7, 12], [4, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 11 false = [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 11 true = [[6, 7], [7, 12], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [7, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 12 false = [[7], [1, 9, 11], [4, 11, 13], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[7], [1, 9, 11], [4, 11, 13], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 12 true = [[6, 7], [1, 9, 11], [4, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [1, 9, 11], [4, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 13 false = [[4, 11], [6, 7], [7, 12], [1, 9, 11], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[4, 11], [6, 7], [7, 12], [1, 9, 11], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [7, 12], [1, 9, 11], [4, 11, 13], [6, 9, 12, 13]] 13 true = [[6, 7], [7, 12], [1, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [7, 12], [1, 9, 11]] = true := rfl
  cnf_first_gate (vs := [1, 4, 6, 7, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4526) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4526) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4526) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4526) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4526) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4526) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4525) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4526) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4526)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4528) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4528) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4528) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4528) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4528) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4527) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4528) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4517)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4531) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4531) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_6 hr1_6 hr0_7 hr0_6 rfl (Or.inr ⟨rfl, hn0_7, rfl⟩) (Or.inr ⟨rfl, hn1_6, rfl⟩) rfl (le_of_ble rfl) s_K5_p_4530) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4532)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4531) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4531) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4366) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4531) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4531) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4460) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4531) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4531) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4533) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_6 hr1_6 hr1_12 hr0_6 rfl (Or.inr ⟨rfl, hn1_12, rfl⟩) (Or.inr ⟨rfl, hn1_6, rfl⟩) rfl (le_of_ble rfl) s_K5_p_4535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4531) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4531) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4517) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4517)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4366) (fg_km4 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4366) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4532) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4532)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4460) (fg_km4 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4460) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4532) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4532)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4533) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_7 hr0_7 hr1_12 hr1_7 rfl (Or.inr ⟨rfl, hn1_12, rfl⟩) (Or.inr ⟨rfl, hn0_7, rfl⟩) rfl (le_of_ble rfl) s_K5_p_3303) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4532) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4532)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4517) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4517) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4532) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4532)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4366) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4366) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4460) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4366) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4366) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4533) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4366) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4366) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4517) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4366)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4460) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4460) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4533) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4460) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4460) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4517) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4460)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4533) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4533) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4517) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4517)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4537 : FcLB (evalCNF [[6, 7], [1, 9, 11], [3, 7, 12], [4, 11, 13], [6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4536

theorem s_K5_p_4538 : FcLB (evalCNF [[6, 7], [1, 9, 11], [3, 7, 12], [4, 11, 13], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4537

theorem s_K5_p_4539 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12], [4, 11, 13], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4538

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4540 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 16 :=
  have hn : isNormCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 0 false = [[6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 0 true = [[1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 1 false = [[9, 11], [0, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[9, 11], [0, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 1 true = [[0, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_2 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 2 false = [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_2 : isNormCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 2 true = [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 3 false = [[0, 6, 7], [1, 9, 11], [7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 6, 7], [1, 9, 11], [7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 3 true = [[0, 6, 7], [1, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 7], [1, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 4 false = [[0, 6, 7], [1, 9, 11], [11, 13, 14], [3, 7, 12, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 6, 7], [1, 9, 11], [11, 13, 14], [3, 7, 12, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 4 true = [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 6 false = [[0, 7], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 6 true = [[1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 7 false = [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 7 true = [[1, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 11], [4, 11, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 9 false = [[1, 11], [0, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [0, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 9 true = [[0, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 11 false = [[1, 9], [0, 6, 7], [4, 13, 14], [3, 7, 12, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [0, 6, 7], [4, 13, 14], [3, 7, 12, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 11 true = [[0, 6, 7], [3, 7, 12, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 7], [3, 7, 12, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 12 false = [[0, 6, 7], [1, 9, 11], [3, 7, 14], [2, 6, 9, 13], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [2, 6, 9, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 12 true = [[0, 6, 7], [1, 9, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 7], [1, 9, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 13 false = [[0, 6, 7], [1, 9, 11], [4, 11, 14], [2, 6, 9, 12], [3, 7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 6, 7], [1, 9, 11], [4, 11, 14], [2, 6, 9, 12], [3, 7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 13 true = [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 14 false = [[0, 6, 7], [1, 9, 11], [3, 7, 12], [4, 11, 13], [2, 6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12], [4, 11, 13], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]] 14 true = [[0, 6, 7], [1, 9, 11], [2, 6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 7], [1, 9, 11], [2, 6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4391) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4393) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4393)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4396) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4396) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4396) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4396) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4396) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4396) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4396) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4396) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4396) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4395) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4396) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4396)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4466) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4466) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4466) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4466) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4524) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4466) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4466)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4524) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4469) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4473) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4473) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4524) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4473) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4473) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4524) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2514)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4524) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4394) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4394)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4524) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4228)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4524) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4464) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4464)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4524) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4501) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4501)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4524) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4524) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4539) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4524)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4541 : FcLB (evalCNF [[6, 7], [9, 10], [13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_177

theorem s_K5_p_4542 : FcLB (evalCNF [[6, 7], [9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4541

theorem s_K5_p_4543 : FcLB (evalCNF [[6, 7], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4229

theorem s_K5_p_4544 : FcLB (evalCNF [[6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 12 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4542 s_K5_p_4543

theorem s_K5_p_4545 : FcLB (evalCNF [[9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1779

theorem s_K5_p_4546 : FcLB (evalCNF [[1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4545

theorem s_K5_p_4547 : FcLB (evalCNF [[9, 10], [0, 6, 7], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4542 s_K5_p_4545

theorem s_K5_p_4548 : FcLB (evalCNF [[0, 6, 7], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4543

theorem s_K5_p_4549 : FcLB (evalCNF [[6, 7], [13, 14], [1, 9, 10], [6, 9, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4541

theorem s_K5_p_4550 : FcLB (evalCNF [[13, 14], [1, 9, 10], [6, 9, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2040

theorem s_K5_p_4551 : FcLB (evalCNF [[13, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12, 13], [7, 10, 12, 14]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4549 s_K5_p_4550

theorem s_K5_p_4552 : FcLB (evalCNF [[7], [9, 10], [9, 12]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1041

theorem s_K5_p_4553 : FcLB (evalCNF [[7, 10], [9, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_4554 : FcLB (evalCNF [[9, 10], [7, 10, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4553

theorem s_K5_p_4555 : FcLB (evalCNF [[6], [9, 10], [10, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1043

theorem s_K5_p_4556 : FcLB (evalCNF [[6, 9], [9, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_4557 : FcLB (evalCNF [[9, 10], [6, 9, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4556

theorem s_K5_p_4558 : FcLB (evalCNF [[10], [6, 7], [6, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1190

theorem s_K5_p_4559 : FcLB (evalCNF [[6, 7], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_4560 : FcLB (evalCNF [[6, 7], [7, 10, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4559

theorem s_K5_p_4561 : FcLB (evalCNF [[9], [6, 7], [7, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1192

theorem s_K5_p_4562 : FcLB (evalCNF [[6, 7], [6, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_4563 : FcLB (evalCNF [[6, 7], [6, 9, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4562

theorem s_K5_p_4564 : FcLB (evalCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]]) 6 :=
  have hn : isNormCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] 6 false = [[7], [9, 10], [9, 12]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] 6 true = [[9, 10], [7, 10, 12]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] 7 false = [[6], [9, 10], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[6], [9, 10], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] 7 true = [[9, 10], [6, 9, 12]] := rfl
  have hn1_7 : isNormCNF [[9, 10], [6, 9, 12]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] 9 false = [[10], [6, 7], [6, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [6, 7], [6, 12]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] 9 true = [[6, 7], [7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] 10 false = [[9], [6, 7], [7, 12]] := rfl
  have hn0_10 : isNormCNF [[9], [6, 7], [7, 12]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] 10 true = [[6, 7], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] 12 false = [[6, 7], [6, 9], [7, 10], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[6, 7], [6, 9], [7, 10], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] 12 true = [[6, 7], [9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [9, 10]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9, 10, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4554) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4554) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4554) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4554) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4554)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4557) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4557) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4555) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4557) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4557)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4558) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4558) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4560) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4558) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4558) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4560) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4560)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4561) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4561) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4563) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4563)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_4565 : FcLB (evalCNF [[6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4564 s_K5_p_864

theorem s_K5_p_4566 : FcLB (evalCNF [[6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4565

theorem s_K5_p_4567 : FcLB (evalCNF [[6, 7], [1, 9, 10], [6, 9, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4566

theorem s_K5_p_4568 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [6, 9, 12, 13], [7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4567

theorem s_K5_p_4569 : FcLB (evalCNF [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4564

theorem s_K5_p_4570 : FcLB (evalCNF [[4], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4564

theorem s_K5_p_4571 : FcLB (evalCNF [[4, 14], [9, 10], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4572 : FcLB (evalCNF [[6], [4, 14], [9, 10], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4571

theorem s_K5_p_4573 : FcLB (evalCNF [[4], [9, 10], [9, 12]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1041

theorem s_K5_p_4574 : FcLB (evalCNF [[4, 14], [9, 10], [9, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4573

theorem s_K5_p_4575 : FcLB (evalCNF [[7], [4, 14], [9, 10], [9, 12]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4574

theorem s_K5_p_4576 : FcLB (evalCNF [[4, 14], [9, 10], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2142

theorem s_K5_p_4577 : FcLB (evalCNF [[4, 14], [6, 7], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4578 : FcLB (evalCNF [[4, 14], [6, 7], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4577

theorem s_K5_p_4579 : FcLB (evalCNF [[4, 14], [6, 7], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4580 : FcLB (evalCNF [[9], [4, 14], [6, 7], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4579

theorem s_K5_p_4581 : FcLB (evalCNF [[6, 7], [6, 9], [9, 10], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4582 : FcLB (evalCNF [[4, 14], [6, 7], [6, 9], [9, 10], [7, 10, 14]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_175 s_K5_p_4581

theorem s_K5_p_4583 : FcLB (evalCNF [[4], [6, 9], [9, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4556

theorem s_K5_p_4584 : FcLB (evalCNF [[4, 14], [6, 9], [9, 10]]) 4 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4583

theorem s_K5_p_4585 : FcLB (evalCNF [[4, 14], [9, 10], [6, 9, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4584

theorem s_K5_p_4586 : FcLB (evalCNF [[4], [6, 7], [6, 12]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1190

theorem s_K5_p_4587 : FcLB (evalCNF [[4, 14], [6, 7], [6, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4586

theorem s_K5_p_4588 : FcLB (evalCNF [[10], [4, 14], [6, 7], [6, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4587

theorem s_K5_p_4589 : FcLB (evalCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]]) 9 :=
  have hn : isNormCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 4 false = [[14], [6, 7], [9, 10], [6, 9, 12]] := rfl
  have hn0_4 : isNormCNF [[14], [6, 7], [9, 10], [6, 9, 12]] = true := rfl
  have hr1_4 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 4 true = [[6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] := rfl
  have hr0_6 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 6 false = [[7], [4, 14], [9, 10], [9, 12]] := rfl
  have hn0_6 : isNormCNF [[7], [4, 14], [9, 10], [9, 12]] = true := rfl
  have hr1_6 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 6 true = [[4, 14], [9, 10], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[4, 14], [9, 10], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 7 false = [[6], [4, 14], [9, 10], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [4, 14], [9, 10], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 7 true = [[4, 14], [9, 10], [6, 9, 12]] := rfl
  have hn1_7 : isNormCNF [[4, 14], [9, 10], [6, 9, 12]] = true := rfl
  have hr0_9 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 9 false = [[10], [4, 14], [6, 7], [6, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [4, 14], [6, 7], [6, 12]] = true := rfl
  have hr1_9 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 9 true = [[4, 14], [6, 7], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[4, 14], [6, 7], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 10 false = [[9], [4, 14], [6, 7], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [4, 14], [6, 7], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 10 true = [[4, 14], [6, 7], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[4, 14], [6, 7], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 12 false = [[4, 14], [6, 7], [6, 9], [9, 10], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[4, 14], [6, 7], [6, 9], [9, 10], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 12 true = [[4, 14], [6, 7], [9, 10]] := rfl
  have hn1_12 : isNormCNF [[4, 14], [6, 7], [9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 14 false = [[4], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[4], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[4, 14], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12, 14]] 14 true = [[6, 7], [9, 10], [6, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [9, 10], [6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [4, 6, 7, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4569) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4569) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4569) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4569) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4569) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_870) (fg_km4 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4569) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_4569)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4572) (fg_km5 hn hn1_7 hr0_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4575 rfl (le_of_ble rfl) s_K5_p_4576) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4576) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4576)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4575 rfl (le_of_ble rfl) s_K5_p_4576) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4578) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4576) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4576)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4580) (fg_km5 hn hn1_10 hr0_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4575 rfl (le_of_ble rfl) s_K5_p_4576) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4576) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4576)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4582) (fg_km4 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4582) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4576) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4576)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km4 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4576) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4576)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4572) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4572) (fg_km5 hn hn0_9 hr1_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4585 rfl (le_of_ble rfl) s_K5_p_4572) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4572) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4572) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4580) (fg_km5 hn hn1_10 hr1_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4585 rfl (le_of_ble rfl) s_K5_p_4572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4572) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4572) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4582) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4572) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4572) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4570)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4580) (fg_km5 hn hn1_10 hr0_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4588 rfl (le_of_ble rfl) s_K5_p_4578) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4578) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4578)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4582) (fg_km4 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4582) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4578) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4578)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km4 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4578) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4578)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4580) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4580) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4582) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4580) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4580) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4570)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4582) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4582) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4582)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4590 : FcLB (evalCNF [[4, 14], [6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4589

theorem s_K5_p_4591 : FcLB (evalCNF [[4, 14], [9, 10], [6, 9, 12], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_891

theorem s_K5_p_4592 : FcLB (evalCNF [[4, 14], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4591

theorem s_K5_p_4593 : FcLB (evalCNF [[4, 14], [9, 10], [0, 6, 7], [6, 9, 12], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4589

theorem s_K5_p_4594 : FcLB (evalCNF [[4, 14], [6, 7], [6, 9, 12], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_865

theorem s_K5_p_4595 : FcLB (evalCNF [[4, 14], [0, 6, 7], [6, 9, 12], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4594

theorem s_K5_p_4596 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4566

theorem s_K5_p_4597 : FcLB (evalCNF [[4, 14], [6, 7], [6, 9], [1, 9, 10], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4582

theorem s_K5_p_4598 : FcLB (evalCNF [[4, 14], [6, 9], [0, 6, 7], [1, 9, 10], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4597

theorem s_K5_p_4599 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4565

theorem s_K5_p_4600 : FcLB (evalCNF [[4], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4599

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4601 : FcLB (evalCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]]) 12 :=
  have hn : isNormCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 0 false = [[4, 14], [6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 0 true = [[4, 14], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[4, 14], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 1 false = [[4, 14], [9, 10], [0, 6, 7], [6, 9, 12], [7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[4, 14], [9, 10], [0, 6, 7], [6, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 1 true = [[4, 14], [0, 6, 7], [6, 9, 12], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[4, 14], [0, 6, 7], [6, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 4 false = [[14], [0, 6, 7], [1, 9, 10], [6, 9, 12]] := rfl
  have hn0_4 : isNormCNF [[14], [0, 6, 7], [1, 9, 10], [6, 9, 12]] = true := rfl
  have hr1_4 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 4 true = [[0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 6 false = [[0, 7], [4, 14], [9, 12], [1, 9, 10], [7, 10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [4, 14], [9, 12], [1, 9, 10], [7, 10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 6 true = [[4, 14], [1, 9, 10], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[4, 14], [1, 9, 10], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 7 false = [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 7 true = [[4, 14], [1, 9, 10], [6, 9, 12]] := rfl
  have hn1_7 : isNormCNF [[4, 14], [1, 9, 10], [6, 9, 12]] = true := rfl
  have hr0_9 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 9 false = [[1, 10], [4, 14], [6, 12], [0, 6, 7], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [4, 14], [6, 12], [0, 6, 7], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 9 true = [[4, 14], [0, 6, 7], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[4, 14], [0, 6, 7], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 10 false = [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 10 true = [[4, 14], [0, 6, 7], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[4, 14], [0, 6, 7], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 12 false = [[4, 14], [6, 9], [0, 6, 7], [1, 9, 10], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[4, 14], [6, 9], [0, 6, 7], [1, 9, 10], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 12 true = [[4, 14], [0, 6, 7], [1, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[4, 14], [0, 6, 7], [1, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 14 false = [[4], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[4], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] 14 true = [[0, 6, 7], [1, 9, 10], [6, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 7], [1, 9, 10], [6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4592) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4592) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4592) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2070)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4592) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4592) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4592) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4592) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4590) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4592) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4592)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4595) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4595) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4595) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4595) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4595) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4595) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4593) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4595) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4595)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km3 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4596)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km3 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4596)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km3 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4596)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4596)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4598) (fg_km3 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4596)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km4 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4596) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_4596)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2070)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2070)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2070)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4598) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2070)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2070)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4598) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3273)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4598) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4276)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4598) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4445)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4598) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4598) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4600)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4602 : FcLB (evalCNF [[6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4564

theorem s_K5_p_4603 : FcLB (evalCNF [[4, 13], [9, 10], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4604 : FcLB (evalCNF [[7], [4, 13], [9, 10], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4603

theorem s_K5_p_4605 : FcLB (evalCNF [[4], [7, 10], [9, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4553

theorem s_K5_p_4606 : FcLB (evalCNF [[4, 13], [7, 10], [9, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4605

theorem s_K5_p_4607 : FcLB (evalCNF [[4, 13], [9, 10], [7, 10, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4606

theorem s_K5_p_4608 : FcLB (evalCNF [[4, 13], [9, 10], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3338

theorem s_K5_p_4609 : FcLB (evalCNF [[4, 13], [6, 7], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4610 : FcLB (evalCNF [[10], [4, 13], [6, 7], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4609

theorem s_K5_p_4611 : FcLB (evalCNF [[4, 13], [6, 7], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4612 : FcLB (evalCNF [[4, 13], [6, 7], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4611

theorem s_K5_p_4613 : FcLB (evalCNF [[6, 7], [7, 10], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4614 : FcLB (evalCNF [[13], [6, 7], [7, 10], [9, 10]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4613

theorem s_K5_p_4615 : FcLB (evalCNF [[6, 7], [7, 10], [9, 10], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4616 : FcLB (evalCNF [[4, 13], [6, 7], [7, 10], [9, 10], [6, 9, 13]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4614 s_K5_p_4615

theorem s_K5_p_4617 : FcLB (evalCNF [[4], [9, 10], [10, 12]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1043

theorem s_K5_p_4618 : FcLB (evalCNF [[4, 13], [9, 10], [10, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4617

theorem s_K5_p_4619 : FcLB (evalCNF [[6], [4, 13], [9, 10], [10, 12]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4618

theorem s_K5_p_4620 : FcLB (evalCNF [[4], [6, 7], [7, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4559

theorem s_K5_p_4621 : FcLB (evalCNF [[4, 13], [6, 7], [7, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4620

theorem s_K5_p_4622 : FcLB (evalCNF [[4, 13], [6, 7], [7, 10, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4621

theorem s_K5_p_4623 : FcLB (evalCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 4 false = [[13], [6, 7], [9, 10], [7, 10, 12]] := rfl
  have hn0_4 : isNormCNF [[13], [6, 7], [9, 10], [7, 10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 4 true = [[6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] := rfl
  have hr0_6 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 6 false = [[7], [4, 13], [9, 10], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[7], [4, 13], [9, 10], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 6 true = [[4, 13], [9, 10], [7, 10, 12]] := rfl
  have hn1_6 : isNormCNF [[4, 13], [9, 10], [7, 10, 12]] = true := rfl
  have hr0_7 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 7 false = [[6], [4, 13], [9, 10], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[6], [4, 13], [9, 10], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 7 true = [[4, 13], [9, 10], [6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[4, 13], [9, 10], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 9 false = [[10], [4, 13], [6, 7], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [4, 13], [6, 7], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 9 true = [[4, 13], [6, 7], [7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[4, 13], [6, 7], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 10 false = [[9], [4, 13], [6, 7], [7, 12]] := rfl
  have hn0_10 : isNormCNF [[9], [4, 13], [6, 7], [7, 12]] = true := rfl
  have hr1_10 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 10 true = [[4, 13], [6, 7], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[4, 13], [6, 7], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 12 false = [[4, 13], [6, 7], [7, 10], [9, 10], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[4, 13], [6, 7], [7, 10], [9, 10], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 12 true = [[4, 13], [6, 7], [9, 10]] := rfl
  have hn1_12 : isNormCNF [[4, 13], [6, 7], [9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 13 false = [[4], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[4], [6, 7], [9, 10], [6, 9, 12], [7, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[4, 13], [6, 7], [9, 10], [7, 10, 12], [6, 9, 12, 13]] 13 true = [[6, 7], [9, 10], [7, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [9, 10], [7, 10, 12]] = true := rfl
  cnf_first_gate (vs := [4, 6, 7, 9, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4602) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4602) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4602) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4602) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4602) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_960) (fg_km4 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4602) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_4602)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4604) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4604) (fg_km5 hn hn0_7 hr1_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4607 rfl (le_of_ble rfl) s_K5_p_4604) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4604) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4604) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4610) (fg_km5 hn hn1_9 hr1_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4607 rfl (le_of_ble rfl) s_K5_p_4604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4604) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4604) (fg_km5 hn hn0_10 hr1_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4607 rfl (le_of_ble rfl) s_K5_p_4604) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4604) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4604) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4616) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4604) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4604) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4570)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4610) (fg_km5 hn hn1_9 hr0_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4619 rfl (le_of_ble rfl) s_K5_p_4608) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4608) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4608)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4619 rfl (le_of_ble rfl) s_K5_p_4608) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4612) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4608) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4608)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4616) (fg_km4 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4616) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4608) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4608)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4608) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4608)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4610) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4610) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4622 rfl (le_of_ble rfl) s_K5_p_4610) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4610) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4610) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4616) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4610) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4610) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4570)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4616) (fg_km4 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4616) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4612) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4612)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4612) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4612)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4616) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4616) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4570) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4616)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4624 : FcLB (evalCNF [[4, 13], [6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4623

theorem s_K5_p_4625 : FcLB (evalCNF [[4, 13], [9, 10], [7, 10, 12], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_977

theorem s_K5_p_4626 : FcLB (evalCNF [[4, 13], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4625

theorem s_K5_p_4627 : FcLB (evalCNF [[4, 13], [9, 10], [0, 6, 7], [7, 10, 12], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4623

theorem s_K5_p_4628 : FcLB (evalCNF [[4, 13], [6, 7], [7, 10, 12], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_958

theorem s_K5_p_4629 : FcLB (evalCNF [[4, 13], [0, 6, 7], [7, 10, 12], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4628

theorem s_K5_p_4630 : FcLB (evalCNF [[6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4565

theorem s_K5_p_4631 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4630

theorem s_K5_p_4632 : FcLB (evalCNF [[4, 13], [6, 7], [7, 10], [1, 9, 10], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4616

theorem s_K5_p_4633 : FcLB (evalCNF [[4, 13], [7, 10], [0, 6, 7], [1, 9, 10], [6, 9, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4632

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4634 : FcLB (evalCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]]) 12 :=
  have hn : isNormCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 0 false = [[4, 13], [6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 0 true = [[4, 13], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[4, 13], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 1 false = [[4, 13], [9, 10], [0, 6, 7], [7, 10, 12], [6, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[4, 13], [9, 10], [0, 6, 7], [7, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 1 true = [[4, 13], [0, 6, 7], [7, 10, 12], [6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[4, 13], [0, 6, 7], [7, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 4 false = [[13], [0, 6, 7], [1, 9, 10], [7, 10, 12]] := rfl
  have hn0_4 : isNormCNF [[13], [0, 6, 7], [1, 9, 10], [7, 10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 4 true = [[0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 6 false = [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 6 true = [[4, 13], [1, 9, 10], [7, 10, 12]] := rfl
  have hn1_6 : isNormCNF [[4, 13], [1, 9, 10], [7, 10, 12]] = true := rfl
  have hr0_7 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 7 false = [[0, 6], [4, 13], [10, 12], [1, 9, 10], [6, 9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [4, 13], [10, 12], [1, 9, 10], [6, 9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 7 true = [[4, 13], [1, 9, 10], [6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[4, 13], [1, 9, 10], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 9 false = [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 9 true = [[4, 13], [0, 6, 7], [7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[4, 13], [0, 6, 7], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 10 false = [[1, 9], [4, 13], [7, 12], [0, 6, 7], [6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [4, 13], [7, 12], [0, 6, 7], [6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 10 true = [[4, 13], [0, 6, 7], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[4, 13], [0, 6, 7], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 12 false = [[4, 13], [7, 10], [0, 6, 7], [1, 9, 10], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[4, 13], [7, 10], [0, 6, 7], [1, 9, 10], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 12 true = [[4, 13], [0, 6, 7], [1, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[4, 13], [0, 6, 7], [1, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 13 false = [[4], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[4], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] 13 true = [[0, 6, 7], [1, 9, 10], [7, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 7], [1, 9, 10], [7, 10, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 9, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4626) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4626) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4626) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4626) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4626) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4626) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4626) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4624) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4626) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4626)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4629) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4629) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4629) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4629) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4629) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4461)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4629) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4627) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4629) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4629)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km3 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km3 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km3 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4633) (fg_km3 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km4 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4631) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_4631)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4633) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2100)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4633) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3290)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4633) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4297)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4633) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4461)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4461)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4633) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4633) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4600) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4600)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4635 : FcLB (evalCNF [[6, 7], [9, 10], [4, 13, 14], [6, 9, 13], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_177

theorem s_K5_p_4636 : FcLB (evalCNF [[6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 13], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4635

theorem s_K5_p_4637 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 13], [7, 10, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4636

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4638 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 14 :=
  have hn : isNormCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 0 false = [[6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 0 true = [[1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 1 false = [[9, 10], [0, 6, 7], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 10], [0, 6, 7], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 1 true = [[0, 6, 7], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 4 false = [[13, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[13, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 4 true = [[0, 6, 7], [1, 9, 10], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 7], [1, 9, 10], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 6 false = [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 6 true = [[1, 9, 10], [4, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 10], [4, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 7 false = [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 7 true = [[1, 9, 10], [4, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 10], [4, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 9 false = [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 9 true = [[0, 6, 7], [4, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 7], [4, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 10 false = [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 10 true = [[0, 6, 7], [4, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 7], [4, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 12 false = [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 13], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 13], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 12 true = [[0, 6, 7], [1, 9, 10], [4, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 13 false = [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[4, 14], [0, 6, 7], [1, 9, 10], [6, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 13 true = [[0, 6, 7], [1, 9, 10], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 7], [1, 9, 10], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 14 false = [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[4, 13], [0, 6, 7], [1, 9, 10], [7, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 14 true = [[0, 6, 7], [1, 9, 10], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 7], [1, 9, 10], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4546) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4546) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4546) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4546) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4546) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4546) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4546) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4546) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4544) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4546) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4546)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4548) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4548) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4548) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4548) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4548) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4548) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4548) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4547) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4548) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4548)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4568) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4568) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4568) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4568) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4568) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4568) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4551) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4568) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4634)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4298) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4462) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4637) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4601) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2101) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4634) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2101)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4298) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4462) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4637) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4601) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3291) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4634) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3291)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4298) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4298) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4462) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4298) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4298) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4637) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4298) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4298) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4601) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4298) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4298) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4634) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4298)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4462) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4462) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4637) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4462) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4462) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4601) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4462) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4462) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4634) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4462)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4637) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4637) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4601) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4637) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4637) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4634) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4634)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4601) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4601) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4634) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4601)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4639 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 12, 13], [3, 7, 10, 12, 14]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4638

theorem s_K5_p_4640 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 12, 13], [3, 7, 10, 12, 14]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4639

theorem s_K5_p_4641 : FcLB (evalCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_180

theorem s_K5_p_4642 : FcLB (evalCNF [[6, 7], [6, 9, 13], [9, 10, 11], [3, 7, 10, 14], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4641

theorem s_K5_p_4643 : FcLB (evalCNF [[6, 7], [9, 10, 11], [2, 6, 9, 13], [3, 7, 10, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4642

theorem s_K5_p_4644 : FcLB (evalCNF [[6, 7], [1, 9, 10, 11], [2, 6, 9, 13], [3, 7, 10, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4643

theorem s_K5_p_4645 : FcLB (evalCNF [[2, 9, 13], [1, 9, 10, 11], [3, 7, 10, 14], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2744

theorem s_K5_p_4646 : FcLB (evalCNF [[1, 9, 10, 11], [2, 6, 9, 13], [3, 7, 10, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4645

theorem s_K5_p_4647 : FcLB (evalCNF [[0, 6, 7], [9, 10, 11], [2, 6, 9, 13], [3, 7, 10, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4643

theorem s_K5_p_4648 : FcLB (evalCNF [[6, 7], [6, 9, 13], [1, 9, 10, 11], [3, 7, 10, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4642

theorem s_K5_p_4649 : FcLB (evalCNF [[0, 6, 7], [6, 9, 13], [1, 9, 10, 11], [3, 7, 10, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4648

theorem s_K5_p_4650 : FcLB (evalCNF [[6, 7], [7, 10, 14], [9, 10, 11], [2, 6, 9, 13], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4641

theorem s_K5_p_4651 : FcLB (evalCNF [[6, 7], [7, 10, 14], [1, 9, 10, 11], [2, 6, 9, 13], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4650

theorem s_K5_p_4652 : FcLB (evalCNF [[0, 6, 7], [7, 10, 14], [1, 9, 10, 11], [2, 6, 9, 13], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4651

theorem s_K5_p_4653 : FcLB (evalCNF [[6, 7], [6, 9, 13], [9, 10, 11], [11, 13, 14], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_180

theorem s_K5_p_4654 : FcLB (evalCNF [[6, 7], [9, 10, 11], [11, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4653

theorem s_K5_p_4655 : FcLB (evalCNF [[6, 7], [11, 13, 14], [1, 9, 10, 11], [2, 6, 9, 13], [3, 7, 10, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4654

theorem s_K5_p_4656 : FcLB (evalCNF [[0, 6, 7], [11, 13, 14], [1, 9, 10, 11], [2, 6, 9, 13], [3, 7, 10, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4655

theorem s_K5_p_4657 : FcLB (evalCNF [[6, 7], [9, 10], [4, 13, 14], [6, 9, 13], [3, 7, 10, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4635

theorem s_K5_p_4658 : FcLB (evalCNF [[6, 7], [9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4657

theorem s_K5_p_4659 : FcLB (evalCNF [[6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4658

theorem s_K5_p_4660 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14], [4, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4661 : FcLB (evalCNF [[9, 10], [9, 13], [4, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2095

theorem s_K5_p_4662 : FcLB (evalCNF [[9, 10], [9, 13], [3, 10, 14], [4, 13, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4660 s_K5_p_4661

theorem s_K5_p_4663 : FcLB (evalCNF [[9, 10], [2, 9, 13], [3, 10, 14], [4, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4662

theorem s_K5_p_4664 : FcLB (evalCNF [[1, 9, 10], [2, 9, 13], [3, 10, 14], [4, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4663

theorem s_K5_p_4665 : FcLB (evalCNF [[1, 9, 10], [2, 9, 13], [4, 13, 14], [3, 7, 10, 14]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4664

theorem s_K5_p_4666 : FcLB (evalCNF [[1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4665

theorem s_K5_p_4667 : FcLB (evalCNF [[0, 7], [9, 10], [2, 9, 13], [4, 13, 14], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2124

theorem s_K5_p_4668 : FcLB (evalCNF [[0, 7], [1, 9, 10], [2, 9, 13], [4, 13, 14], [3, 7, 10, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4667

theorem s_K5_p_4669 : FcLB (evalCNF [[0, 6], [9, 10], [3, 10, 14], [4, 13, 14], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3314

theorem s_K5_p_4670 : FcLB (evalCNF [[0, 6], [1, 9, 10], [3, 10, 14], [4, 13, 14], [2, 6, 9, 13]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4669

theorem s_K5_p_4671 : FcLB (evalCNF [[9, 10], [0, 6, 7], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4658

theorem s_K5_p_4672 : FcLB (evalCNF [[6, 7], [6, 13], [7, 14], [4, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4673 : FcLB (evalCNF [[6, 7], [6, 13], [4, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4292

theorem s_K5_p_4674 : FcLB (evalCNF [[6, 7], [6, 13], [3, 7, 14], [4, 13, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4672 s_K5_p_4673

theorem s_K5_p_4675 : FcLB (evalCNF [[6, 7], [2, 6, 13], [3, 7, 14], [4, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4674

theorem s_K5_p_4676 : FcLB (evalCNF [[0, 6, 7], [2, 6, 13], [3, 7, 14], [4, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4675

theorem s_K5_p_4677 : FcLB (evalCNF [[0, 6, 7], [2, 6, 13], [4, 13, 14], [3, 7, 10, 14]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4676

theorem s_K5_p_4678 : FcLB (evalCNF [[0, 6, 7], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4677

theorem s_K5_p_4679 : FcLB (evalCNF [[1, 10], [6, 7], [2, 6, 13], [4, 13, 14], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4323

theorem s_K5_p_4680 : FcLB (evalCNF [[1, 10], [6, 7], [2, 6, 13], [4, 13, 14], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4679

theorem s_K5_p_4681 : FcLB (evalCNF [[1, 10], [0, 6, 7], [2, 6, 13], [4, 13, 14], [3, 7, 10, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4680

theorem s_K5_p_4682 : FcLB (evalCNF [[1, 9], [6, 7], [3, 7, 14], [4, 13, 14], [6, 9, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4486

theorem s_K5_p_4683 : FcLB (evalCNF [[1, 9], [6, 7], [3, 7, 14], [4, 13, 14], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4682

theorem s_K5_p_4684 : FcLB (evalCNF [[1, 9], [0, 6, 7], [3, 7, 14], [4, 13, 14], [2, 6, 9, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4683

theorem s_K5_p_4685 : FcLB (evalCNF [[6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 13], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4657

theorem s_K5_p_4686 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 13], [3, 7, 10, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4685

theorem s_K5_p_4687 : FcLB (evalCNF [[7], [1, 10], [4, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4270

theorem s_K5_p_4688 : FcLB (evalCNF [[10], [0, 7], [4, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2064

theorem s_K5_p_4689 : FcLB (evalCNF [[10], [4, 14]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1984

theorem s_K5_p_4690 : FcLB (evalCNF [[7], [10], [4, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4689

theorem s_K5_p_4691 : FcLB (evalCNF [[0, 7], [1, 10], [4, 14], [7, 10, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_4261 s_K5_p_2057 s_K5_p_4687 s_K5_p_4688 s_K5_p_4690

theorem s_K5_p_4692 : FcLB (evalCNF [[0, 7], [1, 10], [4, 14], [3, 7, 10, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4691

theorem s_K5_p_4693 : FcLB (evalCNF [[0, 7], [1, 10], [4, 13, 14], [3, 7, 10, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4692

theorem s_K5_p_4694 : FcLB (evalCNF [[0, 7], [1, 9, 10], [4, 13, 14], [3, 7, 10, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4693

theorem s_K5_p_4695 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4694

theorem s_K5_p_4696 : FcLB (evalCNF [[6], [9, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_46

theorem s_K5_p_4697 : FcLB (evalCNF [[6, 7], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4696

theorem s_K5_p_4698 : FcLB (evalCNF [[14], [6, 7], [9, 10]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4697

theorem s_K5_p_4699 : FcLB (evalCNF [[4, 14], [6, 7], [9, 10], [7, 10, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_176 s_K5_p_2142 s_K5_p_4698 s_K5_p_2145 s_K5_p_2149

theorem s_K5_p_4700 : FcLB (evalCNF [[4, 14], [6, 7], [9, 10], [2, 6, 9], [7, 10, 14]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4582 s_K5_p_4699

theorem s_K5_p_4701 : FcLB (evalCNF [[4, 14], [6, 7], [9, 10], [2, 6, 9], [3, 7, 10, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4700

theorem s_K5_p_4702 : FcLB (evalCNF [[4, 14], [6, 7], [1, 9, 10], [2, 6, 9], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4701

theorem s_K5_p_4703 : FcLB (evalCNF [[4, 14], [0, 6, 7], [1, 9, 10], [2, 6, 9], [3, 7, 10, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4702

theorem s_K5_p_4704 : FcLB (evalCNF [[6, 7], [9, 10], [4, 13, 14], [7, 10, 14], [2, 6, 9, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4635

theorem s_K5_p_4705 : FcLB (evalCNF [[6, 7], [1, 9, 10], [4, 13, 14], [7, 10, 14], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4704

theorem s_K5_p_4706 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [7, 10, 14], [2, 6, 9, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4705

theorem s_K5_p_4707 : FcLB (evalCNF [[6], [1, 9], [4, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4457

theorem s_K5_p_4708 : FcLB (evalCNF [[9], [0, 6], [4, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3286

theorem s_K5_p_4709 : FcLB (evalCNF [[6], [9], [4, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3340

theorem s_K5_p_4710 : FcLB (evalCNF [[0, 6], [1, 9], [4, 13], [6, 9, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_4449 s_K5_p_3278 s_K5_p_4707 s_K5_p_4708 s_K5_p_4709

theorem s_K5_p_4711 : FcLB (evalCNF [[0, 6], [1, 9], [4, 13], [2, 6, 9, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4710

theorem s_K5_p_4712 : FcLB (evalCNF [[0, 6], [1, 9], [4, 13, 14], [2, 6, 9, 13]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4711

theorem s_K5_p_4713 : FcLB (evalCNF [[0, 6], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4712

theorem s_K5_p_4714 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4713

theorem s_K5_p_4715 : FcLB (evalCNF [[6, 7], [9, 10], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4716 : FcLB (evalCNF [[13], [6, 7], [9, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4697

theorem s_K5_p_4717 : FcLB (evalCNF [[4, 13], [6, 7], [9, 10], [6, 9, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_4715 s_K5_p_3338 s_K5_p_4716 s_K5_p_3342 s_K5_p_3345

theorem s_K5_p_4718 : FcLB (evalCNF [[4, 13], [6, 7], [9, 10], [3, 7, 10], [6, 9, 13]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4616 s_K5_p_4717

theorem s_K5_p_4719 : FcLB (evalCNF [[4, 13], [6, 7], [9, 10], [3, 7, 10], [2, 6, 9, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4718

theorem s_K5_p_4720 : FcLB (evalCNF [[4, 13], [6, 7], [1, 9, 10], [3, 7, 10], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4719

theorem s_K5_p_4721 : FcLB (evalCNF [[4, 13], [0, 6, 7], [1, 9, 10], [3, 7, 10], [2, 6, 9, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4720

theorem s_K5_p_4722 : FcLB (evalCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [3, 7, 10, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_177

theorem s_K5_p_4723 : FcLB (evalCNF [[6, 7], [9, 10], [13, 14], [2, 6, 9, 13], [3, 7, 10, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4722

theorem s_K5_p_4724 : FcLB (evalCNF [[6, 7], [13, 14], [1, 9, 10], [2, 6, 9, 13], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4723

theorem s_K5_p_4725 : FcLB (evalCNF [[13, 14], [0, 6, 7], [1, 9, 10], [2, 6, 9, 13], [3, 7, 10, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4724

theorem s_K5_p_4726 : FcLB (evalCNF [[6, 7], [6, 9], [9, 10], [3, 7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4727 : FcLB (evalCNF [[6, 7], [9, 10], [3, 7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4728 : FcLB (evalCNF [[6, 7], [9, 10], [2, 6, 9], [3, 7, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4726 s_K5_p_4727

theorem s_K5_p_4729 : FcLB (evalCNF [[6, 7], [1, 9, 10], [2, 6, 9], [3, 7, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4728

theorem s_K5_p_4730 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [2, 6, 9], [3, 7, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4729

theorem s_K5_p_4731 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [2, 6, 9], [3, 7, 10, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4730

theorem s_K5_p_4732 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [2, 6, 9, 13], [3, 7, 10, 14]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4731

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4733 : FcLB (evalCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]]) 14 :=
  have hn : isNormCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 0 false = [[6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 0 true = [[1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 1 false = [[9, 10], [0, 6, 7], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 10], [0, 6, 7], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 1 true = [[0, 6, 7], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 2 false = [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 13], [3, 7, 10, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [6, 9, 13], [3, 7, 10, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 2 true = [[0, 6, 7], [1, 9, 10], [4, 13, 14], [3, 7, 10, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [3, 7, 10, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 3 false = [[0, 6, 7], [1, 9, 10], [4, 13, 14], [7, 10, 14], [2, 6, 9, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [7, 10, 14], [2, 6, 9, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 3 true = [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 4 false = [[13, 14], [0, 6, 7], [1, 9, 10], [2, 6, 9, 13], [3, 7, 10, 14]] := rfl
  have hn0_4 : isNormCNF [[13, 14], [0, 6, 7], [1, 9, 10], [2, 6, 9, 13], [3, 7, 10, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 4 true = [[0, 6, 7], [1, 9, 10], [2, 6, 9, 13], [3, 7, 10, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 7], [1, 9, 10], [2, 6, 9, 13], [3, 7, 10, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 6 false = [[0, 7], [1, 9, 10], [2, 9, 13], [4, 13, 14], [3, 7, 10, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 9, 10], [2, 9, 13], [4, 13, 14], [3, 7, 10, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 6 true = [[1, 9, 10], [4, 13, 14], [3, 7, 10, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 10], [4, 13, 14], [3, 7, 10, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 7 false = [[0, 6], [1, 9, 10], [3, 10, 14], [4, 13, 14], [2, 6, 9, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 9, 10], [3, 10, 14], [4, 13, 14], [2, 6, 9, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 7 true = [[1, 9, 10], [4, 13, 14], [2, 6, 9, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 10], [4, 13, 14], [2, 6, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 9 false = [[1, 10], [0, 6, 7], [2, 6, 13], [4, 13, 14], [3, 7, 10, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [0, 6, 7], [2, 6, 13], [4, 13, 14], [3, 7, 10, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 9 true = [[0, 6, 7], [4, 13, 14], [3, 7, 10, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 7], [4, 13, 14], [3, 7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 10 false = [[1, 9], [0, 6, 7], [3, 7, 14], [4, 13, 14], [2, 6, 9, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [0, 6, 7], [3, 7, 14], [4, 13, 14], [2, 6, 9, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 10 true = [[0, 6, 7], [4, 13, 14], [2, 6, 9, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 7], [4, 13, 14], [2, 6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 13 false = [[4, 14], [0, 6, 7], [1, 9, 10], [2, 6, 9], [3, 7, 10, 14]] := rfl
  have hn0_13 : isNormCNF [[4, 14], [0, 6, 7], [1, 9, 10], [2, 6, 9], [3, 7, 10, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 13 true = [[0, 6, 7], [1, 9, 10], [3, 7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 7], [1, 9, 10], [3, 7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 14 false = [[4, 13], [0, 6, 7], [1, 9, 10], [3, 7, 10], [2, 6, 9, 13]] := rfl
  have hn0_14 : isNormCNF [[4, 13], [0, 6, 7], [1, 9, 10], [3, 7, 10], [2, 6, 9, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 7], [1, 9, 10], [4, 13, 14], [2, 6, 9, 13], [3, 7, 10, 14]] 14 true = [[0, 6, 7], [1, 9, 10], [2, 6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 7], [1, 9, 10], [2, 6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 7, 9, 10, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4666) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4666) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4666) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4666) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4666) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4666) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4666) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4666) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4666) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4659) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4666) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4666)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4678) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4678) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4678) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4678) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4678) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4678) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4678) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4678) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4671) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4678) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4678)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4695) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4695) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4695) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4695) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4695) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4695) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4695) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4703)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4686) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4695) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4695)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4714) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4714) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4714) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4714) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4714) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4714) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4706) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4714) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4721)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4732) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4732) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4732) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4732) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4732) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4703)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4725) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4732) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4721)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4668) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4668) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4670) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4668) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4668) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4681) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4668) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4668) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4684) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4668) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4668) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4703) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4668) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4668) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4721) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4668)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4670) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4670) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4681) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4670) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4670) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4684) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4670) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4670) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4703) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4670) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4670) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4721) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4670)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4681) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4681) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4684) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4681) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4681) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4703) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4681) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4681) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4721) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4681)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4684) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4684) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4703) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4684) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4684) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4721) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4684)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4703) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4703) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4721) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4703)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4734 : FcLB (evalCNF [[6, 7], [6, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_178

theorem s_K5_p_4735 : FcLB (evalCNF [[6, 7], [2, 6, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4734

theorem s_K5_p_4736 : FcLB (evalCNF [[2, 6, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2130

theorem s_K5_p_4737 : FcLB (evalCNF [[0, 6], [10, 14], [2, 6, 9], [4, 11, 14], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3319

theorem s_K5_p_4738 : FcLB (evalCNF [[6, 9], [0, 6, 7], [4, 11, 14], [7, 10, 14], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4734

theorem s_K5_p_4739 : FcLB (evalCNF [[0, 6, 7], [4, 11, 14], [7, 10, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2136

theorem s_K5_p_4740 : FcLB (evalCNF [[2, 6], [6, 7], [10, 11], [4, 11, 14], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4329

theorem s_K5_p_4741 : FcLB (evalCNF [[2, 6], [10, 11], [0, 6, 7], [4, 11, 14], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4740

theorem s_K5_p_4742 : FcLB (evalCNF [[6, 7], [11, 14], [2, 6, 9], [7, 10, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_178

theorem s_K5_p_4743 : FcLB (evalCNF [[11, 14], [0, 6, 7], [2, 6, 9], [7, 10, 14], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4742

theorem s_K5_p_4744 : FcLB (evalCNF [[6, 7], [6, 9], [7, 10, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_220

theorem s_K5_p_4745 : FcLB (evalCNF [[6, 7], [6, 9], [7, 10, 14], [9, 10, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4581 s_K5_p_4744

theorem s_K5_p_4746 : FcLB (evalCNF [[6, 7], [2, 6, 9], [7, 10, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4745

theorem s_K5_p_4747 : FcLB (evalCNF [[0, 6, 7], [2, 6, 9], [7, 10, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4746

theorem s_K5_p_4748 : FcLB (evalCNF [[4, 14], [9, 10], [0, 6, 7], [2, 6, 9], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4700

theorem s_K5_p_4749 : FcLB (evalCNF [[6, 7], [6, 9], [7, 10], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
