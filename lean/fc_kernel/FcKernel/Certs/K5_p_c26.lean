import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c5
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c8
import FcKernel.Certs.K5_p_c13
import FcKernel.Certs.K5_p_c16
import FcKernel.Certs.K5_p_c23
import FcKernel.Certs.K5_p_c24
import FcKernel.Certs.K5_p_c25

namespace FcKernel.Certs

theorem s_K5_p_6500 : FcLB (evalCNF [[0, 5], [2, 9], [10, 14], [5, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6497 s_K5_p_6479 s_K5_p_6499 s_K5_p_6482 s_K5_p_6483

theorem s_K5_p_6501 : FcLB (evalCNF [[0, 5], [2, 9], [4, 14], [10, 14], [5, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6500

theorem s_K5_p_6502 : FcLB (evalCNF [[0, 5], [2, 9], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6503 : FcLB (evalCNF [[0, 5], [2, 9, 12], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6502

theorem s_K5_p_6504 : FcLB (evalCNF [[14], [0, 5], [2, 9, 12], [5, 9, 10]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6503

theorem s_K5_p_6505 : FcLB (evalCNF [[2, 9, 12], [5, 9, 10], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6490

theorem s_K5_p_6506 : FcLB (evalCNF [[0, 5], [2, 9, 12], [5, 9, 10], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6505

theorem s_K5_p_6507 : FcLB (evalCNF [[10, 12], [2, 9, 12], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6132

theorem s_K5_p_6508 : FcLB (evalCNF [[0, 5], [10, 12], [2, 9, 12], [5, 9, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6507

theorem s_K5_p_6509 : FcLB (evalCNF [[4], [0, 5], [10, 12], [2, 9, 12], [5, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6508

theorem s_K5_p_6510 : FcLB (evalCNF [[4, 14], [9, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6511 : FcLB (evalCNF [[5], [4, 14], [9, 12], [12, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6510

theorem s_K5_p_6512 : FcLB (evalCNF [[4, 14], [5, 9], [9, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6513 : FcLB (evalCNF [[0, 5], [4, 14], [5, 9], [9, 12], [12, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6511 s_K5_p_6512

theorem s_K5_p_6514 : FcLB (evalCNF [[0, 5], [4, 14], [5, 9], [12, 14], [2, 9, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6513

theorem s_K5_p_6515 : FcLB (evalCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]]) 10 :=
  have hn : isNormCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 0 false = [[5], [4, 14], [2, 9, 12], [10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [4, 14], [2, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 0 true = [[4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 2 false = [[0, 5], [4, 14], [9, 12], [5, 9, 10], [10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 5], [4, 14], [9, 12], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 2 true = [[0, 5], [4, 14], [5, 9, 10], [10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [4, 14], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 4 false = [[14], [0, 5], [2, 9, 12], [5, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[14], [0, 5], [2, 9, 12], [5, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 4 true = [[0, 5], [2, 9, 12], [5, 9, 10], [10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [2, 9, 12], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 5 false = [[0], [4, 14], [9, 10], [2, 9, 12], [10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0], [4, 14], [9, 10], [2, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 5 true = [[4, 14], [2, 9, 12], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[4, 14], [2, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 9 false = [[0, 5], [2, 12], [4, 14], [5, 10], [10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5], [2, 12], [4, 14], [5, 10], [10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 9 true = [[0, 5], [4, 14], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [4, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 10 false = [[0, 5], [4, 14], [5, 9], [12, 14], [2, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[0, 5], [4, 14], [5, 9], [12, 14], [2, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 10 true = [[0, 5], [4, 14], [2, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [4, 14], [2, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 12 false = [[0, 5], [2, 9], [4, 14], [10, 14], [5, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[0, 5], [2, 9], [4, 14], [10, 14], [5, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 12 true = [[0, 5], [4, 14], [5, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [4, 14], [5, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 14 false = [[4], [0, 5], [10, 12], [2, 9, 12], [5, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[4], [0, 5], [10, 12], [2, 9, 12], [5, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] 14 true = [[0, 5], [2, 9, 12], [5, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [2, 9, 12], [5, 9, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6492) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6492) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6494) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6492) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6492) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6492) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6492) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6489) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6492) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6492)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6496) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6496)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6496) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6496)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6496) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6496) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6496)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6496) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6495) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6496) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6496)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6504) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6504) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6506) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6504) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6504) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6506) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6504) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6504) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6506) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6504) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6504) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6506) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6504) (fg_km4 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6509) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6506) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_6506)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6494) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6494) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6494) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6494) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6514) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6494) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6494) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6501) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6494)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6494) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6494) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6509) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6494)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6514) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6501) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6509) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6312)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6514) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6514) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6501) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6514) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6514) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6509) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6514)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6501) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6501) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6509) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6501)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6516 : FcLB (evalCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6515

theorem s_K5_p_6517 : FcLB (evalCNF [[4, 13], [3, 10, 12], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6413

theorem s_K5_p_6518 : FcLB (evalCNF [[5], [4, 13], [3, 10, 12], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6517

theorem s_K5_p_6519 : FcLB (evalCNF [[4, 13], [10, 12], [5, 9, 10], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6129

theorem s_K5_p_6520 : FcLB (evalCNF [[4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6519

theorem s_K5_p_6521 : FcLB (evalCNF [[4, 13], [9, 10], [3, 10, 12], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2075

theorem s_K5_p_6522 : FcLB (evalCNF [[0], [4, 13], [9, 10], [3, 10, 12], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6521

theorem s_K5_p_6523 : FcLB (evalCNF [[0, 5], [4, 13], [10, 12], [5, 9, 10], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6519

theorem s_K5_p_6524 : FcLB (evalCNF [[0, 5], [4, 13], [5, 9, 10], [9, 12, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6525 : FcLB (evalCNF [[3, 10], [9, 13], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6526 : FcLB (evalCNF [[0, 5], [9, 13], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6527 : FcLB (evalCNF [[3], [9, 13]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7

theorem s_K5_p_6528 : FcLB (evalCNF [[3, 10], [9, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6527

theorem s_K5_p_6529 : FcLB (evalCNF [[5], [3, 10], [9, 13]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6528

theorem s_K5_p_6530 : FcLB (evalCNF [[0, 5], [9, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1506

theorem s_K5_p_6531 : FcLB (evalCNF [[10], [0, 5], [9, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6530

theorem s_K5_p_6532 : FcLB (evalCNF [[5], [10], [9, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_38

theorem s_K5_p_6533 : FcLB (evalCNF [[0, 5], [3, 10], [9, 13], [5, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6525 s_K5_p_6526 s_K5_p_6529 s_K5_p_6531 s_K5_p_6532

theorem s_K5_p_6534 : FcLB (evalCNF [[0, 5], [3, 10], [4, 13], [9, 13], [5, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6533

theorem s_K5_p_6535 : FcLB (evalCNF [[0, 5], [3, 10], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6536 : FcLB (evalCNF [[0, 5], [3, 10, 12], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6535

theorem s_K5_p_6537 : FcLB (evalCNF [[13], [0, 5], [3, 10, 12], [5, 9, 10]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6536

theorem s_K5_p_6538 : FcLB (evalCNF [[3, 10, 12], [5, 9, 10], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6129

theorem s_K5_p_6539 : FcLB (evalCNF [[0, 5], [3, 10, 12], [5, 9, 10], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6538

theorem s_K5_p_6540 : FcLB (evalCNF [[0, 5], [9, 12], [3, 10, 12], [5, 9, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6472

theorem s_K5_p_6541 : FcLB (evalCNF [[4], [0, 5], [9, 12], [3, 10, 12], [5, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6540

theorem s_K5_p_6542 : FcLB (evalCNF [[4, 13], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6543 : FcLB (evalCNF [[5], [4, 13], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6542

theorem s_K5_p_6544 : FcLB (evalCNF [[4, 13], [5, 10], [10, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6545 : FcLB (evalCNF [[0, 5], [4, 13], [5, 10], [10, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6543 s_K5_p_6544

theorem s_K5_p_6546 : FcLB (evalCNF [[0, 5], [4, 13], [5, 10], [12, 13], [3, 10, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6545

theorem s_K5_p_6547 : FcLB (evalCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]]) 10 :=
  have hn : isNormCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 0 false = [[5], [4, 13], [3, 10, 12], [9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[5], [4, 13], [3, 10, 12], [9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 0 true = [[4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] := rfl
  have hr0_3 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 3 false = [[0, 5], [4, 13], [10, 12], [5, 9, 10], [9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 5], [4, 13], [10, 12], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 3 true = [[0, 5], [4, 13], [5, 9, 10], [9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [4, 13], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 4 false = [[13], [0, 5], [3, 10, 12], [5, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[13], [0, 5], [3, 10, 12], [5, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 4 true = [[0, 5], [3, 10, 12], [5, 9, 10], [9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [3, 10, 12], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 5 false = [[0], [4, 13], [9, 10], [3, 10, 12], [9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[0], [4, 13], [9, 10], [3, 10, 12], [9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 5 true = [[4, 13], [3, 10, 12], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[4, 13], [3, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 9 false = [[0, 5], [4, 13], [5, 10], [12, 13], [3, 10, 12]] := rfl
  have hn0_9 : isNormCNF [[0, 5], [4, 13], [5, 10], [12, 13], [3, 10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 9 true = [[0, 5], [4, 13], [3, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [4, 13], [3, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 10 false = [[0, 5], [3, 12], [4, 13], [5, 9], [9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 5], [3, 12], [4, 13], [5, 9], [9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 10 true = [[0, 5], [4, 13], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [4, 13], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 12 false = [[0, 5], [3, 10], [4, 13], [9, 13], [5, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[0, 5], [3, 10], [4, 13], [9, 13], [5, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 12 true = [[0, 5], [4, 13], [5, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [4, 13], [5, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 13 false = [[4], [0, 5], [9, 12], [3, 10, 12], [5, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[4], [0, 5], [9, 12], [3, 10, 12], [5, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] 13 true = [[0, 5], [3, 10, 12], [5, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [3, 10, 12], [5, 9, 10]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 9, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6520) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6520) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6522) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6520) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6520) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6520) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6520) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6518) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6520) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6520)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6524) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6524) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6524) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6524) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6524) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6534)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6523) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6524) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6524)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6537) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6537) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6539) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6537) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6537) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6539) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6537) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6537) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6539) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6537) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6537) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6539) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6537) (fg_km4 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6541) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6539) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_6539)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6522) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6522) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6546) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6522) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6522) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6522) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6522) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6534) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6522) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6522) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6541) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6522)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6546) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6546) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6546) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6546) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6534) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6546) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6546) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6541) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6546)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6534) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6541) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6442)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6534) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6534) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6541) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6534)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6548 : FcLB (evalCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6547

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6549 : FcLB (evalCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 13 :=
  have hn : isNormCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 0 false = [[5], [4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 0 true = [[4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 2 false = [[0, 5], [4, 13, 14], [5, 9, 10], [9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 5], [4, 13, 14], [5, 9, 10], [9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 2 true = [[0, 5], [4, 13, 14], [5, 9, 10], [3, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [4, 13, 14], [5, 9, 10], [3, 10, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 3 false = [[0, 5], [4, 13, 14], [5, 9, 10], [10, 12, 14], [2, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 5], [4, 13, 14], [5, 9, 10], [10, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 3 true = [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 4 false = [[0, 5], [13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 5], [13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 4 true = [[0, 5], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 5 false = [[0], [9, 10], [4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0], [9, 10], [4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 5 true = [[4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 9 false = [[0, 5], [5, 10], [2, 12, 13], [4, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5], [5, 10], [2, 12, 13], [4, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 9 true = [[0, 5], [4, 13, 14], [3, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [4, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 10 false = [[0, 5], [5, 9], [3, 12, 14], [4, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 5], [5, 9], [3, 12, 14], [4, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 10 true = [[0, 5], [4, 13, 14], [2, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [4, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 12 false = [[0, 5], [2, 9, 13], [3, 10, 14], [4, 13, 14], [5, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[0, 5], [2, 9, 13], [3, 10, 14], [4, 13, 14], [5, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 12 true = [[0, 5], [4, 13, 14], [5, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [4, 13, 14], [5, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 13 false = [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 13 true = [[0, 5], [5, 9, 10], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [5, 9, 10], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 14 false = [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] 14 true = [[0, 5], [5, 9, 10], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [5, 9, 10], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6465) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6465) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6465) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6465) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6465) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6465) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6465) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6465) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6463) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6465) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6465)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6467) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6467) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6487) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6487)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6467) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6516) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6467) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6548) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6467)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6487) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6487)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6516) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6469) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6469) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6548) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6548)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6476) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6476) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6476) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6476) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6476) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6471) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6476) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6548)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6487) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6516) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6466) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6548) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6466)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6487) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6516) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6548) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6343)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6487) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6516) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6548) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6372)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6487) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6487) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6516) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6487)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6487) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6487) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6548) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6487)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6516) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6516) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6548) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6516)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6550 : FcLB (evalCNF [[0, 5], [9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6212

theorem s_K5_p_6551 : FcLB (evalCNF [[3, 10, 14], [11, 13, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6244

theorem s_K5_p_6552 : FcLB (evalCNF [[0, 5], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6551

theorem s_K5_p_6553 : FcLB (evalCNF [[2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6212

theorem s_K5_p_6554 : FcLB (evalCNF [[10, 14], [2, 9, 13], [11, 13, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1302

theorem s_K5_p_6555 : FcLB (evalCNF [[0, 5], [10, 14], [2, 9, 13], [11, 13, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6554

theorem s_K5_p_6556 : FcLB (evalCNF [[2, 9, 13], [11, 13, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6394

theorem s_K5_p_6557 : FcLB (evalCNF [[0, 5], [2, 9, 13], [11, 13, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6556

theorem s_K5_p_6558 : FcLB (evalCNF [[9, 13], [13, 14], [5, 9, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_355

theorem s_K5_p_6559 : FcLB (evalCNF [[9, 13], [13, 14], [3, 10, 14], [5, 9, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6477 s_K5_p_6558

theorem s_K5_p_6560 : FcLB (evalCNF [[13, 14], [2, 9, 13], [3, 10, 14], [5, 9, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6559

theorem s_K5_p_6561 : FcLB (evalCNF [[0, 5], [13, 14], [2, 9, 13], [3, 10, 14], [5, 9, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6560

theorem s_K5_p_6562 : FcLB (evalCNF [[10, 14], [11, 14], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6234

theorem s_K5_p_6563 : FcLB (evalCNF [[2, 9], [10, 14], [11, 14], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6562

theorem s_K5_p_6564 : FcLB (evalCNF [[0, 5], [10, 14], [11, 14], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6562

theorem s_K5_p_6565 : FcLB (evalCNF [[2, 9], [10, 14], [11, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_78

theorem s_K5_p_6566 : FcLB (evalCNF [[0], [2, 9], [10, 14], [11, 14], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6565

theorem s_K5_p_6567 : FcLB (evalCNF [[0, 5], [10, 14], [11, 14], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6234

theorem s_K5_p_6568 : FcLB (evalCNF [[2], [0, 5], [10, 14], [11, 14], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6567

theorem s_K5_p_6569 : FcLB (evalCNF [[14], [0, 5], [2, 9], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6391

theorem s_K5_p_6570 : FcLB (evalCNF [[14], [0, 5], [2, 9], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6502

theorem s_K5_p_6571 : FcLB (evalCNF [[0, 5], [2, 9], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6502

theorem s_K5_p_6572 : FcLB (evalCNF [[0], [2, 9], [11, 14]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6384

theorem s_K5_p_6573 : FcLB (evalCNF [[0, 5], [2, 9], [11, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6572

theorem s_K5_p_6574 : FcLB (evalCNF [[0], [2, 9], [10, 14]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6498

theorem s_K5_p_6575 : FcLB (evalCNF [[0, 5], [2, 9], [10, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6574

theorem s_K5_p_6576 : FcLB (evalCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]]) 9 :=
  have hn : isNormCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 0 false = [[5], [2, 9], [10, 14], [11, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [2, 9], [10, 14], [11, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 0 true = [[2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 2 false = [[9], [0, 5], [10, 14], [11, 14]] := rfl
  have hn0_2 : isNormCNF [[9], [0, 5], [10, 14], [11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 2 true = [[0, 5], [10, 14], [11, 14], [5, 9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [10, 14], [11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 5 false = [[0], [2, 9], [10, 14], [11, 14], [9, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[0], [2, 9], [10, 14], [11, 14], [9, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 5 true = [[2, 9], [10, 14], [11, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9], [10, 14], [11, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 9 false = [[2], [0, 5], [10, 14], [11, 14], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[2], [0, 5], [10, 14], [11, 14], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 9 true = [[0, 5], [10, 14], [11, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [10, 14], [11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 10 false = [[14], [0, 5], [2, 9], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[14], [0, 5], [2, 9], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 10 true = [[0, 5], [2, 9], [11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [2, 9], [11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 11 false = [[14], [0, 5], [2, 9], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[14], [0, 5], [2, 9], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 11 true = [[0, 5], [2, 9], [10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [2, 9], [10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 14 false = [[10], [11], [0, 5], [2, 9]] := rfl
  have hn0_14 : isNormCNF [[10], [11], [0, 5], [2, 9]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [2, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 14 true = [[0, 5], [2, 9], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [2, 9], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 5, 9, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6564) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6563)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6563)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6563)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6569) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6563)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6570) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6563)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km2_d2 hn hn0_0 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6571) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6563) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6563)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km3 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6564) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6564) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6564) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_6564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6569) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6564) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6564) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6570) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6564) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6564) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6564)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6564) (fg_km2_d2 hn hn0_2 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6571) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6564) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6564)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6569) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6570) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km3 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6566) (fg_km2_d2 hn hn1_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6571)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6569) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6570) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6568) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6571)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6569) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6569) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6570) (fg_km5 hn hn1_11 hr1_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6573 rfl (le_of_ble rfl) s_K5_p_6569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6569) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6569) (fg_km5 hn hn0_14 hr1_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6573 rfl (le_of_ble rfl) s_K5_p_6569) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6571)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6570) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6570) (fg_km5 hn hn0_14 hr1_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6575 rfl (le_of_ble rfl) s_K5_p_6570) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6571)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6577 : FcLB (evalCNF [[0, 5], [2, 9], [11, 14], [3, 10, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6576

theorem s_K5_p_6578 : FcLB (evalCNF [[3, 10], [9, 13], [11, 13], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6150

theorem s_K5_p_6579 : FcLB (evalCNF [[0, 5], [9, 13], [11, 13], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6150

theorem s_K5_p_6580 : FcLB (evalCNF [[0], [3, 10], [9, 13], [11, 13], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1691

theorem s_K5_p_6581 : FcLB (evalCNF [[13], [0, 5], [3, 10], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6248

theorem s_K5_p_6582 : FcLB (evalCNF [[0, 5], [9, 13], [11, 13], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6149

theorem s_K5_p_6583 : FcLB (evalCNF [[3], [0, 5], [9, 13], [11, 13], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6582

theorem s_K5_p_6584 : FcLB (evalCNF [[13], [0, 5], [3, 10], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6535

theorem s_K5_p_6585 : FcLB (evalCNF [[0, 5], [3, 10], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6535

theorem s_K5_p_6586 : FcLB (evalCNF [[0], [3, 10], [11, 13]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6271

theorem s_K5_p_6587 : FcLB (evalCNF [[0, 5], [3, 10], [11, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6586

theorem s_K5_p_6588 : FcLB (evalCNF [[0], [3, 10], [9, 13]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6528

theorem s_K5_p_6589 : FcLB (evalCNF [[0, 5], [3, 10], [9, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6588

theorem s_K5_p_6590 : FcLB (evalCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]]) 9 :=
  have hn : isNormCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 0 false = [[5], [3, 10], [9, 13], [11, 13]] := rfl
  have hn0_0 : isNormCNF [[5], [3, 10], [9, 13], [11, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 0 true = [[3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] := rfl
  have hr0_3 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 3 false = [[10], [0, 5], [9, 13], [11, 13]] := rfl
  have hn0_3 : isNormCNF [[10], [0, 5], [9, 13], [11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 3 true = [[0, 5], [9, 13], [11, 13], [5, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [9, 13], [11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 5 false = [[0], [3, 10], [9, 13], [11, 13], [9, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[0], [3, 10], [9, 13], [11, 13], [9, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 5 true = [[3, 10], [9, 13], [11, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 10], [9, 13], [11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 9 false = [[13], [0, 5], [3, 10], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[13], [0, 5], [3, 10], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 9 true = [[0, 5], [3, 10], [11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [3, 10], [11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 10 false = [[3], [0, 5], [9, 13], [11, 13], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[3], [0, 5], [9, 13], [11, 13], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 10 true = [[0, 5], [9, 13], [11, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [9, 13], [11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 11 false = [[13], [0, 5], [3, 10], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[13], [0, 5], [3, 10], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 11 true = [[0, 5], [3, 10], [9, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [3, 10], [9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 13 false = [[9], [11], [0, 5], [3, 10]] := rfl
  have hn0_13 : isNormCNF [[9], [11], [0, 5], [3, 10]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [3, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 13 true = [[0, 5], [3, 10], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [3, 10], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 3, 5, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6579) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6578)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6578)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6581) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6578)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6583) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6578)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6584) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6578)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km2_d2 hn hn0_0 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6585) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6578) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6578)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km3 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6579) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6579) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6581) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6579) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6579) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6583) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6583) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6579) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_6579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6584) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6579) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6579) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6579)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6579) (fg_km2_d2 hn hn0_3 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6585) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6579) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6579)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6581) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6583) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6584) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km3 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6580) (fg_km2_d2 hn hn1_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6585)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6581) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6581) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6583) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6581) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6581) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6584) (fg_km5 hn hn1_11 hr1_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6587 rfl (le_of_ble rfl) s_K5_p_6581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6581) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6581) (fg_km5 hn hn0_13 hr1_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6587 rfl (le_of_ble rfl) s_K5_p_6581) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6585)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6583) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6583) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6584) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6583) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6583) (fg_km3 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6583) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6585)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6584) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6584) (fg_km5 hn hn0_13 hr1_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6589 rfl (le_of_ble rfl) s_K5_p_6584) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6585)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6591 : FcLB (evalCNF [[0, 5], [3, 10], [11, 13], [2, 9, 13], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6590

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6592 : FcLB (evalCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]]) 12 :=
  have hn : isNormCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 0 false = [[5], [2, 9, 13], [3, 10, 14], [11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [2, 9, 13], [3, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 0 true = [[2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 2 false = [[0, 5], [9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 5], [9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 2 true = [[0, 5], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 3 false = [[0, 5], [10, 14], [2, 9, 13], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 5], [10, 14], [2, 9, 13], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 3 true = [[0, 5], [2, 9, 13], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [2, 9, 13], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 5 false = [[0], [2, 9, 13], [3, 10, 14], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0], [2, 9, 13], [3, 10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 5 true = [[2, 9, 13], [3, 10, 14], [11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 13], [3, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 9 false = [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 9 true = [[0, 5], [3, 10, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [3, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 10 false = [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 10 true = [[0, 5], [2, 9, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [2, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 11 false = [[0, 5], [13, 14], [2, 9, 13], [3, 10, 14], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 5], [13, 14], [2, 9, 13], [3, 10, 14], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 11 true = [[0, 5], [2, 9, 13], [3, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [2, 9, 13], [3, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 13 false = [[0, 5], [2, 9], [11, 14], [3, 10, 14], [5, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 5], [2, 9], [11, 14], [3, 10, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 13 true = [[0, 5], [3, 10, 14], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [3, 10, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 14 false = [[0, 5], [3, 10], [11, 13], [2, 9, 13], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 5], [3, 10], [11, 13], [2, 9, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [2, 9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] 14 true = [[0, 5], [2, 9, 13], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [2, 9, 13], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6552) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6557) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6561) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6591) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6553) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6553)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6552) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6552) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6552) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6552) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6552) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6552) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6550) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6552) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6552)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6557) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6557) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6557) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6557) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6557) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6555) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6557) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6591)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6561) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6591) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1636)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6561) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6591) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6283)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6561) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6591) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6404)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6561) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6561) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6561) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6561) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6591) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6591)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6591) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6577)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6593 : FcLB (evalCNF [[0, 5], [2, 9, 13], [3, 10, 14], [4, 11, 13, 14], [5, 9, 10, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6592

theorem s_K5_p_6594 : FcLB (evalCNF [[0, 5], [9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6197

theorem s_K5_p_6595 : FcLB (evalCNF [[4, 11, 14], [10, 12, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6289

theorem s_K5_p_6596 : FcLB (evalCNF [[0, 5], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6595

theorem s_K5_p_6597 : FcLB (evalCNF [[2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6197

theorem s_K5_p_6598 : FcLB (evalCNF [[11, 14], [2, 9, 12], [10, 12, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1318

theorem s_K5_p_6599 : FcLB (evalCNF [[0, 5], [11, 14], [2, 9, 12], [10, 12, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6598

theorem s_K5_p_6600 : FcLB (evalCNF [[2, 9, 12], [10, 12, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6505

theorem s_K5_p_6601 : FcLB (evalCNF [[0, 5], [2, 9, 12], [10, 12, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6600

theorem s_K5_p_6602 : FcLB (evalCNF [[9, 12], [12, 14], [5, 9, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_310

theorem s_K5_p_6603 : FcLB (evalCNF [[9, 12], [12, 14], [4, 11, 14], [5, 9, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6406 s_K5_p_6602

theorem s_K5_p_6604 : FcLB (evalCNF [[12, 14], [2, 9, 12], [4, 11, 14], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6603

theorem s_K5_p_6605 : FcLB (evalCNF [[0, 5], [12, 14], [2, 9, 12], [4, 11, 14], [5, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6604

theorem s_K5_p_6606 : FcLB (evalCNF [[0, 5], [2, 9], [10, 14], [4, 11, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6576

theorem s_K5_p_6607 : FcLB (evalCNF [[4, 11], [9, 12], [10, 12], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6133

theorem s_K5_p_6608 : FcLB (evalCNF [[0, 5], [9, 12], [10, 12], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6133

theorem s_K5_p_6609 : FcLB (evalCNF [[0], [4, 11], [9, 12], [10, 12], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2199

theorem s_K5_p_6610 : FcLB (evalCNF [[12], [0, 5], [4, 11], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6293

theorem s_K5_p_6611 : FcLB (evalCNF [[12], [0, 5], [4, 11], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6420

theorem s_K5_p_6612 : FcLB (evalCNF [[0, 5], [9, 12], [10, 12], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6132

theorem s_K5_p_6613 : FcLB (evalCNF [[4], [0, 5], [9, 12], [10, 12], [5, 9, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6612

theorem s_K5_p_6614 : FcLB (evalCNF [[0, 5], [4, 11], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6420

theorem s_K5_p_6615 : FcLB (evalCNF [[0], [4, 11], [10, 12]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6316

theorem s_K5_p_6616 : FcLB (evalCNF [[0, 5], [4, 11], [10, 12]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6615

theorem s_K5_p_6617 : FcLB (evalCNF [[0], [4, 11], [9, 12]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6446

theorem s_K5_p_6618 : FcLB (evalCNF [[0, 5], [4, 11], [9, 12]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6617

theorem s_K5_p_6619 : FcLB (evalCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]]) 9 :=
  have hn : isNormCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 0 false = [[5], [4, 11], [9, 12], [10, 12]] := rfl
  have hn0_0 : isNormCNF [[5], [4, 11], [9, 12], [10, 12]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 0 true = [[4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] := rfl
  have hr0_4 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 4 false = [[11], [0, 5], [9, 12], [10, 12]] := rfl
  have hn0_4 : isNormCNF [[11], [0, 5], [9, 12], [10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 4 true = [[0, 5], [9, 12], [10, 12], [5, 9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [9, 12], [10, 12], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 5 false = [[0], [4, 11], [9, 12], [10, 12], [9, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[0], [4, 11], [9, 12], [10, 12], [9, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 5 true = [[4, 11], [9, 12], [10, 12]] := rfl
  have hn1_5 : isNormCNF [[4, 11], [9, 12], [10, 12]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 9 false = [[12], [0, 5], [4, 11], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[12], [0, 5], [4, 11], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 9 true = [[0, 5], [4, 11], [10, 12]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [4, 11], [10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 10 false = [[12], [0, 5], [4, 11], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[12], [0, 5], [4, 11], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 10 true = [[0, 5], [4, 11], [9, 12]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [4, 11], [9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 11 false = [[4], [0, 5], [9, 12], [10, 12], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[4], [0, 5], [9, 12], [10, 12], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 11 true = [[0, 5], [9, 12], [10, 12]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [9, 12], [10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 12 false = [[9], [10], [0, 5], [4, 11]] := rfl
  have hn0_12 : isNormCNF [[9], [10], [0, 5], [4, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [4, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 12 true = [[0, 5], [4, 11], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [4, 11], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 4, 5, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6608) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6607)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6607)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6610) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6607)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6611) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6607)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6613) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6607)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km2_d2 hn hn0_0 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6614) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6607) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6607)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km3 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6608) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6608) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6608)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6610) (fg_km3 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6608) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6608) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6608)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6611) (fg_km3 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6608) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6608) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6608)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6613) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6613) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6608) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_6608)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6608) (fg_km2_d2 hn hn0_4 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6614) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6608) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6608)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6610) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6611) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6613) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km3 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6609) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6614)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6610) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6610) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6611) (fg_km5 hn hn1_10 hr1_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6616 rfl (le_of_ble rfl) s_K5_p_6610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6610) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6610) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6613) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6610) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6610) (fg_km5 hn hn0_12 hr1_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6616 rfl (le_of_ble rfl) s_K5_p_6610) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6614)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6611) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6611) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6613) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6611) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6611) (fg_km5 hn hn0_12 hr1_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6618 rfl (le_of_ble rfl) s_K5_p_6611) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6614)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6613) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6613) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6613) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6614)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6620 : FcLB (evalCNF [[0, 5], [4, 11], [10, 12], [2, 9, 12], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6619

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6621 : FcLB (evalCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]]) 12 :=
  have hn : isNormCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 0 false = [[5], [2, 9, 12], [4, 11, 14], [10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [2, 9, 12], [4, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 0 true = [[2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 2 false = [[0, 5], [9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 5], [9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 2 true = [[0, 5], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 4 false = [[0, 5], [11, 14], [2, 9, 12], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 5], [11, 14], [2, 9, 12], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 4 true = [[0, 5], [2, 9, 12], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [2, 9, 12], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 5 false = [[0], [2, 9, 12], [4, 11, 14], [9, 10, 11], [10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0], [2, 9, 12], [4, 11, 14], [9, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 5 true = [[2, 9, 12], [4, 11, 14], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12], [4, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 9 false = [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 9 true = [[0, 5], [4, 11, 14], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [4, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 10 false = [[0, 5], [12, 14], [2, 9, 12], [4, 11, 14], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 5], [12, 14], [2, 9, 12], [4, 11, 14], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 10 true = [[0, 5], [2, 9, 12], [4, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [2, 9, 12], [4, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 11 false = [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 11 true = [[0, 5], [2, 9, 12], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [2, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 12 false = [[0, 5], [2, 9], [10, 14], [4, 11, 14], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 5], [2, 9], [10, 14], [4, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 12 true = [[0, 5], [4, 11, 14], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [4, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 14 false = [[0, 5], [4, 11], [10, 12], [2, 9, 12], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 5], [4, 11], [10, 12], [2, 9, 12], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [2, 9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 14 true = [[0, 5], [2, 9, 12], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [2, 9, 12], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6596) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6601) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6605) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6606) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6620) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6597) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6597)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6596) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6596)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6596) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6596)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6596) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6596) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6596)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6596) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6596)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6596) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6594) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6596) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6596)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6601) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6601) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6601) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6601) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6601) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6599) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6601) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6620)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6605) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6606) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6620) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2188)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6605) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6606) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6620) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6328)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6605) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6605) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6605) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6605) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6606) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6605) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6605) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6620) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6620)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6606) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6620) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6515)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6606) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6606) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6620) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6606)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6622 : FcLB (evalCNF [[0, 5], [2, 9, 12], [4, 11, 14], [3, 10, 12, 14], [5, 9, 10, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6621

theorem s_K5_p_6623 : FcLB (evalCNF [[0, 5], [10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6198

theorem s_K5_p_6624 : FcLB (evalCNF [[4, 11, 13], [9, 12, 13], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6416

theorem s_K5_p_6625 : FcLB (evalCNF [[0, 5], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6624

theorem s_K5_p_6626 : FcLB (evalCNF [[3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6198

theorem s_K5_p_6627 : FcLB (evalCNF [[0, 5], [11, 13], [3, 10, 12], [9, 12, 13], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6213

theorem s_K5_p_6628 : FcLB (evalCNF [[3, 10, 12], [9, 12, 13], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6538

theorem s_K5_p_6629 : FcLB (evalCNF [[0, 5], [3, 10, 12], [9, 12, 13], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6628

theorem s_K5_p_6630 : FcLB (evalCNF [[10, 12], [12, 13], [5, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_486

theorem s_K5_p_6631 : FcLB (evalCNF [[10, 12], [12, 13], [4, 11, 13], [5, 10, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6344 s_K5_p_6630

theorem s_K5_p_6632 : FcLB (evalCNF [[12, 13], [3, 10, 12], [4, 11, 13], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6631

theorem s_K5_p_6633 : FcLB (evalCNF [[0, 5], [12, 13], [3, 10, 12], [4, 11, 13], [5, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6632

theorem s_K5_p_6634 : FcLB (evalCNF [[0, 5], [3, 10], [9, 13], [4, 11, 13], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6590

theorem s_K5_p_6635 : FcLB (evalCNF [[0, 5], [4, 11], [9, 12], [3, 10, 12], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6619

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6636 : FcLB (evalCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]]) 12 :=
  have hn : isNormCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 0 false = [[5], [3, 10, 12], [4, 11, 13], [9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[5], [3, 10, 12], [4, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 0 true = [[3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hr0_3 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 3 false = [[0, 5], [10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 5], [10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 3 true = [[0, 5], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 4 false = [[0, 5], [11, 13], [3, 10, 12], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 5], [11, 13], [3, 10, 12], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 4 true = [[0, 5], [3, 10, 12], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [3, 10, 12], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 5 false = [[0], [3, 10, 12], [4, 11, 13], [9, 10, 11], [9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[0], [3, 10, 12], [4, 11, 13], [9, 10, 11], [9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 5 true = [[3, 10, 12], [4, 11, 13], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 10, 12], [4, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 9 false = [[0, 5], [12, 13], [3, 10, 12], [4, 11, 13], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 5], [12, 13], [3, 10, 12], [4, 11, 13], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 9 true = [[0, 5], [3, 10, 12], [4, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [3, 10, 12], [4, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 10 false = [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 10 true = [[0, 5], [4, 11, 13], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [4, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 11 false = [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 11 true = [[0, 5], [3, 10, 12], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [3, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 12 false = [[0, 5], [3, 10], [9, 13], [4, 11, 13], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 5], [3, 10], [9, 13], [4, 11, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 12 true = [[0, 5], [4, 11, 13], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [4, 11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 13 false = [[0, 5], [4, 11], [9, 12], [3, 10, 12], [5, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 5], [4, 11], [9, 12], [3, 10, 12], [5, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [3, 10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 13 true = [[0, 5], [3, 10, 12], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [3, 10, 12], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6625) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6626)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6629) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6626)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6626)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6633) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6626)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6626)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6626)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6634) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6626)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6635) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6626) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6626)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6625) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6625) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6625) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6625) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6625) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6625) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6623) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6625) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6625)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6629) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6629) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6629) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6629) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6629) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6627) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6629) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6635)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6633) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6634) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6635) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3435)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6633) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6633) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6633) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6633) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6633) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6633) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6634) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6633) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6633) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6635) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6635)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6634) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6635) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6458)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6634) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6635) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6547)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6634) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6634) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6635) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6634)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6637 : FcLB (evalCNF [[0, 5], [3, 10, 12], [4, 11, 13], [2, 9, 12, 13], [5, 9, 10, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6636

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6638 : FcLB (evalCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]]) 15 :=
  have hn : isNormCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 0 false = [[5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 0 true = [[2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 2 false = [[0, 5], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 5], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 2 true = [[0, 5], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 3 false = [[0, 5], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 5], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 3 true = [[0, 5], [2, 9, 12, 13], [4, 11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [2, 9, 12, 13], [4, 11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 4 false = [[0, 5], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 5], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 4 true = [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 5 false = [[0], [9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0], [9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 5 true = [[2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 9 false = [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 9 true = [[0, 5], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 10 false = [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 10 true = [[0, 5], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 11 false = [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 11 true = [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 12 false = [[0, 5], [2, 9, 13], [3, 10, 14], [4, 11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 5], [2, 9, 13], [3, 10, 14], [4, 11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 12 true = [[0, 5], [4, 11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [4, 11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 13 false = [[0, 5], [2, 9, 12], [4, 11, 14], [3, 10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 5], [2, 9, 12], [4, 11, 14], [3, 10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 13 true = [[0, 5], [3, 10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [3, 10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 14 false = [[0, 5], [3, 10, 12], [4, 11, 13], [2, 9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 5], [3, 10, 12], [4, 11, 13], [2, 9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 14 true = [[0, 5], [2, 9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [2, 9, 12, 13], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km3 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km3 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km3 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6208) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6208)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6207) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6207) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6207) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6207) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6207)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6210) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6210) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6210) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6210) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6222) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6223) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6223)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6351) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6351)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6460) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6460)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6549) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6549)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6593) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6593)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6622) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6637) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6622)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6639 : FcLB (evalCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [1, 5, 9, 10, 11]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6638

theorem s_K5_p_6640 : FcLB (evalCNF [[0, 5, 8], [9, 12, 13], [10, 12, 14], [5, 9, 10, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5998

theorem s_K5_p_6641 : FcLB (evalCNF [[0, 5, 8], [9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6640

theorem s_K5_p_6642 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6641

theorem s_K5_p_6643 : FcLB (evalCNF [[0, 5, 8], [9, 12, 13], [3, 10, 12, 14], [1, 5, 9, 10, 11], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6641

theorem s_K5_p_6644 : FcLB (evalCNF [[0, 5, 8], [10, 12, 14], [2, 9, 12, 13], [5, 9, 10, 11], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6640

theorem s_K5_p_6645 : FcLB (evalCNF [[0, 5, 8], [10, 12, 14], [2, 9, 12, 13], [1, 5, 9, 10, 11], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6644

theorem s_K5_p_6646 : FcLB (evalCNF [[0, 5, 8], [9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5998

theorem s_K5_p_6647 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6646

theorem s_K5_p_6648 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14], [1, 5, 9, 10, 11]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6647

theorem s_K5_p_6649 : FcLB (evalCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [4, 8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_507

theorem s_K5_p_6650 : FcLB (evalCNF [[5, 8], [12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6649

theorem s_K5_p_6651 : FcLB (evalCNF [[5, 8], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6650

theorem s_K5_p_6652 : FcLB (evalCNF [[5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6651

theorem s_K5_p_6653 : FcLB (evalCNF [[2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3461

theorem s_K5_p_6654 : FcLB (evalCNF [[0, 5], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6351

theorem s_K5_p_6655 : FcLB (evalCNF [[0, 5, 8], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6651

theorem s_K5_p_6656 : FcLB (evalCNF [[5, 8], [12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6650

theorem s_K5_p_6657 : FcLB (evalCNF [[12, 13], [0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6656

theorem s_K5_p_6658 : FcLB (evalCNF [[5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6028 s_K5_p_500

theorem s_K5_p_6659 : FcLB (evalCNF [[5, 8], [3, 10, 14], [5, 10, 11], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6658

theorem s_K5_p_6660 : FcLB (evalCNF [[5, 8], [3, 10, 14], [1, 5, 10, 11], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6659

theorem s_K5_p_6661 : FcLB (evalCNF [[0, 5, 8], [3, 10, 14], [1, 5, 10, 11], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6660

theorem s_K5_p_6662 : FcLB (evalCNF [[0, 5, 8], [3, 10, 14], [1, 5, 10, 11], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6661

theorem s_K5_p_6663 : FcLB (evalCNF [[0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6662

theorem s_K5_p_6664 : FcLB (evalCNF [[5, 8], [2, 12, 13], [5, 10, 11], [10, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6649

theorem s_K5_p_6665 : FcLB (evalCNF [[5, 8], [2, 12, 13], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6664

theorem s_K5_p_6666 : FcLB (evalCNF [[0, 5, 8], [2, 12, 13], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6665

theorem s_K5_p_6667 : FcLB (evalCNF [[5, 8], [12, 13], [5, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_507

theorem s_K5_p_6668 : FcLB (evalCNF [[5, 8], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6667

theorem s_K5_p_6669 : FcLB (evalCNF [[5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6668

theorem s_K5_p_6670 : FcLB (evalCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6669

theorem s_K5_p_6671 : FcLB (evalCNF [[5, 8], [5, 11], [12, 13], [3, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_306

theorem s_K5_p_6672 : FcLB (evalCNF [[3, 14], [5, 8], [5, 11], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_302

theorem s_K5_p_6673 : FcLB (evalCNF [[5, 8], [5, 11], [3, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6672

theorem s_K5_p_6674 : FcLB (evalCNF [[2, 13], [5, 8], [5, 11], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_302

theorem s_K5_p_6675 : FcLB (evalCNF [[2, 13], [3, 14], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6676 : FcLB (evalCNF [[2, 13], [3, 14], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6675

theorem s_K5_p_6677 : FcLB (evalCNF [[5], [2, 13], [3, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6240

theorem s_K5_p_6678 : FcLB (evalCNF [[5], [2, 13], [3, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6675

theorem s_K5_p_6679 : FcLB (evalCNF [[3, 14], [5, 8], [5, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_303

theorem s_K5_p_6680 : FcLB (evalCNF [[2], [3, 14], [5, 8], [5, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6679

theorem s_K5_p_6681 : FcLB (evalCNF [[2, 13], [5, 8], [5, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_301

theorem s_K5_p_6682 : FcLB (evalCNF [[3], [2, 13], [5, 8], [5, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6681

theorem s_K5_p_6683 : FcLB (evalCNF [[2], [3, 14]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1502

theorem s_K5_p_6684 : FcLB (evalCNF [[2, 13], [3, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6683

theorem s_K5_p_6685 : FcLB (evalCNF [[11], [2, 13], [3, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6684

theorem s_K5_p_6686 : FcLB (evalCNF [[8], [11], [2, 13], [3, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6685

theorem s_K5_p_6687 : FcLB (evalCNF [[5], [2, 13], [3, 14]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6684

theorem s_K5_p_6688 : FcLB (evalCNF [[2, 13], [3, 14], [5, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6687

theorem s_K5_p_6689 : FcLB (evalCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 2 false = [[13], [3, 14], [5, 8], [5, 11]] := rfl
  have hn0_2 : isNormCNF [[13], [3, 14], [5, 8], [5, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 2 true = [[3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] := rfl
  have hr0_3 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 3 false = [[14], [2, 13], [5, 8], [5, 11]] := rfl
  have hn0_3 : isNormCNF [[14], [2, 13], [5, 8], [5, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 3 true = [[2, 13], [5, 8], [5, 11], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[2, 13], [5, 8], [5, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 5 false = [[8], [11], [2, 13], [3, 14]] := rfl
  have hn0_5 : isNormCNF [[8], [11], [2, 13], [3, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 5 true = [[2, 13], [3, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 13], [3, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 8 false = [[5], [2, 13], [3, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5], [2, 13], [3, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 8 true = [[2, 13], [3, 14], [5, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [3, 14], [5, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 11 false = [[5], [2, 13], [3, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[5], [2, 13], [3, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 11 true = [[2, 13], [3, 14], [5, 8]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [3, 14], [5, 8]] = true := rfl
  have hr0_13 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 13 false = [[2], [3, 14], [5, 8], [5, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [3, 14], [5, 8], [5, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 13 true = [[3, 14], [5, 8], [5, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 14], [5, 8], [5, 11]] = true := rfl
  have hr0_14 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 14 false = [[3], [2, 13], [5, 8], [5, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [2, 13], [5, 8], [5, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] 14 true = [[2, 13], [5, 8], [5, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 13], [5, 8], [5, 11]] = true := rfl
  cnf_first_gate (vs := [2, 3, 5, 8, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6674) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6672)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6676) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6672)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6677) (fg_km3 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6672)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6678) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6672)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6680) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6680) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_6672)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6682) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6672) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6672)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6674) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6676) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6674) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6674)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6677) (fg_km3 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6674) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6674) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6674)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6678) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6674) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6674) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6674)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6680) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6674) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6674) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6674)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6682) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6682) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6674) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_6674)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6677) (fg_km5 hn hn1_8 hr0_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6686 rfl (le_of_ble rfl) s_K5_p_6676) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6676) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6676)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6678) (fg_km5 hn hn1_11 hr0_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6686 rfl (le_of_ble rfl) s_K5_p_6676) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6676) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6676)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6680) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6680) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6676) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6676)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6682) (fg_km4 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6682) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6676) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6676)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6677) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6677) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6678) (fg_km5 hn hn1_11 hr1_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6688 rfl (le_of_ble rfl) s_K5_p_6677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6677) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6677) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6680) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6677) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6677) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6682) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6682)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6678) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6678) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6680) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6678) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6678) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6682) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6682)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6680) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6680) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6682) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6680)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6690 : FcLB (evalCNF [[5, 8], [5, 11], [12, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_303

theorem s_K5_p_6691 : FcLB (evalCNF [[2, 12], [5, 8], [5, 11], [12, 14], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_304 s_K5_p_6690

theorem s_K5_p_6692 : FcLB (evalCNF [[2, 12], [5, 8], [5, 11], [3, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6691

theorem s_K5_p_6693 : FcLB (evalCNF [[5, 8], [5, 11], [12, 14], [2, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_306

theorem s_K5_p_6694 : FcLB (evalCNF [[5, 8], [5, 11], [2, 12, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6674

theorem s_K5_p_6695 : FcLB (evalCNF [[5, 8], [5, 11], [12, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_301

theorem s_K5_p_6696 : FcLB (evalCNF [[3, 12], [5, 8], [5, 11], [12, 13], [8, 11, 13]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_305 s_K5_p_6695

theorem s_K5_p_6697 : FcLB (evalCNF [[3, 12], [5, 8], [5, 11], [2, 12, 13], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6696

theorem s_K5_p_6698 : FcLB (evalCNF [[5], [2, 12, 13], [3, 12, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4188

theorem s_K5_p_6699 : FcLB (evalCNF [[2, 12, 13], [3, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1599

theorem s_K5_p_6700 : FcLB (evalCNF [[5], [2, 12, 13], [3, 12, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1599

theorem s_K5_p_6701 : FcLB (evalCNF [[12, 13], [13, 14], [3, 12, 14]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_281

theorem s_K5_p_6702 : FcLB (evalCNF [[13, 14], [2, 12, 13], [3, 12, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6701

theorem s_K5_p_6703 : FcLB (evalCNF [[5], [13, 14], [2, 12, 13], [3, 12, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6702

theorem s_K5_p_6704 : FcLB (evalCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 2 false = [[5, 8], [5, 11], [12, 13], [3, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_2 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 2 true = [[5, 8], [5, 11], [3, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[5, 8], [5, 11], [3, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 3 false = [[5, 8], [5, 11], [12, 14], [2, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[5, 8], [5, 11], [12, 14], [2, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 3 true = [[5, 8], [5, 11], [2, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[5, 8], [5, 11], [2, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 5 false = [[8], [11], [2, 12, 13], [3, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[8], [11], [2, 12, 13], [3, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 5 true = [[2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 8 false = [[5], [2, 12, 13], [3, 12, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5], [2, 12, 13], [3, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 8 true = [[5, 11], [2, 12, 13], [3, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 11], [2, 12, 13], [3, 12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 11 false = [[5], [2, 12, 13], [3, 12, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[5], [2, 12, 13], [3, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 11 true = [[5, 8], [2, 12, 13], [3, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 8], [2, 12, 13], [3, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 12 false = [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 13], [3, 14], [5, 8], [5, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 12 true = [[5, 8], [5, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 8], [5, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 13 false = [[2, 12], [5, 8], [5, 11], [3, 12, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [5, 8], [5, 11], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 13 true = [[5, 8], [5, 11], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 8], [5, 11], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 14 false = [[3, 12], [5, 8], [5, 11], [2, 12, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [5, 8], [5, 11], [2, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [8, 11, 13, 14]] 14 true = [[5, 8], [5, 11], [2, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 8], [5, 11], [2, 12, 13]] = true := rfl
  cnf_first_gate (vs := [2, 3, 5, 8, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6673) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6673)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6673) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6673)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6673) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6673)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6673) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6673)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6673) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6673) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6692)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6671) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6673) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6673)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6694) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6694) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6694) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6694) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6694) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6693) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6694) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6697)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6698) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_5 hr0_5 hr1_8 hr1_5 rfl (Or.inr ⟨rfl, hn1_8, rfl⟩) (Or.inr ⟨rfl, hn0_5, rfl⟩) rfl (le_of_ble rfl) s_K5_p_4188) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6699) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6699)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6700) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_5 hr0_5 hr1_11 hr1_5 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn0_5, rfl⟩) rfl (le_of_ble rfl) s_K5_p_1599) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6699) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6699)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6689) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6689) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6699) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6699)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6692) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6692) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6699) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6699)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6697) (fg_km4 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6697) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6699) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6699)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6698) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6698) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6700) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_8 hr1_8 hr1_11 hr0_8 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn1_8, rfl⟩) rfl (le_of_ble rfl) s_K5_p_6703)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6698) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6698) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6689) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6698) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6698) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6692) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6692)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6698) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6698) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6697) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6697)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6700) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6700) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6689) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6700) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6700) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6692) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6692)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6700) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6700) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6697) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6697)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6689) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6689) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6692) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6689) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6689) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6697) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6689)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6692) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6692) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6697) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6692)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6705 : FcLB (evalCNF [[5, 8], [5, 11], [2, 12, 13], [3, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6704

theorem s_K5_p_6706 : FcLB (evalCNF [[5, 8], [1, 5, 11], [2, 12, 13], [3, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6705

theorem s_K5_p_6707 : FcLB (evalCNF [[0, 5, 8], [1, 5, 11], [2, 12, 13], [3, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6706

theorem s_K5_p_6708 : FcLB (evalCNF [[5, 8], [5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_497

theorem s_K5_p_6709 : FcLB (evalCNF [[5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6708

theorem s_K5_p_6710 : FcLB (evalCNF [[1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1369

theorem s_K5_p_6711 : FcLB (evalCNF [[0, 5], [5, 10], [13, 14], [2, 12, 13], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6340

theorem s_K5_p_6712 : FcLB (evalCNF [[0, 5], [13, 14], [1, 5, 10], [2, 12, 13], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6711

theorem s_K5_p_6713 : FcLB (evalCNF [[5, 10], [0, 5, 8], [2, 12, 13], [8, 13, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6708

theorem s_K5_p_6714 : FcLB (evalCNF [[0, 5, 8], [2, 12, 13], [8, 13, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1376

theorem s_K5_p_6715 : FcLB (evalCNF [[5, 8], [12, 13], [12, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_289

theorem s_K5_p_6716 : FcLB (evalCNF [[1, 5], [5, 8], [12, 13], [12, 14], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_291 s_K5_p_6715

theorem s_K5_p_6717 : FcLB (evalCNF [[1, 5], [5, 8], [12, 14], [2, 12, 13], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6716

theorem s_K5_p_6718 : FcLB (evalCNF [[1, 5], [12, 14], [0, 5, 8], [2, 12, 13], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6717

theorem s_K5_p_6719 : FcLB (evalCNF [[5, 8], [12, 13], [1, 5, 10], [8, 13, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_497

theorem s_K5_p_6720 : FcLB (evalCNF [[12, 13], [0, 5, 8], [1, 5, 10], [8, 13, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6719

theorem s_K5_p_6721 : FcLB (evalCNF [[5, 8], [5, 10], [10, 14], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6722 : FcLB (evalCNF [[5, 8], [5, 10], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_488

theorem s_K5_p_6723 : FcLB (evalCNF [[5, 8], [5, 10], [8, 13, 14], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6721 s_K5_p_6722

theorem s_K5_p_6724 : FcLB (evalCNF [[5, 8], [1, 5, 10], [8, 13, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6723

theorem s_K5_p_6725 : FcLB (evalCNF [[0, 5, 8], [1, 5, 10], [8, 13, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6724

theorem s_K5_p_6726 : FcLB (evalCNF [[2, 13], [5, 8], [5, 10], [10, 14], [8, 13, 14]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_768 s_K5_p_6721

theorem s_K5_p_6727 : FcLB (evalCNF [[13], [5, 8], [10, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6027

theorem s_K5_p_6728 : FcLB (evalCNF [[2, 13], [5, 8], [10, 14], [8, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_769 s_K5_p_1383 s_K5_p_6727 s_K5_p_1387 s_K5_p_1391

theorem s_K5_p_6729 : FcLB (evalCNF [[2, 13], [5, 8], [10, 14], [1, 5, 10], [8, 13, 14]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6726 s_K5_p_6728

theorem s_K5_p_6730 : FcLB (evalCNF [[2, 13], [10, 14], [0, 5, 8], [1, 5, 10], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6729

theorem s_K5_p_6731 : FcLB (evalCNF [[5, 8], [5, 10], [8, 14], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6732 : FcLB (evalCNF [[2, 12], [5, 8], [5, 10], [8, 14], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_580 s_K5_p_6731

theorem s_K5_p_6733 : FcLB (evalCNF [[12], [5, 10], [8, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6058

theorem s_K5_p_6734 : FcLB (evalCNF [[2, 12], [5, 10], [8, 14], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_581 s_K5_p_1394 s_K5_p_6733 s_K5_p_1398 s_K5_p_1402

theorem s_K5_p_6735 : FcLB (evalCNF [[2, 12], [5, 10], [8, 14], [0, 5, 8], [10, 12, 14]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6732 s_K5_p_6734

theorem s_K5_p_6736 : FcLB (evalCNF [[2, 12], [8, 14], [0, 5, 8], [1, 5, 10], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6735

theorem s_K5_p_6737 : FcLB (evalCNF [[5, 8], [5, 10], [8, 13], [10, 12], [2, 12, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_496

theorem s_K5_p_6738 : FcLB (evalCNF [[5, 8], [8, 13], [10, 12], [1, 5, 10], [2, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6737

theorem s_K5_p_6739 : FcLB (evalCNF [[8, 13], [10, 12], [0, 5, 8], [1, 5, 10], [2, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6738

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6740 : FcLB (evalCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]]) 12 :=
  have hn : isNormCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 0 false = [[5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 0 true = [[1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 1 false = [[5, 10], [0, 5, 8], [2, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[5, 10], [0, 5, 8], [2, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 1 true = [[0, 5, 8], [2, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 8], [2, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 2 false = [[12, 13], [0, 5, 8], [1, 5, 10], [8, 13, 14], [10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[12, 13], [0, 5, 8], [1, 5, 10], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 2 true = [[0, 5, 8], [1, 5, 10], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [1, 5, 10], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 5 false = [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 5 true = [[2, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 8 false = [[0, 5], [13, 14], [1, 5, 10], [2, 12, 13], [10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [13, 14], [1, 5, 10], [2, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 8 true = [[1, 5, 10], [2, 12, 13], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 10], [2, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 10 false = [[1, 5], [12, 14], [0, 5, 8], [2, 12, 13], [8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 5], [12, 14], [0, 5, 8], [2, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 10 true = [[0, 5, 8], [2, 12, 13], [8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 8], [2, 12, 13], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 12 false = [[2, 13], [10, 14], [0, 5, 8], [1, 5, 10], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 13], [10, 14], [0, 5, 8], [1, 5, 10], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 12 true = [[0, 5, 8], [1, 5, 10], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [1, 5, 10], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 13 false = [[2, 12], [8, 14], [0, 5, 8], [1, 5, 10], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [8, 14], [0, 5, 8], [1, 5, 10], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 13 true = [[0, 5, 8], [1, 5, 10], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 8], [1, 5, 10], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 14 false = [[8, 13], [10, 12], [0, 5, 8], [1, 5, 10], [2, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[8, 13], [10, 12], [0, 5, 8], [1, 5, 10], [2, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 14 true = [[0, 5, 8], [1, 5, 10], [2, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 5, 8, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6710) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6710) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6710) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6710) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6710) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6710) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6710) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6709) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6710) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6710)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6714) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6714) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6714) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6714) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6718)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6714) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6714) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6713) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6714) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6714)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6725) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6725) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6725) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6725) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6725) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6736)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6720) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6725) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6725)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6712) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6718) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6730) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6736) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6739) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1410)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6712) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6712) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6718) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6712) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6712) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6730) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6712) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6712) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6736) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6712) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6712) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6739) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6712)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6718) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6718) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6730) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6718)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6718) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6718) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6736) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6718)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6718) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6718) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6739) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6718)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6730) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6730) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6736) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6730) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6730) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6739) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6730)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6736) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6736) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6739) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6736)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6741 : FcLB (evalCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [10, 12, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6740

theorem s_K5_p_6742 : FcLB (evalCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6741

theorem s_K5_p_6743 : FcLB (evalCNF [[5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6658

theorem s_K5_p_6744 : FcLB (evalCNF [[2, 13], [5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6743

theorem s_K5_p_6745 : FcLB (evalCNF [[3, 10, 14], [5, 10, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_594

theorem s_K5_p_6746 : FcLB (evalCNF [[3, 10, 14], [5, 10, 11], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6745

theorem s_K5_p_6747 : FcLB (evalCNF [[2, 13], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6746

theorem s_K5_p_6748 : FcLB (evalCNF [[2], [5, 8], [10, 14], [5, 10, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6028

theorem s_K5_p_6749 : FcLB (evalCNF [[2, 13], [10, 14], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
