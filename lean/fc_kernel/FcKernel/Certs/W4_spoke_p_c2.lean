import FcKernel.CertHelpers
import FcKernel.Certs.W4_spoke_p_c0
import FcKernel.Certs.W4_spoke_p_c1

namespace FcKernel.Certs

theorem s_W4_spoke_p_500 : FcLB (evalCNF [[5, 11], [7, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_499

theorem s_W4_spoke_p_501 : FcLB (evalCNF [[6], [5, 11], [7, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_500

theorem s_W4_spoke_p_502 : FcLB (evalCNF [[2], [5, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_51

theorem s_W4_spoke_p_503 : FcLB (evalCNF [[2, 6], [5, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_502

theorem s_W4_spoke_p_504 : FcLB (evalCNF [[7], [2, 6], [5, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_503

theorem s_W4_spoke_p_505 : FcLB (evalCNF [[6], [7], [5, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_499

theorem s_W4_spoke_p_506 : FcLB (evalCNF [[2, 6], [5, 11], [7, 10], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_497 s_W4_spoke_p_498 s_W4_spoke_p_501 s_W4_spoke_p_504 s_W4_spoke_p_505

theorem s_W4_spoke_p_507 : FcLB (evalCNF [[2, 6], [5, 11], [7, 10], [4, 10, 11], [5, 6, 7]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_496 s_W4_spoke_p_506

theorem s_W4_spoke_p_508 : FcLB (evalCNF [[2, 6], [7, 10], [1, 5, 11], [4, 10, 11], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_507

theorem s_W4_spoke_p_509 : FcLB (evalCNF [[5, 11], [10, 11], [2, 6, 9], [5, 6, 7], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_60

theorem s_W4_spoke_p_510 : FcLB (evalCNF [[10, 11], [1, 5, 11], [2, 6, 9], [5, 6, 7], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_509

theorem s_W4_spoke_p_511 : FcLB (evalCNF [[1, 5, 11], [2, 6, 9], [5, 6, 7], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_477

theorem s_W4_spoke_p_512 : FcLB (evalCNF [[11], [6, 9], [7, 9], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_478

theorem s_W4_spoke_p_513 : FcLB (evalCNF [[5, 11], [6, 9], [7, 9], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_165

theorem s_W4_spoke_p_514 : FcLB (evalCNF [[4, 11], [5, 11], [6, 9], [7, 9], [5, 6, 7]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_512 s_W4_spoke_p_513

theorem s_W4_spoke_p_515 : FcLB (evalCNF [[4, 11], [5, 11], [7, 9], [2, 6, 9], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_514

theorem s_W4_spoke_p_516 : FcLB (evalCNF [[4, 11], [7, 9], [1, 5, 11], [2, 6, 9], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_515

theorem s_W4_spoke_p_517 : FcLB (evalCNF [[5, 6], [5, 11], [9, 10], [2, 6, 9], [4, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_426

theorem s_W4_spoke_p_518 : FcLB (evalCNF [[5, 6], [9, 10], [1, 5, 11], [2, 6, 9], [4, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_517

theorem s_W4_spoke_p_519 : FcLB (evalCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]]) 12 :=
  have hn : isNormCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 1 false = [[5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] := rfl
  have hr1_1 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 1 true = [[2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] := rfl
  have hn1_1 : isNormCNF [[2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 2 false = [[6, 9], [1, 5, 11], [4, 10, 11], [5, 6, 7], [7, 9, 10]] := rfl
  have hn0_2 : isNormCNF [[6, 9], [1, 5, 11], [4, 10, 11], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 2 true = [[1, 5, 11], [4, 10, 11], [5, 6, 7], [7, 9, 10]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 11], [4, 10, 11], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 4 false = [[10, 11], [1, 5, 11], [2, 6, 9], [5, 6, 7], [7, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[10, 11], [1, 5, 11], [2, 6, 9], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 4 true = [[1, 5, 11], [2, 6, 9], [5, 6, 7], [7, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 11], [2, 6, 9], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 5 false = [[1, 11], [6, 7], [2, 6, 9], [4, 10, 11], [7, 9, 10]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [6, 7], [2, 6, 9], [4, 10, 11], [7, 9, 10]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 5 true = [[2, 6, 9], [4, 10, 11], [7, 9, 10]] := rfl
  have hn1_5 : isNormCNF [[2, 6, 9], [4, 10, 11], [7, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 6 false = [[2, 9], [5, 7], [1, 5, 11], [4, 10, 11], [7, 9, 10]] := rfl
  have hn0_6 : isNormCNF [[2, 9], [5, 7], [1, 5, 11], [4, 10, 11], [7, 9, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 6 true = [[1, 5, 11], [4, 10, 11], [7, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 11], [4, 10, 11], [7, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 7 false = [[5, 6], [9, 10], [1, 5, 11], [2, 6, 9], [4, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[5, 6], [9, 10], [1, 5, 11], [2, 6, 9], [4, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 7 true = [[1, 5, 11], [2, 6, 9], [4, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 9 false = [[2, 6], [7, 10], [1, 5, 11], [4, 10, 11], [5, 6, 7]] := rfl
  have hn0_9 : isNormCNF [[2, 6], [7, 10], [1, 5, 11], [4, 10, 11], [5, 6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 9 true = [[1, 5, 11], [4, 10, 11], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 5, 11], [4, 10, 11], [5, 6, 7]] = true := rfl
  have hr0_10 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 10 false = [[4, 11], [7, 9], [1, 5, 11], [2, 6, 9], [5, 6, 7]] := rfl
  have hn0_10 : isNormCNF [[4, 11], [7, 9], [1, 5, 11], [2, 6, 9], [5, 6, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 10 true = [[1, 5, 11], [2, 6, 9], [5, 6, 7]] := rfl
  have hn1_10 : isNormCNF [[1, 5, 11], [2, 6, 9], [5, 6, 7]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 11 false = [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]] 11 true = [[2, 6, 9], [5, 6, 7], [7, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[2, 6, 9], [5, 6, 7], [7, 9, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_433) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_437) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_487)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_488) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_493)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_511) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_511) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_511) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_511) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_511) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_510) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_511) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_487)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_508) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_516) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_487) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_438)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_508) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_516) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_487) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_286)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_508) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_516) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_487) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_518)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_508) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_508) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_516) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_508) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_508) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_487) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_508)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_516) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_516) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_487) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_516)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_520 : FcLB (evalCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [3, 7, 9, 10]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_519

theorem s_W4_spoke_p_521 : FcLB (evalCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [0, 5, 6, 7], [3, 7, 9, 10]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_520

theorem s_W4_spoke_p_522 : FcLB (evalCNF [[6, 8], [7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_61

theorem s_W4_spoke_p_523 : FcLB (evalCNF [[6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_522

theorem s_W4_spoke_p_524 : FcLB (evalCNF [[7, 10], [10, 11], [5, 8, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_489

theorem s_W4_spoke_p_525 : FcLB (evalCNF [[7, 10], [10, 11], [5, 6, 7], [5, 8, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_312 s_W4_spoke_p_524

theorem s_W4_spoke_p_526 : FcLB (evalCNF [[7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_525

theorem s_W4_spoke_p_527 : FcLB (evalCNF [[3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_526

theorem s_W4_spoke_p_528 : FcLB (evalCNF [[2, 6], [5, 11], [3, 7, 10], [4, 10, 11], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_507

theorem s_W4_spoke_p_529 : FcLB (evalCNF [[7, 10], [2, 6, 8], [4, 10, 11], [5, 6, 7], [5, 8, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_522

theorem s_W4_spoke_p_530 : FcLB (evalCNF [[6, 8], [5, 6, 7], [5, 8, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_81

theorem s_W4_spoke_p_531 : FcLB (evalCNF [[4, 11], [6, 8], [5, 6, 7], [5, 8, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_530

theorem s_W4_spoke_p_532 : FcLB (evalCNF [[4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_531

theorem s_W4_spoke_p_533 : FcLB (evalCNF [[2, 6, 8], [4, 10, 11], [5, 6, 7], [5, 8, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_532

theorem s_W4_spoke_p_534 : FcLB (evalCNF [[3, 10], [5, 6], [2, 6, 8], [4, 10, 11], [5, 8, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_383

theorem s_W4_spoke_p_535 : FcLB (evalCNF [[3, 7], [4, 11], [6, 8], [5, 6, 7], [5, 8, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_531

theorem s_W4_spoke_p_536 : FcLB (evalCNF [[3, 7], [4, 11], [5, 6, 7], [5, 8, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_537 : FcLB (evalCNF [[4, 11], [5, 7], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_538 : FcLB (evalCNF [[2, 8], [5, 7], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_539 : FcLB (evalCNF [[5], [4, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_329

theorem s_W4_spoke_p_540 : FcLB (evalCNF [[4, 11], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_539

theorem s_W4_spoke_p_541 : FcLB (evalCNF [[8], [4, 11], [5, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_540

theorem s_W4_spoke_p_542 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_W4_spoke_p_543 : FcLB (evalCNF [[2, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_542

theorem s_W4_spoke_p_544 : FcLB (evalCNF [[5], [2, 8]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_543

theorem s_W4_spoke_p_545 : FcLB (evalCNF [[2, 8], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_544

theorem s_W4_spoke_p_546 : FcLB (evalCNF [[11], [2, 8], [5, 7]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_545

theorem s_W4_spoke_p_547 : FcLB (evalCNF [[11], [5, 7]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_456

theorem s_W4_spoke_p_548 : FcLB (evalCNF [[8], [11], [5, 7]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_547

theorem s_W4_spoke_p_549 : FcLB (evalCNF [[2, 8], [4, 11], [5, 7], [5, 8, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_537 s_W4_spoke_p_538 s_W4_spoke_p_541 s_W4_spoke_p_546 s_W4_spoke_p_548

theorem s_W4_spoke_p_550 : FcLB (evalCNF [[2, 8], [3, 7], [4, 11], [5, 7], [5, 8, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_549

theorem s_W4_spoke_p_551 : FcLB (evalCNF [[3, 7], [5, 11], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_552 : FcLB (evalCNF [[3], [5, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_51

theorem s_W4_spoke_p_553 : FcLB (evalCNF [[3, 7], [5, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_552

theorem s_W4_spoke_p_554 : FcLB (evalCNF [[6], [3, 7], [5, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_553

theorem s_W4_spoke_p_555 : FcLB (evalCNF [[2, 6], [3, 7], [5, 11], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_551 s_W4_spoke_p_498 s_W4_spoke_p_554 s_W4_spoke_p_504 s_W4_spoke_p_505

theorem s_W4_spoke_p_556 : FcLB (evalCNF [[2, 6], [3, 7], [4, 11], [5, 11], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_555

theorem s_W4_spoke_p_557 : FcLB (evalCNF [[4, 11], [2, 6, 8], [5, 8, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_326

theorem s_W4_spoke_p_558 : FcLB (evalCNF [[7], [4, 11], [2, 6, 8], [5, 8, 11]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_557

theorem s_W4_spoke_p_559 : FcLB (evalCNF [[4, 11], [5, 6], [2, 6, 8], [5, 8, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_400

theorem s_W4_spoke_p_560 : FcLB (evalCNF [[3], [4, 11], [5, 6], [2, 6, 8], [5, 8, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_559

theorem s_W4_spoke_p_561 : FcLB (evalCNF [[2, 6], [3, 7], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_562 : FcLB (evalCNF [[3, 7], [2, 6, 8], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_561

theorem s_W4_spoke_p_563 : FcLB (evalCNF [[11], [3, 7], [2, 6, 8], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_562

theorem s_W4_spoke_p_564 : FcLB (evalCNF [[3, 7], [6, 8], [5, 6, 7], [5, 8, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_530

theorem s_W4_spoke_p_565 : FcLB (evalCNF [[3, 7], [2, 6, 8], [5, 6, 7], [5, 8, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_564

theorem s_W4_spoke_p_566 : FcLB (evalCNF [[5, 8], [6, 8], [5, 6, 7]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_80

theorem s_W4_spoke_p_567 : FcLB (evalCNF [[3, 7], [5, 8], [6, 8], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_566

theorem s_W4_spoke_p_568 : FcLB (evalCNF [[3, 7], [5, 8], [2, 6, 8], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_567

theorem s_W4_spoke_p_569 : FcLB (evalCNF [[4], [3, 7], [5, 8], [2, 6, 8], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_568

theorem s_W4_spoke_p_570 : FcLB (evalCNF [[4, 11], [6, 8], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_571 : FcLB (evalCNF [[7], [4, 11], [6, 8], [8, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_570

theorem s_W4_spoke_p_572 : FcLB (evalCNF [[4, 11], [6, 7], [6, 8], [8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_573 : FcLB (evalCNF [[3, 7], [4, 11], [6, 7], [6, 8], [8, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_571 s_W4_spoke_p_572

theorem s_W4_spoke_p_574 : FcLB (evalCNF [[3, 7], [4, 11], [6, 7], [8, 11], [2, 6, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_573

theorem s_W4_spoke_p_575 : FcLB (evalCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]]) 10 :=
  have hn : isNormCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr0_2 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 2 false = [[3, 7], [4, 11], [6, 8], [5, 6, 7], [5, 8, 11]] := rfl
  have hr1_2 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 2 true = [[3, 7], [4, 11], [5, 6, 7], [5, 8, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 7], [4, 11], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 3 false = [[7], [4, 11], [2, 6, 8], [5, 8, 11]] := rfl
  have hn0_3 : isNormCNF [[7], [4, 11], [2, 6, 8], [5, 8, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 3 true = [[4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 4 false = [[11], [3, 7], [2, 6, 8], [5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[11], [3, 7], [2, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 4 true = [[3, 7], [2, 6, 8], [5, 6, 7], [5, 8, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 7], [2, 6, 8], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 5 false = [[3, 7], [4, 11], [6, 7], [8, 11], [2, 6, 8]] := rfl
  have hn0_5 : isNormCNF [[3, 7], [4, 11], [6, 7], [8, 11], [2, 6, 8]] = true := rfl
  have hr1_5 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 5 true = [[3, 7], [4, 11], [2, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[3, 7], [4, 11], [2, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 6 false = [[2, 8], [3, 7], [4, 11], [5, 7], [5, 8, 11]] := rfl
  have hn0_6 : isNormCNF [[2, 8], [3, 7], [4, 11], [5, 7], [5, 8, 11]] = true := rfl
  have hr1_6 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 6 true = [[3, 7], [4, 11], [5, 8, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 7], [4, 11], [5, 8, 11]] = true := rfl
  have hr0_7 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 7 false = [[3], [4, 11], [5, 6], [2, 6, 8], [5, 8, 11]] := rfl
  have hn0_7 : isNormCNF [[3], [4, 11], [5, 6], [2, 6, 8], [5, 8, 11]] = true := rfl
  have hr1_7 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 7 true = [[4, 11], [2, 6, 8], [5, 8, 11]] := rfl
  have hn1_7 : isNormCNF [[4, 11], [2, 6, 8], [5, 8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 8 false = [[2, 6], [3, 7], [4, 11], [5, 11], [5, 6, 7]] := rfl
  have hn0_8 : isNormCNF [[2, 6], [3, 7], [4, 11], [5, 11], [5, 6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 8 true = [[3, 7], [4, 11], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[3, 7], [4, 11], [5, 6, 7]] = true := rfl
  have hr0_11 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 11 false = [[4], [3, 7], [5, 8], [2, 6, 8], [5, 6, 7]] := rfl
  have hn0_11 : isNormCNF [[4], [3, 7], [5, 8], [2, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_11 : restrictCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] 11 true = [[3, 7], [2, 6, 8], [5, 6, 7]] := rfl
  have hn1_11 : isNormCNF [[3, 7], [2, 6, 8], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 6, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_535) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_536)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_560) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W4_spoke_p_532)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_558) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_532)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_563) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_563) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_565) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_563) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_563) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_565) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_563) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_563) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_565) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_563) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_563) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_565) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_563) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_569) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_565) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W4_spoke_p_565)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_560) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_556) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_569) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_574)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_560) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_556) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_569) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_550)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_560) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_560) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_556) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_560) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_560) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_569) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_560)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_556) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_556) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_569) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_556)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_576 : FcLB (evalCNF [[6, 8], [10, 11], [3, 7, 10], [5, 6, 7], [5, 8, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_61

theorem s_W4_spoke_p_577 : FcLB (evalCNF [[10, 11], [2, 6, 8], [3, 7, 10], [5, 6, 7], [5, 8, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_576

theorem s_W4_spoke_p_578 : FcLB (evalCNF [[2, 6, 8], [3, 7, 10], [5, 6, 7], [5, 8, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_565

theorem s_W4_spoke_p_579 : FcLB (evalCNF [[10], [5, 8], [6, 8], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_566

theorem s_W4_spoke_p_580 : FcLB (evalCNF [[5, 8], [6, 8], [7, 10], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_421

theorem s_W4_spoke_p_581 : FcLB (evalCNF [[4, 10], [5, 8], [6, 8], [7, 10], [5, 6, 7]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_579 s_W4_spoke_p_580

theorem s_W4_spoke_p_582 : FcLB (evalCNF [[4, 10], [5, 8], [6, 8], [3, 7, 10], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_581

theorem s_W4_spoke_p_583 : FcLB (evalCNF [[4, 10], [5, 8], [2, 6, 8], [3, 7, 10], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_582

theorem s_W4_spoke_p_584 : FcLB (evalCNF [[6, 7], [6, 8], [8, 11], [3, 7, 10], [4, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_228

theorem s_W4_spoke_p_585 : FcLB (evalCNF [[6, 7], [8, 11], [2, 6, 8], [3, 7, 10], [4, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_584

theorem s_W4_spoke_p_586 : FcLB (evalCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]]) 12 :=
  have hn : isNormCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 2 false = [[6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] := rfl
  have hr1_2 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 2 true = [[3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr0_3 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 3 false = [[7, 10], [2, 6, 8], [4, 10, 11], [5, 6, 7], [5, 8, 11]] := rfl
  have hn0_3 : isNormCNF [[7, 10], [2, 6, 8], [4, 10, 11], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 3 true = [[2, 6, 8], [4, 10, 11], [5, 6, 7], [5, 8, 11]] := rfl
  have hn1_3 : isNormCNF [[2, 6, 8], [4, 10, 11], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr0_4 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 4 false = [[10, 11], [2, 6, 8], [3, 7, 10], [5, 6, 7], [5, 8, 11]] := rfl
  have hn0_4 : isNormCNF [[10, 11], [2, 6, 8], [3, 7, 10], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 4 true = [[2, 6, 8], [3, 7, 10], [5, 6, 7], [5, 8, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 6, 8], [3, 7, 10], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr0_5 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 5 false = [[6, 7], [8, 11], [2, 6, 8], [3, 7, 10], [4, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[6, 7], [8, 11], [2, 6, 8], [3, 7, 10], [4, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 5 true = [[2, 6, 8], [3, 7, 10], [4, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 6 false = [[2, 8], [5, 7], [3, 7, 10], [4, 10, 11], [5, 8, 11]] := rfl
  have hn0_6 : isNormCNF [[2, 8], [5, 7], [3, 7, 10], [4, 10, 11], [5, 8, 11]] = true := rfl
  have hr1_6 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 6 true = [[3, 7, 10], [4, 10, 11], [5, 8, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 7, 10], [4, 10, 11], [5, 8, 11]] = true := rfl
  have hr0_7 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 7 false = [[3, 10], [5, 6], [2, 6, 8], [4, 10, 11], [5, 8, 11]] := rfl
  have hn0_7 : isNormCNF [[3, 10], [5, 6], [2, 6, 8], [4, 10, 11], [5, 8, 11]] = true := rfl
  have hr1_7 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 7 true = [[2, 6, 8], [4, 10, 11], [5, 8, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 6, 8], [4, 10, 11], [5, 8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 8 false = [[2, 6], [5, 11], [3, 7, 10], [4, 10, 11], [5, 6, 7]] := rfl
  have hn0_8 : isNormCNF [[2, 6], [5, 11], [3, 7, 10], [4, 10, 11], [5, 6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 8 true = [[3, 7, 10], [4, 10, 11], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[3, 7, 10], [4, 10, 11], [5, 6, 7]] = true := rfl
  have hr0_10 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 10 false = [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] := rfl
  have hn0_10 : isNormCNF [[3, 7], [4, 11], [2, 6, 8], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr1_10 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 10 true = [[2, 6, 8], [5, 6, 7], [5, 8, 11]] := rfl
  have hn1_10 : isNormCNF [[2, 6, 8], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 11 false = [[4, 10], [5, 8], [2, 6, 8], [3, 7, 10], [5, 6, 7]] := rfl
  have hn0_11 : isNormCNF [[4, 10], [5, 8], [2, 6, 8], [3, 7, 10], [5, 6, 7]] = true := rfl
  have hr1_11 : restrictCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [5, 8, 11]] 11 true = [[2, 6, 8], [3, 7, 10], [5, 6, 7]] := rfl
  have hn1_11 : isNormCNF [[2, 6, 8], [3, 7, 10], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_523) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_527)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_575)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_529) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_533)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_578) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_578) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_578) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_578) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_578) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_575)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_577) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_578) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_583)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_528) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_575) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_583) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_585)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_528) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_575) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_583) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_320)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_528) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_575) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_583) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_534)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_528) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_528) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_575) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_528) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_528) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_583) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_528)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_575) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_575) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_583) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_575)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_587 : FcLB (evalCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [5, 6, 7], [1, 5, 8, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_586

theorem s_W4_spoke_p_588 : FcLB (evalCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_587

theorem s_W4_spoke_p_589 : FcLB (evalCNF [[7, 9], [5, 6, 7], [5, 8, 11], [6, 8, 9]]) 8 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_119 s_W4_spoke_p_72

theorem s_W4_spoke_p_590 : FcLB (evalCNF [[4, 11], [7, 9], [5, 6, 7], [5, 8, 11], [6, 8, 9]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_589

theorem s_W4_spoke_p_591 : FcLB (evalCNF [[4, 11], [3, 7, 9], [5, 6, 7], [5, 8, 11], [6, 8, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_590

theorem s_W4_spoke_p_592 : FcLB (evalCNF [[4, 11], [3, 7, 9], [5, 6, 7], [5, 8, 11], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_591

theorem s_W4_spoke_p_593 : FcLB (evalCNF [[4, 11], [3, 7, 9], [5, 8, 11], [6, 8, 9], [0, 5, 6, 7]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_591

theorem s_W4_spoke_p_594 : FcLB (evalCNF [[4, 11], [7, 9], [5, 6, 7], [5, 8, 11], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_590

theorem s_W4_spoke_p_595 : FcLB (evalCNF [[4, 11], [7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_594

theorem s_W4_spoke_p_596 : FcLB (evalCNF [[4, 11], [0, 5, 6], [2, 6, 8], [5, 8, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_559

theorem s_W4_spoke_p_597 : FcLB (evalCNF [[4, 11], [0, 5, 6], [5, 8, 11], [2, 6, 8, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_596

theorem s_W4_spoke_p_598 : FcLB (evalCNF [[4, 11], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_597

theorem s_W4_spoke_p_599 : FcLB (evalCNF [[6, 7], [6, 9], [3, 7, 9]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_70

theorem s_W4_spoke_p_600 : FcLB (evalCNF [[6, 7], [2, 6, 9], [3, 7, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_599

theorem s_W4_spoke_p_601 : FcLB (evalCNF [[0, 6, 7], [2, 6, 9], [3, 7, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_600

theorem s_W4_spoke_p_602 : FcLB (evalCNF [[0, 6, 7], [3, 7, 9], [2, 6, 8, 9]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_601

theorem s_W4_spoke_p_603 : FcLB (evalCNF [[3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_602

theorem s_W4_spoke_p_604 : FcLB (evalCNF [[11], [3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_603

theorem s_W4_spoke_p_605 : FcLB (evalCNF [[3, 7, 9], [5, 6, 7], [5, 8, 11], [6, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_589

theorem s_W4_spoke_p_606 : FcLB (evalCNF [[3, 7, 9], [5, 6, 7], [5, 8, 11], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_605

theorem s_W4_spoke_p_607 : FcLB (evalCNF [[3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_606

theorem s_W4_spoke_p_608 : FcLB (evalCNF [[4, 11], [6, 7], [8, 11], [3, 7, 9], [6, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_225

theorem s_W4_spoke_p_609 : FcLB (evalCNF [[4, 11], [6, 7], [8, 11], [3, 7, 9], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_608

theorem s_W4_spoke_p_610 : FcLB (evalCNF [[4, 11], [8, 11], [0, 6, 7], [3, 7, 9], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_609

theorem s_W4_spoke_p_611 : FcLB (evalCNF [[4, 11], [0, 5, 7], [2, 8, 9], [3, 7, 9], [5, 8, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_353

theorem s_W4_spoke_p_612 : FcLB (evalCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_416

theorem s_W4_spoke_p_613 : FcLB (evalCNF [[4, 11], [5, 11], [6, 9], [3, 7, 9], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_514

theorem s_W4_spoke_p_614 : FcLB (evalCNF [[4, 11], [5, 11], [2, 6, 9], [3, 7, 9], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_613

theorem s_W4_spoke_p_615 : FcLB (evalCNF [[4, 11], [5, 11], [2, 6, 9], [3, 7, 9], [0, 5, 6, 7]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_614

theorem s_W4_spoke_p_616 : FcLB (evalCNF [[3, 7], [4, 11], [2, 6, 8], [5, 8, 11], [0, 5, 6, 7]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_575

theorem s_W4_spoke_p_617 : FcLB (evalCNF [[5, 8], [3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_121

theorem s_W4_spoke_p_618 : FcLB (evalCNF [[4], [5, 8], [3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_617

theorem s_W4_spoke_p_619 : FcLB (evalCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]]) 13 :=
  have hn : isNormCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 0 false = [[4, 11], [3, 7, 9], [5, 6, 7], [5, 8, 11], [2, 6, 8, 9]] := rfl
  have hr1_0 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 0 true = [[4, 11], [3, 7, 9], [5, 8, 11], [2, 6, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[4, 11], [3, 7, 9], [5, 8, 11], [2, 6, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 2 false = [[4, 11], [3, 7, 9], [5, 8, 11], [6, 8, 9], [0, 5, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[4, 11], [3, 7, 9], [5, 8, 11], [6, 8, 9], [0, 5, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 2 true = [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 3 false = [[4, 11], [7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[4, 11], [7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 3 true = [[4, 11], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[4, 11], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 4 false = [[11], [3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[11], [3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 4 true = [[3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 5 false = [[4, 11], [8, 11], [0, 6, 7], [3, 7, 9], [2, 6, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[4, 11], [8, 11], [0, 6, 7], [3, 7, 9], [2, 6, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 5 true = [[4, 11], [3, 7, 9], [2, 6, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[4, 11], [3, 7, 9], [2, 6, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 6 false = [[4, 11], [0, 5, 7], [2, 8, 9], [3, 7, 9], [5, 8, 11]] := rfl
  have hn0_6 : isNormCNF [[4, 11], [0, 5, 7], [2, 8, 9], [3, 7, 9], [5, 8, 11]] = true := rfl
  have hr1_6 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 6 true = [[4, 11], [3, 7, 9], [5, 8, 11]] := rfl
  have hn1_6 : isNormCNF [[4, 11], [3, 7, 9], [5, 8, 11]] = true := rfl
  have hr0_7 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 7 false = [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [2, 6, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [2, 6, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 7 true = [[4, 11], [5, 8, 11], [2, 6, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[4, 11], [5, 8, 11], [2, 6, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 8 false = [[4, 11], [5, 11], [2, 6, 9], [3, 7, 9], [0, 5, 6, 7]] := rfl
  have hn0_8 : isNormCNF [[4, 11], [5, 11], [2, 6, 9], [3, 7, 9], [0, 5, 6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 8 true = [[4, 11], [3, 7, 9], [0, 5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 11], [3, 7, 9], [0, 5, 6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 9 false = [[3, 7], [4, 11], [2, 6, 8], [5, 8, 11], [0, 5, 6, 7]] := rfl
  have hn0_9 : isNormCNF [[3, 7], [4, 11], [2, 6, 8], [5, 8, 11], [0, 5, 6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 9 true = [[4, 11], [5, 8, 11], [0, 5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[4, 11], [5, 8, 11], [0, 5, 6, 7]] = true := rfl
  have hr0_11 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 11 false = [[4], [5, 8], [3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[4], [5, 8], [3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[4, 11], [3, 7, 9], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9]] 11 true = [[3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn1_11 : isNormCNF [[3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_618) (fg_km3 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_592)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_618) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_593)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_595) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_598)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_604) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_618) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_607) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W4_spoke_p_607)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_618) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_610)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_618) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_611)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_618) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_612)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_618) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_615)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_618) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_616)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_620 : FcLB (evalCNF [[4, 11], [3, 7, 9], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_619

theorem s_W4_spoke_p_621 : FcLB (evalCNF [[5, 8], [5, 6, 7], [6, 8, 9], [7, 9, 10]]) 8 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_119 s_W4_spoke_p_85

theorem s_W4_spoke_p_622 : FcLB (evalCNF [[4, 10], [5, 8], [5, 6, 7], [6, 8, 9], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_621

theorem s_W4_spoke_p_623 : FcLB (evalCNF [[4, 10], [5, 8], [5, 6, 7], [7, 9, 10], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_622

theorem s_W4_spoke_p_624 : FcLB (evalCNF [[4, 10], [1, 5, 8], [5, 6, 7], [7, 9, 10], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_623

theorem s_W4_spoke_p_625 : FcLB (evalCNF [[4, 10], [5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_623

theorem s_W4_spoke_p_626 : FcLB (evalCNF [[4, 10], [0, 6, 7], [2, 6, 9], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_441

theorem s_W4_spoke_p_627 : FcLB (evalCNF [[4, 10], [0, 6, 7], [7, 9, 10], [2, 6, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_626

theorem s_W4_spoke_p_628 : FcLB (evalCNF [[4, 10], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_627

theorem s_W4_spoke_p_629 : FcLB (evalCNF [[4, 10], [1, 5, 8], [5, 6, 7], [6, 8, 9], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_622

theorem s_W4_spoke_p_630 : FcLB (evalCNF [[4, 10], [1, 5, 8], [6, 8, 9], [7, 9, 10], [0, 5, 6, 7]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_629

theorem s_W4_spoke_p_631 : FcLB (evalCNF [[5, 6], [5, 8], [2, 6, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_80

theorem s_W4_spoke_p_632 : FcLB (evalCNF [[5, 6], [1, 5, 8], [2, 6, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_631

theorem s_W4_spoke_p_633 : FcLB (evalCNF [[0, 5, 6], [1, 5, 8], [2, 6, 8]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_632

theorem s_W4_spoke_p_634 : FcLB (evalCNF [[0, 5, 6], [1, 5, 8], [2, 6, 8, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_633

theorem s_W4_spoke_p_635 : FcLB (evalCNF [[1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_634

theorem s_W4_spoke_p_636 : FcLB (evalCNF [[10], [1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_635

theorem s_W4_spoke_p_637 : FcLB (evalCNF [[5, 8], [5, 6, 7], [7, 9, 10], [2, 6, 8, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_621

theorem s_W4_spoke_p_638 : FcLB (evalCNF [[1, 5, 8], [5, 6, 7], [7, 9, 10], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_637

theorem s_W4_spoke_p_639 : FcLB (evalCNF [[1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_638

theorem s_W4_spoke_p_640 : FcLB (evalCNF [[1, 8], [4, 10], [0, 6, 7], [7, 9, 10], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_219

theorem s_W4_spoke_p_641 : FcLB (evalCNF [[4, 10], [5, 7], [1, 5, 8], [2, 8, 9], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_298

theorem s_W4_spoke_p_642 : FcLB (evalCNF [[4, 10], [0, 5, 7], [1, 5, 8], [2, 8, 9], [7, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_641

theorem s_W4_spoke_p_643 : FcLB (evalCNF [[4, 10], [5, 6], [5, 8], [9, 10], [2, 6, 8, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_423

theorem s_W4_spoke_p_644 : FcLB (evalCNF [[4, 10], [5, 6], [9, 10], [1, 5, 8], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_643

theorem s_W4_spoke_p_645 : FcLB (evalCNF [[4, 10], [9, 10], [0, 5, 6], [1, 5, 8], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_644

theorem s_W4_spoke_p_646 : FcLB (evalCNF [[1, 5], [4, 10], [2, 6, 9], [7, 9, 10], [0, 5, 6, 7]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_487

theorem s_W4_spoke_p_647 : FcLB (evalCNF [[4, 10], [5, 8], [7, 10], [2, 6, 8], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_581

theorem s_W4_spoke_p_648 : FcLB (evalCNF [[4, 10], [7, 10], [1, 5, 8], [2, 6, 8], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_647

theorem s_W4_spoke_p_649 : FcLB (evalCNF [[4, 10], [7, 10], [1, 5, 8], [2, 6, 8], [0, 5, 6, 7]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_648

theorem s_W4_spoke_p_650 : FcLB (evalCNF [[7, 9], [1, 5, 8], [5, 6, 7], [6, 8, 9]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_119 s_W4_spoke_p_72

theorem s_W4_spoke_p_651 : FcLB (evalCNF [[7, 9], [1, 5, 8], [5, 6, 7], [2, 6, 8, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_650

theorem s_W4_spoke_p_652 : FcLB (evalCNF [[7, 9], [1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_651

theorem s_W4_spoke_p_653 : FcLB (evalCNF [[4], [7, 9], [1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_652

theorem s_W4_spoke_p_654 : FcLB (evalCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]]) 13 :=
  have hn : isNormCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 0 false = [[4, 10], [1, 5, 8], [5, 6, 7], [7, 9, 10], [2, 6, 8, 9]] := rfl
  have hr1_0 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 0 true = [[4, 10], [1, 5, 8], [7, 9, 10], [2, 6, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[4, 10], [1, 5, 8], [7, 9, 10], [2, 6, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 1 false = [[4, 10], [5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn0_1 : isNormCNF [[4, 10], [5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 1 true = [[4, 10], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[4, 10], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 2 false = [[4, 10], [1, 5, 8], [6, 8, 9], [7, 9, 10], [0, 5, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[4, 10], [1, 5, 8], [6, 8, 9], [7, 9, 10], [0, 5, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 2 true = [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 4 false = [[10], [1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[10], [1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 4 true = [[1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 5 false = [[1, 8], [4, 10], [0, 6, 7], [7, 9, 10], [2, 6, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[1, 8], [4, 10], [0, 6, 7], [7, 9, 10], [2, 6, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 5 true = [[4, 10], [7, 9, 10], [2, 6, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[4, 10], [7, 9, 10], [2, 6, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 6 false = [[4, 10], [0, 5, 7], [1, 5, 8], [2, 8, 9], [7, 9, 10]] := rfl
  have hn0_6 : isNormCNF [[4, 10], [0, 5, 7], [1, 5, 8], [2, 8, 9], [7, 9, 10]] = true := rfl
  have hr1_6 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 6 true = [[4, 10], [1, 5, 8], [7, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[4, 10], [1, 5, 8], [7, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 7 false = [[4, 10], [9, 10], [0, 5, 6], [1, 5, 8], [2, 6, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[4, 10], [9, 10], [0, 5, 6], [1, 5, 8], [2, 6, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 7 true = [[4, 10], [1, 5, 8], [2, 6, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[4, 10], [1, 5, 8], [2, 6, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 8 false = [[1, 5], [4, 10], [2, 6, 9], [7, 9, 10], [0, 5, 6, 7]] := rfl
  have hn0_8 : isNormCNF [[1, 5], [4, 10], [2, 6, 9], [7, 9, 10], [0, 5, 6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 8 true = [[4, 10], [7, 9, 10], [0, 5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 10], [7, 9, 10], [0, 5, 6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 9 false = [[4, 10], [7, 10], [1, 5, 8], [2, 6, 8], [0, 5, 6, 7]] := rfl
  have hn0_9 : isNormCNF [[4, 10], [7, 10], [1, 5, 8], [2, 6, 8], [0, 5, 6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 9 true = [[4, 10], [1, 5, 8], [0, 5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[4, 10], [1, 5, 8], [0, 5, 6, 7]] = true := rfl
  have hr0_10 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 10 false = [[4], [7, 9], [1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[4], [7, 9], [1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[4, 10], [1, 5, 8], [7, 9, 10], [0, 5, 6, 7], [2, 6, 8, 9]] 10 true = [[1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9]] := rfl
  have hn1_10 : isNormCNF [[1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_649) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_653) (fg_km3 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_624)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_625) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_628)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_649) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_653) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_630)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_636) (fg_km4 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_653) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_639) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W4_spoke_p_639)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_649) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_653) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_640)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_649) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_653) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_642)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_649) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_653) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_645)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_649) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_653) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_646)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_649) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_649) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_653) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_649)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_655 : FcLB (evalCNF [[4, 10], [1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9], [3, 7, 9, 10]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_654

theorem s_W4_spoke_p_656 : FcLB (evalCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]]) 16 :=
  have hn : isNormCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] = true := rfl
  have hr0_0 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 0 false = [[4, 10, 11], [5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] := rfl
  have hr1_0 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 0 true = [[4, 10, 11], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] := rfl
  have hn1_0 : isNormCNF [[4, 10, 11], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] = true := rfl
  have hr0_1 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 1 false = [[4, 10, 11], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9], [3, 7, 9, 10]] := rfl
  have hn0_1 : isNormCNF [[4, 10, 11], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9], [3, 7, 9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 1 true = [[4, 10, 11], [0, 5, 6, 7], [2, 6, 8, 9], [3, 7, 9, 10]] := rfl
  have hn1_1 : isNormCNF [[4, 10, 11], [0, 5, 6, 7], [2, 6, 8, 9], [3, 7, 9, 10]] = true := rfl
  have hr0_2 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 2 false = [[4, 10, 11], [6, 8, 9], [0, 5, 6, 7], [1, 5, 8, 11], [3, 7, 9, 10]] := rfl
  have hn0_2 : isNormCNF [[4, 10, 11], [6, 8, 9], [0, 5, 6, 7], [1, 5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr1_2 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 2 true = [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [3, 7, 9, 10]] := rfl
  have hn1_2 : isNormCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr0_3 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 3 false = [[4, 10, 11], [7, 9, 10], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[4, 10, 11], [7, 9, 10], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 3 true = [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 4 false = [[10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 4 true = [[0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 5 false = [[0, 6, 7], [1, 8, 11], [4, 10, 11], [2, 6, 8, 9], [3, 7, 9, 10]] := rfl
  have hn0_5 : isNormCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [2, 6, 8, 9], [3, 7, 9, 10]] = true := rfl
  have hr1_5 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 5 true = [[4, 10, 11], [2, 6, 8, 9], [3, 7, 9, 10]] := rfl
  have hn1_5 : isNormCNF [[4, 10, 11], [2, 6, 8, 9], [3, 7, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 6 false = [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] := rfl
  have hn0_6 : isNormCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr1_6 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 6 true = [[4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 7 false = [[0, 5, 6], [3, 9, 10], [4, 10, 11], [1, 5, 8, 11], [2, 6, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [1, 5, 8, 11], [2, 6, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 7 true = [[4, 10, 11], [1, 5, 8, 11], [2, 6, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[4, 10, 11], [1, 5, 8, 11], [2, 6, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 8 false = [[1, 5, 11], [2, 6, 9], [4, 10, 11], [0, 5, 6, 7], [3, 7, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[1, 5, 11], [2, 6, 9], [4, 10, 11], [0, 5, 6, 7], [3, 7, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 8 true = [[4, 10, 11], [0, 5, 6, 7], [3, 7, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[4, 10, 11], [0, 5, 6, 7], [3, 7, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 9 false = [[2, 6, 8], [3, 7, 10], [4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11]] := rfl
  have hn0_9 : isNormCNF [[2, 6, 8], [3, 7, 10], [4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11]] = true := rfl
  have hr1_9 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 9 true = [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11]] := rfl
  have hn1_9 : isNormCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11]] = true := rfl
  have hr0_10 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 10 false = [[4, 11], [3, 7, 9], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[4, 11], [3, 7, 9], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 10 true = [[0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]] = true := rfl
  have hr0_11 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 11 false = [[4, 10], [1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9], [3, 7, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[4, 10], [1, 5, 8], [0, 5, 6, 7], [2, 6, 8, 9], [3, 7, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[4, 10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]] 11 true = [[0, 5, 6, 7], [2, 6, 8, 9], [3, 7, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6, 7], [2, 6, 8, 9], [3, 7, 9, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km3 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655) (fg_km3 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_94)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km3 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km3 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_95) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_97)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_100)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_104) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_125) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_233)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_368)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_431)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_521)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_588)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_655) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_620)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end FcKernel.Certs
