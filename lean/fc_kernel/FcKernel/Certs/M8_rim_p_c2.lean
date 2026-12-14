import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1

namespace FcKernel.Certs

theorem s_M8_rim_p_500 : FcLB (evalCNF [[8, 16], [9, 10], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_501 : FcLB (evalCNF [[8, 16], [12, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_502 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_92

theorem s_M8_rim_p_503 : FcLB (evalCNF [[8], [9, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_502

theorem s_M8_rim_p_504 : FcLB (evalCNF [[8, 16], [9, 10]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_503

theorem s_M8_rim_p_505 : FcLB (evalCNF [[17], [8, 16], [9, 10]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_504

theorem s_M8_rim_p_506 : FcLB (evalCNF [[8], [12, 17]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_476

theorem s_M8_rim_p_507 : FcLB (evalCNF [[8, 16], [12, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_506

theorem s_M8_rim_p_508 : FcLB (evalCNF [[9], [8, 16], [12, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_507

theorem s_M8_rim_p_509 : FcLB (evalCNF [[9], [8, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_480

theorem s_M8_rim_p_510 : FcLB (evalCNF [[9], [17], [8, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_509

theorem s_M8_rim_p_511 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_500 s_M8_rim_p_501 s_M8_rim_p_505 s_M8_rim_p_508 s_M8_rim_p_510

theorem s_M8_rim_p_512 : FcLB (evalCNF [[8, 16], [12, 16], [12, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_513 : FcLB (evalCNF [[10], [8, 16], [12, 16], [12, 17], [8, 9, 17]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_512

theorem s_M8_rim_p_514 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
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
  have hr1_16 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 16 true = [[9, 10], [10, 11], [12, 17], [8, 9, 17]] := rfl
  have hr0_17 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 17 false = [[12], [8, 9], [8, 16], [9, 10], [10, 11]] := rfl
  have hn0_17 : isNormCNF [[12], [8, 9], [8, 16], [9, 10], [10, 11]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 17 true = [[8, 16], [9, 10], [10, 11], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [9, 10], [10, 11], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_471) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_495) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_471) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_488) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_495) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_495) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_488) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_488)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_497) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_497) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_513) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_511) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_471) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_471)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_497) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_471) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_471)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_471) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_471)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_497) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_497) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_515 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_516 : FcLB (evalCNF [[11], [8, 16], [8, 17], [12, 17]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_515

theorem s_M8_rim_p_517 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [12, 17], [11, 12, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_516 s_M8_rim_p_494

theorem s_M8_rim_p_518 : FcLB (evalCNF [[10, 11], [12, 17], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_519 : FcLB (evalCNF [[10, 11], [12, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_486

theorem s_M8_rim_p_520 : FcLB (evalCNF [[16], [10, 11], [12, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_519

theorem s_M8_rim_p_521 : FcLB (evalCNF [[12], [8, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_480

theorem s_M8_rim_p_522 : FcLB (evalCNF [[8, 16], [12, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_521

theorem s_M8_rim_p_523 : FcLB (evalCNF [[11], [8, 16], [12, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_522

theorem s_M8_rim_p_524 : FcLB (evalCNF [[11], [16], [12, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_477

theorem s_M8_rim_p_525 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_518 s_M8_rim_p_470 s_M8_rim_p_520 s_M8_rim_p_523 s_M8_rim_p_524

theorem s_M8_rim_p_526 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_517 s_M8_rim_p_525

theorem s_M8_rim_p_527 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [8, 9, 17], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_514 s_M8_rim_p_526

theorem s_M8_rim_p_528 : FcLB (evalCNF [[8, 16], [10, 11], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_527

theorem s_M8_rim_p_529 : FcLB (evalCNF [[8, 16], [10, 11], [7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_467 s_M8_rim_p_528

theorem s_M8_rim_p_530 : FcLB (evalCNF [[8, 16], [10, 11], [7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]]) 15 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_529

theorem s_M8_rim_p_531 : FcLB (evalCNF [[8, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 16 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_530

theorem s_M8_rim_p_532 : FcLB (evalCNF [[0, 15], [8, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 17 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_531

theorem s_M8_rim_p_533 : FcLB (evalCNF [[10, 11], [10, 18], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_534 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_535 : FcLB (evalCNF [[10, 18], [12, 13], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_536 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_537 : FcLB (evalCNF [[11, 12], [12, 13], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_538 : FcLB (evalCNF [[12], [18], [10, 11]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_486

theorem s_M8_rim_p_539 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_484

theorem s_M8_rim_p_540 : FcLB (evalCNF [[10], [11, 12]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_539

theorem s_M8_rim_p_541 : FcLB (evalCNF [[10], [13], [11, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_540

theorem s_M8_rim_p_542 : FcLB (evalCNF [[10], [12], [13, 18]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_73

theorem s_M8_rim_p_543 : FcLB (evalCNF [[10, 18]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_71

theorem s_M8_rim_p_544 : FcLB (evalCNF [[13], [10, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_543

theorem s_M8_rim_p_545 : FcLB (evalCNF [[11], [13], [10, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_544

theorem s_M8_rim_p_546 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]]) 7 :=
  have hn : isNormCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 10 false = [[11], [18], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [18], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 10 true = [[11, 12], [12, 13], [13, 18]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [13, 18]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 11 false = [[10], [12], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 11 true = [[10, 18], [12, 13], [13, 18]] := rfl
  have hn1_11 : isNormCNF [[10, 18], [12, 13], [13, 18]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 12 false = [[11], [13], [10, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 12 true = [[10, 11], [10, 18], [13, 18]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [10, 18], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 13 false = [[12], [18], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 13 true = [[10, 11], [10, 18], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 18], [11, 12]] = true := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 18 false = [[10], [13], [11, 12]] := rfl
  have hn0_18 : isNormCNF [[10], [13], [11, 12]] = true := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 18 true = [[10, 11], [11, 12], [12, 13]] := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_542 rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_535)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_545 rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_538 rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_541 rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_542 rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_535)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_542 rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_535)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_541 rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_538 rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_541 rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_541 rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_547 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [13, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_546

theorem s_M8_rim_p_548 : FcLB (evalCNF [[10, 18], [11, 12], [13, 18], [10, 11, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_547

theorem s_M8_rim_p_549 : FcLB (evalCNF [[0, 15], [10, 18], [11, 12], [13, 18], [10, 11, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_548

theorem s_M8_rim_p_550 : FcLB (evalCNF [[0, 15], [8, 17], [10, 18], [11, 12], [13, 18], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_549

theorem s_M8_rim_p_551 : FcLB (evalCNF [[0, 15], [11, 12], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_552 : FcLB (evalCNF [[0, 15], [10, 18], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_553 : FcLB (evalCNF [[15], [11, 12]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_539

theorem s_M8_rim_p_554 : FcLB (evalCNF [[0, 15], [11, 12]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_553

theorem s_M8_rim_p_555 : FcLB (evalCNF [[10], [0, 15], [11, 12]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_554

theorem s_M8_rim_p_556 : FcLB (evalCNF [[15], [10, 18]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_543

theorem s_M8_rim_p_557 : FcLB (evalCNF [[0, 15], [10, 18]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_556

theorem s_M8_rim_p_558 : FcLB (evalCNF [[11], [0, 15], [10, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_557

theorem s_M8_rim_p_559 : FcLB (evalCNF [[0, 15]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_298

theorem s_M8_rim_p_560 : FcLB (evalCNF [[11], [0, 15]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_559

theorem s_M8_rim_p_561 : FcLB (evalCNF [[10], [11], [0, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_560

theorem s_M8_rim_p_562 : FcLB (evalCNF [[0, 15], [10, 18], [11, 12], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_551 s_M8_rim_p_552 s_M8_rim_p_555 s_M8_rim_p_558 s_M8_rim_p_561

theorem s_M8_rim_p_563 : FcLB (evalCNF [[17], [0, 15], [10, 18], [11, 12], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_562

theorem s_M8_rim_p_564 : FcLB (evalCNF [[0, 15], [10, 18], [11, 12], [12, 17], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_562

theorem s_M8_rim_p_565 : FcLB (evalCNF [[0, 15], [8, 17], [10, 18], [11, 12], [12, 17], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_563 s_M8_rim_p_564

theorem s_M8_rim_p_566 : FcLB (evalCNF [[0, 15], [8, 17], [10, 18], [11, 12], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_565

theorem s_M8_rim_p_567 : FcLB (evalCNF [[0, 15], [8, 17], [10, 18], [11, 12], [7, 13, 18], [10, 11, 15], [12, 13, 17]]) 13 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_550 s_M8_rim_p_566

theorem s_M8_rim_p_568 : FcLB (evalCNF [[0, 15], [8, 17], [10, 18], [11, 12], [7, 13, 18], [10, 11, 15], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_567

theorem s_M8_rim_p_569 : FcLB (evalCNF [[0, 15], [8, 17], [10, 18], [7, 13, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 15 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_568

theorem s_M8_rim_p_570 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_571 : FcLB (evalCNF [[10, 11], [11, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_572 : FcLB (evalCNF [[9, 10], [9, 17], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_573 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_574 : FcLB (evalCNF [[9, 17], [11, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_575 : FcLB (evalCNF [[9], [12], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_486

theorem s_M8_rim_p_576 : FcLB (evalCNF [[10], [17], [11, 12]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_540

theorem s_M8_rim_p_577 : FcLB (evalCNF [[10], [12], [9, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_94

theorem s_M8_rim_p_578 : FcLB (evalCNF [[17], [9, 10]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_502

theorem s_M8_rim_p_579 : FcLB (evalCNF [[11], [17], [9, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_578

theorem s_M8_rim_p_580 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 9 false = [[10], [17], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [17], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 9 true = [[10, 11], [11, 12], [12, 17]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 10 false = [[9], [11], [12, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 10 true = [[9, 17], [11, 12], [12, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [11, 12], [12, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 11 false = [[10], [12], [9, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 11 true = [[9, 10], [9, 17], [12, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [9, 17], [12, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 12 false = [[11], [17], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [17], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 12 true = [[9, 10], [9, 17], [10, 11]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 17], [10, 11]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 17 false = [[9], [12], [10, 11]] := rfl
  have hn0_17 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 17 true = [[9, 10], [10, 11], [11, 12]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_576 rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_574) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_571)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_576 rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_571)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_576 rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_571)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_576 rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_571)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_577 rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_574) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_579 rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_574) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_575 rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_574) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_577 rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_577 rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_572)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_575 rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_581 : FcLB (evalCNF [[9, 10], [9, 17], [11, 12], [12, 17], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_580

theorem s_M8_rim_p_582 : FcLB (evalCNF [[9, 10], [9, 17], [11, 12], [10, 11, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_581

theorem s_M8_rim_p_583 : FcLB (evalCNF [[0, 15], [9, 10], [9, 17], [11, 12], [10, 11, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_582

theorem s_M8_rim_p_584 : FcLB (evalCNF [[0, 15], [7, 13], [9, 10], [9, 17], [11, 12], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_583

theorem s_M8_rim_p_585 : FcLB (evalCNF [[0, 15], [9, 10], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_586 : FcLB (evalCNF [[15], [9, 10]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_502

theorem s_M8_rim_p_587 : FcLB (evalCNF [[0, 15], [9, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_586

theorem s_M8_rim_p_588 : FcLB (evalCNF [[11], [0, 15], [9, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_587

theorem s_M8_rim_p_589 : FcLB (evalCNF [[0, 15], [9, 10], [11, 12], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_551 s_M8_rim_p_585 s_M8_rim_p_555 s_M8_rim_p_588 s_M8_rim_p_561

theorem s_M8_rim_p_590 : FcLB (evalCNF [[13], [0, 15], [9, 10], [11, 12], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_589

theorem s_M8_rim_p_591 : FcLB (evalCNF [[0, 15], [9, 10], [11, 12], [12, 13], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_589

theorem s_M8_rim_p_592 : FcLB (evalCNF [[0, 15], [7, 13], [9, 10], [11, 12], [12, 13], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_590 s_M8_rim_p_591

theorem s_M8_rim_p_593 : FcLB (evalCNF [[0, 15], [7, 13], [9, 10], [11, 12], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_592

theorem s_M8_rim_p_594 : FcLB (evalCNF [[0, 15], [7, 13], [9, 10], [11, 12], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 13 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_584 s_M8_rim_p_593

theorem s_M8_rim_p_595 : FcLB (evalCNF [[0, 15], [7, 13], [9, 10], [11, 12], [8, 9, 17], [10, 11, 15], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_594

theorem s_M8_rim_p_596 : FcLB (evalCNF [[0, 15], [7, 13], [9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 15 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_595

theorem s_M8_rim_p_597 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [9, 10, 18]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_598 : FcLB (evalCNF [[9, 17], [13, 17], [13, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_599 : FcLB (evalCNF [[9, 17], [13, 18], [9, 10, 18], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_598 s_M8_rim_p_83

theorem s_M8_rim_p_600 : FcLB (evalCNF [[10, 11], [11, 12], [13, 18], [9, 10, 18]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_601 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [12, 13, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_602 : FcLB (evalCNF [[9, 17], [10, 11], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_603 : FcLB (evalCNF [[10, 11], [13, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_604 : FcLB (evalCNF [[9, 17], [10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_94

theorem s_M8_rim_p_605 : FcLB (evalCNF [[18], [9, 17], [10, 11]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_604

theorem s_M8_rim_p_606 : FcLB (evalCNF [[10], [13, 18]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_88

theorem s_M8_rim_p_607 : FcLB (evalCNF [[10, 11], [13, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_606

theorem s_M8_rim_p_608 : FcLB (evalCNF [[9], [10, 11], [13, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_607

theorem s_M8_rim_p_609 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_61

theorem s_M8_rim_p_610 : FcLB (evalCNF [[9], [10, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_609

theorem s_M8_rim_p_611 : FcLB (evalCNF [[9], [18], [10, 11]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_610

theorem s_M8_rim_p_612 : FcLB (evalCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_602 s_M8_rim_p_603 s_M8_rim_p_605 s_M8_rim_p_608 s_M8_rim_p_611

theorem s_M8_rim_p_613 : FcLB (evalCNF [[10, 11], [11, 12], [13, 18], [12, 13, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_614 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_615 : FcLB (evalCNF [[9], [10, 11], [11, 12], [12, 13], [13, 18]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_614

theorem s_M8_rim_p_616 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_617 : FcLB (evalCNF [[18], [9, 17], [10, 11], [11, 12], [12, 17]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_616

theorem s_M8_rim_p_618 : FcLB (evalCNF [[11], [9, 17], [13, 17], [13, 18], [9, 10, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_80

theorem s_M8_rim_p_619 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_620 : FcLB (evalCNF [[17], [10, 11], [10, 18], [11, 12], [13, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_619

theorem s_M8_rim_p_621 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_622 : FcLB (evalCNF [[13], [9, 10], [9, 17], [10, 11], [11, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_621

theorem s_M8_rim_p_623 : FcLB (evalCNF [[11, 12], [13, 18], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_624 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_182

theorem s_M8_rim_p_625 : FcLB (evalCNF [[13], [11, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_624

theorem s_M8_rim_p_626 : FcLB (evalCNF [[11, 12], [13, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_625

theorem s_M8_rim_p_627 : FcLB (evalCNF [[17], [11, 12], [13, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_626

theorem s_M8_rim_p_628 : FcLB (evalCNF [[9, 17], [11, 12], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_623 s_M8_rim_p_200 s_M8_rim_p_627 s_M8_rim_p_206 s_M8_rim_p_208

theorem s_M8_rim_p_629 : FcLB (evalCNF [[11], [9, 17], [9, 18], [13, 18], [12, 13, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_197

theorem s_M8_rim_p_630 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  have hn : isNormCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 9 false = [[17], [10, 11], [10, 18], [11, 12], [13, 18]] := rfl
  have hn0_9 : isNormCNF [[17], [10, 11], [10, 18], [11, 12], [13, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 9 true = [[10, 11], [11, 12], [13, 18], [12, 13, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [13, 18], [12, 13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 10 false = [[11], [9, 17], [9, 18], [13, 18], [12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [9, 17], [9, 18], [13, 18], [12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 10 true = [[9, 17], [11, 12], [13, 18], [12, 13, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [11, 12], [13, 18], [12, 13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 11 false = [[10], [12], [9, 17], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 17], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 11 true = [[9, 17], [13, 18], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 17], [13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 12 false = [[11], [9, 17], [13, 17], [13, 18], [9, 10, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [9, 17], [13, 17], [13, 18], [9, 10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 12 true = [[9, 17], [10, 11], [13, 18], [9, 10, 18]] := rfl
  have hn1_12 : isNormCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18]] = true := rfl
  have hr0_13 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 13 false = [[18], [9, 17], [10, 11], [11, 12], [12, 17]] := rfl
  have hn0_13 : isNormCNF [[18], [9, 17], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr1_13 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 13 true = [[9, 17], [10, 11], [11, 12], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[9, 17], [10, 11], [11, 12], [9, 10, 18]] = true := rfl
  have hr0_17 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 17 false = [[9], [10, 11], [11, 12], [12, 13], [13, 18]] := rfl
  have hn0_17 : isNormCNF [[9], [10, 11], [11, 12], [12, 13], [13, 18]] = true := rfl
  have hr1_17 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 17 true = [[10, 11], [11, 12], [13, 18], [9, 10, 18]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [11, 12], [13, 18], [9, 10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 18 false = [[13], [9, 10], [9, 17], [10, 11], [11, 12]] := rfl
  have hr1_18 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 18 true = [[9, 17], [10, 11], [11, 12], [12, 13, 17]] := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_620) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_620) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_620) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_599) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_620) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_620) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_629) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_599) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_628) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_599)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_618) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_612) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_618) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_612)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_618) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_612) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_599) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_599)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_599) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_599)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_599) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_599)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_631 : FcLB (evalCNF [[11, 12], [12, 13], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_632 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]]) 7 :=
  have hn : isNormCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 10 false = [[11], [18], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [18], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 10 true = [[11, 12], [12, 13], [13, 18]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [13, 18]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 11 false = [[10], [12], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 11 true = [[10, 18], [12, 13], [13, 18]] := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 12 false = [[11], [13], [10, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 12 true = [[10, 11], [10, 18], [13, 18]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [10, 18], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 13 false = [[12], [18], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 13 true = [[10, 11], [10, 18], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 18], [11, 12]] = true := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 18 false = [[10], [13], [11, 12]] := rfl
  have hn0_18 : isNormCNF [[10], [13], [11, 12]] = true := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 18 true = [[10, 11], [11, 12], [12, 13]] := rfl
  have hn1_18 : isNormCNF [[10, 11], [11, 12], [12, 13]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_542 rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_535)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_545 rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_538 rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_541 rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_542 rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_535)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_542 rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_535)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_542 rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_535)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_545 rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_533)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_541 rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_541 rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_633 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_632

theorem s_M8_rim_p_634 : FcLB (evalCNF [[10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_633

theorem s_M8_rim_p_635 : FcLB (evalCNF [[10, 11], [11, 12], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_630 s_M8_rim_p_634

theorem s_M8_rim_p_636 : FcLB (evalCNF [[10, 11], [11, 12], [13, 18], [8, 9, 17], [9, 10, 18], [6, 12, 13, 17]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_635

theorem s_M8_rim_p_637 : FcLB (evalCNF [[10, 11], [11, 12], [7, 13, 18], [8, 9, 17], [9, 10, 18], [6, 12, 13, 17]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_636

theorem s_M8_rim_p_638 : FcLB (evalCNF [[10, 11], [7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_637

theorem s_M8_rim_p_639 : FcLB (evalCNF [[0], [10, 11], [7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]]) 15 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_638

theorem s_M8_rim_p_640 : FcLB (evalCNF [[7, 18], [9, 17], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_641 : FcLB (evalCNF [[7, 18], [10, 15], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_642 : FcLB (evalCNF [[18], [9, 17]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_93

theorem s_M8_rim_p_643 : FcLB (evalCNF [[7, 18], [9, 17]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_642

theorem s_M8_rim_p_644 : FcLB (evalCNF [[10], [7, 18], [9, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_643

theorem s_M8_rim_p_645 : FcLB (evalCNF [[18], [10, 15]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_299

theorem s_M8_rim_p_646 : FcLB (evalCNF [[7, 18], [10, 15]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_645

theorem s_M8_rim_p_647 : FcLB (evalCNF [[9], [7, 18], [10, 15]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_646

theorem s_M8_rim_p_648 : FcLB (evalCNF [[7, 18]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_71

theorem s_M8_rim_p_649 : FcLB (evalCNF [[9], [7, 18]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_648

theorem s_M8_rim_p_650 : FcLB (evalCNF [[9], [10], [7, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_649

theorem s_M8_rim_p_651 : FcLB (evalCNF [[7, 18], [9, 17], [10, 15], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_640 s_M8_rim_p_641 s_M8_rim_p_644 s_M8_rim_p_647 s_M8_rim_p_650

theorem s_M8_rim_p_652 : FcLB (evalCNF [[12], [7, 18], [9, 17], [10, 15], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_651

theorem s_M8_rim_p_653 : FcLB (evalCNF [[7, 18], [9, 17], [10, 15], [12, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_651

theorem s_M8_rim_p_654 : FcLB (evalCNF [[7, 18], [9, 17], [10, 15], [12, 16], [12, 17], [9, 10, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_652 s_M8_rim_p_653

theorem s_M8_rim_p_655 : FcLB (evalCNF [[7, 18], [10, 15], [12, 16], [12, 17], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_654

theorem s_M8_rim_p_656 : FcLB (evalCNF [[12], [8, 9], [10, 15], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_403

theorem s_M8_rim_p_657 : FcLB (evalCNF [[8, 9], [10, 15], [12, 13], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_403

theorem s_M8_rim_p_658 : FcLB (evalCNF [[8, 9], [10, 15], [12, 13], [12, 16], [13, 18], [9, 10, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_656 s_M8_rim_p_657

theorem s_M8_rim_p_659 : FcLB (evalCNF [[8, 9], [10, 15], [12, 13], [12, 16], [7, 13, 18], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_658

theorem s_M8_rim_p_660 : FcLB (evalCNF [[8, 17], [10, 15], [10, 18], [12, 16], [7, 13, 18], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_353

theorem s_M8_rim_p_661 : FcLB (evalCNF [[7, 13], [12, 16], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_662 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_M8_rim_p_663 : FcLB (evalCNF [[7, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_662

theorem s_M8_rim_p_664 : FcLB (evalCNF [[12], [7, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_663

theorem s_M8_rim_p_665 : FcLB (evalCNF [[7, 13], [12, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_664

theorem s_M8_rim_p_666 : FcLB (evalCNF [[17], [7, 13], [12, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_665

theorem s_M8_rim_p_667 : FcLB (evalCNF [[7, 13], [9, 17], [12, 16], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_326 s_M8_rim_p_661 s_M8_rim_p_329 s_M8_rim_p_666 s_M8_rim_p_334

theorem s_M8_rim_p_668 : FcLB (evalCNF [[10], [7, 13], [9, 17], [12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_667

theorem s_M8_rim_p_669 : FcLB (evalCNF [[7, 13], [9, 10], [9, 17], [12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_667

theorem s_M8_rim_p_670 : FcLB (evalCNF [[7, 13], [9, 10], [9, 17], [10, 15], [12, 16], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_668 s_M8_rim_p_669

theorem s_M8_rim_p_671 : FcLB (evalCNF [[7, 13], [9, 10], [10, 15], [12, 16], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_670

theorem s_M8_rim_p_672 : FcLB (evalCNF [[8, 17]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_66

theorem s_M8_rim_p_673 : FcLB (evalCNF [[12], [8, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_672

theorem s_M8_rim_p_674 : FcLB (evalCNF [[8, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_673

theorem s_M8_rim_p_675 : FcLB (evalCNF [[13], [8, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_674

theorem s_M8_rim_p_676 : FcLB (evalCNF [[7, 13], [8, 17], [12, 16], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_341 s_M8_rim_p_661 s_M8_rim_p_675 s_M8_rim_p_666 s_M8_rim_p_334

theorem s_M8_rim_p_677 : FcLB (evalCNF [[8, 17], [12, 16], [7, 13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_676

theorem s_M8_rim_p_678 : FcLB (evalCNF [[12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_677

theorem s_M8_rim_p_679 : FcLB (evalCNF [[9, 18], [13, 17], [13, 18], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_680 : FcLB (evalCNF [[9, 18], [13, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_681 : FcLB (evalCNF [[9, 18], [13, 17], [7, 13, 18], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_679 s_M8_rim_p_680

theorem s_M8_rim_p_682 : FcLB (evalCNF [[9, 18], [7, 13, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_681

theorem s_M8_rim_p_683 : FcLB (evalCNF [[9, 18], [12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_682

theorem s_M8_rim_p_684 : FcLB (evalCNF [[15], [9, 18], [12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_683

theorem s_M8_rim_p_685 : FcLB (evalCNF [[10, 15], [12, 16], [7, 13, 18], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_128

theorem s_M8_rim_p_686 : FcLB (evalCNF [[9, 17], [12, 16], [7, 13, 18], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_210

theorem s_M8_rim_p_687 : FcLB (evalCNF [[12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_686

theorem s_M8_rim_p_688 : FcLB (evalCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_240

theorem s_M8_rim_p_689 : FcLB (evalCNF [[10], [9, 17], [13, 17], [13, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_146

theorem s_M8_rim_p_690 : FcLB (evalCNF [[9, 17], [10, 15], [13, 17], [13, 18], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_689 s_M8_rim_p_598

theorem s_M8_rim_p_691 : FcLB (evalCNF [[9, 17], [10, 15], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_690 s_M8_rim_p_75

theorem s_M8_rim_p_692 : FcLB (evalCNF [[9, 17], [10, 15], [7, 13, 18], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_691

theorem s_M8_rim_p_693 : FcLB (evalCNF [[10, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_692

theorem s_M8_rim_p_694 : FcLB (evalCNF [[9, 18], [13, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_695 : FcLB (evalCNF [[9, 18], [13, 17], [7, 13, 18], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_145 s_M8_rim_p_694

theorem s_M8_rim_p_696 : FcLB (evalCNF [[13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_695

theorem s_M8_rim_p_697 : FcLB (evalCNF [[10, 15], [13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_696

theorem s_M8_rim_p_698 : FcLB (evalCNF [[16], [10, 15], [13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_697

theorem s_M8_rim_p_699 : FcLB (evalCNF [[7, 18], [10, 15], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_700 : FcLB (evalCNF [[7, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_662

theorem s_M8_rim_p_701 : FcLB (evalCNF [[10], [7, 18]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_700

theorem s_M8_rim_p_702 : FcLB (evalCNF [[7, 18], [10, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_701

theorem s_M8_rim_p_703 : FcLB (evalCNF [[9], [7, 18], [10, 15]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_702

theorem s_M8_rim_p_704 : FcLB (evalCNF [[7, 18], [9, 17], [10, 15], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_311 s_M8_rim_p_699 s_M8_rim_p_314 s_M8_rim_p_703 s_M8_rim_p_320

theorem s_M8_rim_p_705 : FcLB (evalCNF [[9, 17], [10, 15], [7, 13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_704

theorem s_M8_rim_p_706 : FcLB (evalCNF [[10, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_705

theorem s_M8_rim_p_707 : FcLB (evalCNF [[12], [10, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_706

theorem s_M8_rim_p_708 : FcLB (evalCNF [[12], [9, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_93

theorem s_M8_rim_p_709 : FcLB (evalCNF [[9, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_708

theorem s_M8_rim_p_710 : FcLB (evalCNF [[13], [9, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_709

theorem s_M8_rim_p_711 : FcLB (evalCNF [[9, 17], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_340 s_M8_rim_p_326 s_M8_rim_p_343 s_M8_rim_p_710 s_M8_rim_p_349

theorem s_M8_rim_p_712 : FcLB (evalCNF [[12, 16], [13, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_711

theorem s_M8_rim_p_713 : FcLB (evalCNF [[12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_712

theorem s_M8_rim_p_714 : FcLB (evalCNF [[10], [12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_713

theorem s_M8_rim_p_715 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [7, 13, 18], [9, 10, 18], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_692

theorem s_M8_rim_p_716 : FcLB (evalCNF [[10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_378

theorem s_M8_rim_p_717 : FcLB (evalCNF [[10, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_404

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_718 : FcLB (evalCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 13 :=
  have hn : isNormCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_7 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 7 false = [[10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_7 : isNormCNF [[10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_7 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 7 true = [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_7 : isNormCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 8 false = [[9, 17], [10, 15], [12, 16], [7, 13, 18], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_8 : isNormCNF [[9, 17], [10, 15], [12, 16], [7, 13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 8 true = [[10, 15], [12, 16], [7, 13, 18], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_8 : isNormCNF [[10, 15], [12, 16], [7, 13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 9 false = [[8, 17], [10, 15], [10, 18], [12, 16], [7, 13, 18], [12, 13, 17]] := rfl
  have hn0_9 : isNormCNF [[8, 17], [10, 15], [10, 18], [12, 16], [7, 13, 18], [12, 13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 9 true = [[10, 15], [12, 16], [7, 13, 18], [12, 13, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 15], [12, 16], [7, 13, 18], [12, 13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 10 false = [[15], [9, 18], [12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[15], [9, 18], [12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 10 true = [[12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_10 : isNormCNF [[12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 12 false = [[16], [10, 15], [13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_12 : isNormCNF [[16], [10, 15], [13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 12 true = [[10, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_12 : isNormCNF [[10, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_13 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 13 false = [[7, 18], [10, 15], [12, 16], [12, 17], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[7, 18], [10, 15], [12, 16], [12, 17], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 13 true = [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_15 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 15 false = [[10], [12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[10], [12, 16], [7, 13, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 15 true = [[12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hr0_16 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 16 false = [[12], [10, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_16 : isNormCNF [[12], [10, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_16 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 16 true = [[10, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_16 : isNormCNF [[10, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 17 false = [[8, 9], [10, 15], [12, 13], [12, 16], [7, 13, 18], [9, 10, 18]] := rfl
  have hn0_17 : isNormCNF [[8, 9], [10, 15], [12, 13], [12, 16], [7, 13, 18], [9, 10, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 17 true = [[10, 15], [12, 16], [7, 13, 18], [9, 10, 18]] := rfl
  have hn1_17 : isNormCNF [[10, 15], [12, 16], [7, 13, 18], [9, 10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 18 false = [[7, 13], [9, 10], [10, 15], [12, 16], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[7, 13], [9, 10], [10, 15], [12, 16], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 18 true = [[10, 15], [12, 16], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[10, 15], [12, 16], [8, 9, 17], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 12, 13, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_685) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_685)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_716) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_716) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_716) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_688) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_716) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_716) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_688) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_688)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_716) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn0_7 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687) (fg_km2_d2 hn hn1_7 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn1_7 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_707) (fg_km2_d2 hn hn0_7 hr0_7 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_693) (fg_km2_d2 hn hn1_7 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_707) (fg_km2_d2 hn hn1_7 hr1_7 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_693)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km1_d2 hn hn1_17 hr0_7 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_716) (fg_km2_d2 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km1_d2 hn hn1_17 hr1_7 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_716) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_716) (fg_km1_d2 hn hn0_18 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_688) (fg_km4 hn hn1_7 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_671)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_685) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_685) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_685)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_685) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_685)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_685) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_685)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_685) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_685)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_685) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_715) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_685) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_685)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_684) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_698) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_660)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_707) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_693)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_660) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_671) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_660)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_684) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_684) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_698) (fg_km5 hn hn1_12 hr1_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_678 rfl (le_of_ble rfl) s_M8_rim_p_684)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_684) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687) (fg_km5 hn hn0_15 hr1_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_678 rfl (le_of_ble rfl) s_M8_rim_p_684) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_M8_rim_p_687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_707) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_693) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_707) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_693)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_684) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_684) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_684) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_671) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_671)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_698) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_707) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_693) (fg_km5 hn hn0_16 hr1_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_717 rfl (le_of_ble rfl) s_M8_rim_p_698) (fg_km2_d1 hn hr1_16 rfl (le_of_ble rfl) s_M8_rim_p_693)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_698) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_698) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_698) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_671) (fg_km4 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_671)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_687)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_707) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_693)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_655) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_671) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_655)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_687) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_687)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_687) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_687)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_714) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_687) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_687)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_707) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_693)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_707) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_707) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_693) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_693)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_659) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_671) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_659)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_719 : FcLB (evalCNF [[10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_718

theorem s_M8_rim_p_720 : FcLB (evalCNF [[0, 15], [10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [6, 12, 13, 17]]) 15 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_719

theorem s_M8_rim_p_721 : FcLB (evalCNF [[9, 17], [11, 12], [12, 17], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_581

theorem s_M8_rim_p_722 : FcLB (evalCNF [[0, 15], [9, 17], [11, 12], [12, 17], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_721

theorem s_M8_rim_p_723 : FcLB (evalCNF [[0, 15], [7, 18], [9, 17], [11, 12], [12, 17], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_722

theorem s_M8_rim_p_724 : FcLB (evalCNF [[0, 15], [11, 12], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_589

theorem s_M8_rim_p_725 : FcLB (evalCNF [[0, 15], [7, 18], [11, 12], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_724

theorem s_M8_rim_p_726 : FcLB (evalCNF [[0, 15], [11, 12], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_562

theorem s_M8_rim_p_727 : FcLB (evalCNF [[0, 15], [9, 17], [11, 12], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_726

theorem s_M8_rim_p_728 : FcLB (evalCNF [[18], [0, 15], [11, 12], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_551

theorem s_M8_rim_p_729 : FcLB (evalCNF [[0, 15], [7, 18], [11, 12], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_728

theorem s_M8_rim_p_730 : FcLB (evalCNF [[9], [0, 15], [7, 18], [11, 12], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_729

theorem s_M8_rim_p_731 : FcLB (evalCNF [[17], [0, 15], [11, 12], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_551

theorem s_M8_rim_p_732 : FcLB (evalCNF [[0, 15], [9, 17], [11, 12], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_731

theorem s_M8_rim_p_733 : FcLB (evalCNF [[18], [0, 15], [9, 17], [11, 12], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_732

theorem s_M8_rim_p_734 : FcLB (evalCNF [[0, 15], [11, 12], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_735 : FcLB (evalCNF [[9], [0, 15], [11, 12], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_734

theorem s_M8_rim_p_736 : FcLB (evalCNF [[9], [18], [0, 15], [11, 12], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_735

theorem s_M8_rim_p_737 : FcLB (evalCNF [[0, 15], [7, 18], [9, 17], [11, 12], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_725 s_M8_rim_p_727 s_M8_rim_p_730 s_M8_rim_p_733 s_M8_rim_p_736

theorem s_M8_rim_p_738 : FcLB (evalCNF [[0, 15], [7, 18], [9, 17], [11, 12], [6, 12, 17], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_723 s_M8_rim_p_737

theorem s_M8_rim_p_739 : FcLB (evalCNF [[0, 15], [7, 18], [11, 12], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15]]) 14 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_738

theorem s_M8_rim_p_740 : FcLB (evalCNF [[0, 15], [7, 18], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_739

theorem s_M8_rim_p_741 : FcLB (evalCNF [[11, 12], [12, 13], [13, 18], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_633

theorem s_M8_rim_p_742 : FcLB (evalCNF [[8, 9], [11, 12], [12, 13], [13, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_741

theorem s_M8_rim_p_743 : FcLB (evalCNF [[0, 15], [8, 9], [11, 12], [12, 13], [13, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_742

theorem s_M8_rim_p_744 : FcLB (evalCNF [[8, 9], [10, 11], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_745 : FcLB (evalCNF [[9], [10, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_485

theorem s_M8_rim_p_746 : FcLB (evalCNF [[8, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_745

theorem s_M8_rim_p_747 : FcLB (evalCNF [[18], [8, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_746

theorem s_M8_rim_p_748 : FcLB (evalCNF [[8, 9], [10, 11], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_293 s_M8_rim_p_744 s_M8_rim_p_297 s_M8_rim_p_747 s_M8_rim_p_305

theorem s_M8_rim_p_749 : FcLB (evalCNF [[8, 9], [13, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_748

end FcKernel.Certs
