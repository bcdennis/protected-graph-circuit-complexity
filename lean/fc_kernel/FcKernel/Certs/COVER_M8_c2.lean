import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1

namespace FcKernel.Certs

theorem s_COVER_M8_500 : FcLB (evalCNF [[0, 7], [1, 10], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_501 : FcLB (evalCNF [[0, 7], [5, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_502 : FcLB (evalCNF [[1, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_406

theorem s_COVER_M8_503 : FcLB (evalCNF [[0], [1, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_502

theorem s_COVER_M8_504 : FcLB (evalCNF [[0, 7], [1, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_503

theorem s_COVER_M8_505 : FcLB (evalCNF [[9], [0, 7], [1, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_504

theorem s_COVER_M8_506 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_M8_507 : FcLB (evalCNF [[5, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_506

theorem s_COVER_M8_508 : FcLB (evalCNF [[0], [5, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_507

theorem s_COVER_M8_509 : FcLB (evalCNF [[0, 7], [5, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_508

theorem s_COVER_M8_510 : FcLB (evalCNF [[1], [0, 7], [5, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_509

theorem s_COVER_M8_511 : FcLB (evalCNF [[1], [0, 7]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_323

theorem s_COVER_M8_512 : FcLB (evalCNF [[1], [9], [0, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_511

theorem s_COVER_M8_513 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_500 s_COVER_M8_501 s_COVER_M8_505 s_COVER_M8_510 s_COVER_M8_512

theorem s_COVER_M8_514 : FcLB (evalCNF [[0, 7], [5, 6], [5, 9], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_515 : FcLB (evalCNF [[1], [0, 7], [5, 6], [5, 9], [6, 7]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_514

theorem s_COVER_M8_516 : FcLB (evalCNF [[7], [1, 10], [5, 9], [5, 10], [0, 1, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_0

theorem s_COVER_M8_517 : FcLB (evalCNF [[0, 7], [0, 9], [5, 9], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_518 : FcLB (evalCNF [[10], [0, 7], [0, 9], [5, 9], [6, 7]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_517

theorem s_COVER_M8_519 : FcLB (evalCNF [[5, 9], [6, 7], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_520 : FcLB (evalCNF [[1, 10], [5, 9], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_521 : FcLB (evalCNF [[5], [6, 7]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_290

theorem s_COVER_M8_522 : FcLB (evalCNF [[5, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_521

theorem s_COVER_M8_523 : FcLB (evalCNF [[10], [5, 9], [6, 7]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_522

theorem s_COVER_M8_524 : FcLB (evalCNF [[5], [1, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_502

theorem s_COVER_M8_525 : FcLB (evalCNF [[1, 10], [5, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_524

theorem s_COVER_M8_526 : FcLB (evalCNF [[6], [1, 10], [5, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_525

theorem s_COVER_M8_527 : FcLB (evalCNF [[6], [5, 9]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_507

theorem s_COVER_M8_528 : FcLB (evalCNF [[6], [10], [5, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_527

theorem s_COVER_M8_529 : FcLB (evalCNF [[1, 10], [5, 9], [6, 7], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_519 s_COVER_M8_520 s_COVER_M8_523 s_COVER_M8_526 s_COVER_M8_528

theorem s_COVER_M8_530 : FcLB (evalCNF [[7], [1, 9], [1, 10], [5, 9], [5, 6, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_299

theorem s_COVER_M8_531 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]]) 9 :=
  have hn : isNormCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 0 false = [[7], [1, 9], [1, 10], [5, 9], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 9], [1, 10], [5, 9], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 0 true = [[1, 10], [5, 9], [6, 7], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [5, 9], [6, 7], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 1 false = [[10], [0, 7], [0, 9], [5, 9], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 7], [0, 9], [5, 9], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 1 true = [[0, 7], [5, 9], [6, 7], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [5, 9], [6, 7], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 5 false = [[9], [0, 7], [1, 10], [6, 7], [6, 10]] := rfl
  have hn0_5 : isNormCNF [[9], [0, 7], [1, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 5 true = [[0, 7], [1, 10], [6, 7], [0, 1, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [1, 10], [6, 7], [0, 1, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 6 false = [[7], [1, 10], [5, 9], [5, 10], [0, 1, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [1, 10], [5, 9], [5, 10], [0, 1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 6 true = [[0, 7], [1, 10], [5, 9], [0, 1, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [1, 10], [5, 9], [0, 1, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 7 false = [[0], [6], [1, 10], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 10], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 7 true = [[1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 9 false = [[5], [0, 1], [0, 7], [1, 10], [6, 7]] := rfl
  have hr1_9 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 9 true = [[0, 7], [1, 10], [6, 7], [5, 6, 10]] := rfl
  have hr0_10 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 10 false = [[1], [0, 7], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 7], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 10 true = [[0, 7], [5, 9], [6, 7], [0, 1, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [5, 9], [6, 7], [0, 1, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 5, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_518) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_518) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_516) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_513) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_516) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_530) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_499) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_529) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_518) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_518) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_518) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_499) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_499) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_516) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_499) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_513) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_499) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_499)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_532 : FcLB (evalCNF [[5, 6], [5, 9], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_533 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  have hn : isNormCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 false = [[7], [9], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 true = [[5, 6], [5, 9], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 false = [[6], [9], [0, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [0, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 true = [[0, 7], [0, 9], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [0, 9], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 false = [[5], [7], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 true = [[0, 7], [0, 9], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 false = [[0], [6], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 true = [[0, 9], [5, 6], [5, 9]] := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 false = [[0], [5], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 true = [[0, 7], [5, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_263 rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_259)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_273 rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_270 rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_266 rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_273 rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_270 rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_266 rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_270 rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_266 rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_270 rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_258)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_534 : FcLB (evalCNF [[0, 7], [5, 6], [5, 9], [6, 7], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_533

theorem s_COVER_M8_535 : FcLB (evalCNF [[0, 7], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_534

theorem s_COVER_M8_536 : FcLB (evalCNF [[0, 7], [5, 9], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_531 s_COVER_M8_535

theorem s_COVER_M8_537 : FcLB (evalCNF [[3], [0, 7], [5, 9], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_536

theorem s_COVER_M8_538 : FcLB (evalCNF [[6], [0, 8], [2, 3], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_496

theorem s_COVER_M8_539 : FcLB (evalCNF [[1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_315 s_COVER_M8_520

theorem s_COVER_M8_540 : FcLB (evalCNF [[5, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_527

theorem s_COVER_M8_541 : FcLB (evalCNF [[10], [5, 9], [6, 7]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_540

theorem s_COVER_M8_542 : FcLB (evalCNF [[6], [1, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_502

theorem s_COVER_M8_543 : FcLB (evalCNF [[1, 10], [6, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_542

theorem s_COVER_M8_544 : FcLB (evalCNF [[5], [1, 10], [6, 7]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_543

theorem s_COVER_M8_545 : FcLB (evalCNF [[5], [10], [6, 7]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_521

theorem s_COVER_M8_546 : FcLB (evalCNF [[1, 10], [5, 9], [6, 7], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_280 s_COVER_M8_304 s_COVER_M8_541 s_COVER_M8_544 s_COVER_M8_545

theorem s_COVER_M8_547 : FcLB (evalCNF [[0, 7], [1, 10], [6, 7], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_548 : FcLB (evalCNF [[9], [0, 7], [1, 10], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_547

theorem s_COVER_M8_549 : FcLB (evalCNF [[0, 7], [1, 10], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_550 : FcLB (evalCNF [[0, 7], [1, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_511

theorem s_COVER_M8_551 : FcLB (evalCNF [[9], [0, 7], [1, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_550

theorem s_COVER_M8_552 : FcLB (evalCNF [[1], [5, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_507

theorem s_COVER_M8_553 : FcLB (evalCNF [[1, 10], [5, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_552

theorem s_COVER_M8_554 : FcLB (evalCNF [[0], [1, 10], [5, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_553

theorem s_COVER_M8_555 : FcLB (evalCNF [[0], [9], [1, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_503

theorem s_COVER_M8_556 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_549 s_COVER_M8_498 s_COVER_M8_551 s_COVER_M8_554 s_COVER_M8_555

theorem s_COVER_M8_557 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]]) 9 :=
  have hn : isNormCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 0 false = [[7], [1, 9], [1, 10], [5, 9], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 9], [1, 10], [5, 9], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 0 true = [[1, 10], [5, 9], [6, 7], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [5, 9], [6, 7], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 1 false = [[10], [0, 7], [0, 9], [5, 9], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 7], [0, 9], [5, 9], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 1 true = [[0, 7], [5, 9], [6, 7], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [5, 9], [6, 7], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 5 false = [[9], [0, 7], [1, 10], [6, 7], [6, 10]] := rfl
  have hn0_5 : isNormCNF [[9], [0, 7], [1, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 5 true = [[0, 7], [1, 10], [6, 7], [0, 1, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [1, 10], [6, 7], [0, 1, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 6 false = [[7], [1, 10], [5, 9], [5, 10], [0, 1, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [1, 10], [5, 9], [5, 10], [0, 1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 6 true = [[0, 7], [1, 10], [5, 9], [0, 1, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [1, 10], [5, 9], [0, 1, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 7 false = [[0], [6], [1, 10], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 10], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 7 true = [[1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 9 false = [[5], [0, 1], [0, 7], [1, 10], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [0, 7], [1, 10], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 9 true = [[0, 7], [1, 10], [6, 7], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [1, 10], [6, 7], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 10 false = [[1], [0, 7], [5, 6], [5, 9], [6, 7]] := rfl
  have hr1_10 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 10 true = [[0, 7], [5, 9], [6, 7], [0, 1, 9]] := rfl
  cnf_first_gate (vs := [0, 1, 5, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_548) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_548) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_530) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_530) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_546) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_530) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_539) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_546) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_539)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_539) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_539)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_548) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_548) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_548) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_539) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_539)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_516) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_539) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_556) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_539)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_314) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_539) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_539)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_558 : FcLB (evalCNF [[6], [1, 9], [1, 10], [5, 9]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_393

theorem s_COVER_M8_559 : FcLB (evalCNF [[1, 9], [1, 10], [5, 9], [6, 7], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_558 s_COVER_M8_299

theorem s_COVER_M8_560 : FcLB (evalCNF [[1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_559 s_COVER_M8_529

theorem s_COVER_M8_561 : FcLB (evalCNF [[1, 10], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_557 s_COVER_M8_560

theorem s_COVER_M8_562 : FcLB (evalCNF [[3], [1, 10], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_561

theorem s_COVER_M8_563 : FcLB (evalCNF [[1, 2], [1, 9], [5, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_564 : FcLB (evalCNF [[3], [1, 2], [1, 9], [5, 9]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_563

theorem s_COVER_M8_565 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_566 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_564 s_COVER_M8_565

theorem s_COVER_M8_567 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_566

theorem s_COVER_M8_568 : FcLB (evalCNF [[1, 9], [5, 6], [5, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_569 : FcLB (evalCNF [[7], [1, 9], [5, 6], [5, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_568

theorem s_COVER_M8_570 : FcLB (evalCNF [[1, 9], [5, 6], [5, 9], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_571 : FcLB (evalCNF [[1, 9], [5, 6], [5, 9], [6, 7], [7, 8]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_569 s_COVER_M8_570

theorem s_COVER_M8_572 : FcLB (evalCNF [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_571

theorem s_COVER_M8_573 : FcLB (evalCNF [[5], [1, 2], [1, 9], [2, 3], [3, 8]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_441

theorem s_COVER_M8_574 : FcLB (evalCNF [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_573

theorem s_COVER_M8_575 : FcLB (evalCNF [[6], [1, 2], [1, 9], [2, 3], [5, 9]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_565

theorem s_COVER_M8_576 : FcLB (evalCNF [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_575

theorem s_COVER_M8_577 : FcLB (evalCNF [[2], [3, 8], [5, 6], [6, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_461

theorem s_COVER_M8_578 : FcLB (evalCNF [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_577

theorem s_COVER_M8_579 : FcLB (evalCNF [[6], [1, 2], [2, 3], [3, 8], [7, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_446

theorem s_COVER_M8_580 : FcLB (evalCNF [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_579

theorem s_COVER_M8_581 : FcLB (evalCNF [[1], [5, 6], [5, 9], [6, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_473

theorem s_COVER_M8_582 : FcLB (evalCNF [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_581

theorem s_COVER_M8_583 : FcLB (evalCNF [[7], [1, 2], [1, 9], [5, 6], [5, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_437

theorem s_COVER_M8_584 : FcLB (evalCNF [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_583

theorem s_COVER_M8_585 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]]) 11 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 false = [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 true = [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 false = [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 true = [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 false = [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 true = [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 false = [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 true = [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 false = [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 false = [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 false = [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 true = [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 false = [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 true = [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_578 rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_453)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_576 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_479 rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_576 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_479 rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_479 rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_586 : FcLB (evalCNF [[1, 9], [2, 3], [3, 8], [5, 9], [6, 7], [7, 8], [1, 2, 10], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_585

theorem s_COVER_M8_587 : FcLB (evalCNF [[2, 10], [6, 7], [6, 10], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_588 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_589 : FcLB (evalCNF [[6, 7], [6, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_590 : FcLB (evalCNF [[8], [6, 7], [6, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_589

theorem s_COVER_M8_591 : FcLB (evalCNF [[2], [8], [6, 7], [6, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_590

theorem s_COVER_M8_592 : FcLB (evalCNF [[2, 3], [3, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_593 : FcLB (evalCNF [[10], [2, 3], [3, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_592

theorem s_COVER_M8_594 : FcLB (evalCNF [[7], [10], [2, 3], [3, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_593

theorem s_COVER_M8_595 : FcLB (evalCNF [[2, 10], [6, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_596 : FcLB (evalCNF [[3], [2, 10], [6, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_595

theorem s_COVER_M8_597 : FcLB (evalCNF [[3], [7], [2, 10], [6, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_596

theorem s_COVER_M8_598 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 false = [[3], [10], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 true = [[3, 8], [6, 7], [6, 10], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 false = [[2], [8], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 true = [[2, 10], [6, 7], [6, 10], [7, 8]] := rfl
  have hr0_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 false = [[7], [10], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 true = [[2, 3], [2, 10], [3, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [2, 10], [3, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 7 false = [[6], [8], [2, 3], [2, 10]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [2, 3], [2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 7 true = [[2, 3], [2, 10], [3, 8], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[2, 3], [2, 10], [3, 8], [6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 8 false = [[3], [7], [2, 10], [6, 10]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [2, 10], [6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 8 true = [[2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 10 false = [[2], [6], [3, 8], [7, 8]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [3, 8], [7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 10 true = [[2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [2, 3, 6, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_591 rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_587)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_594 rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_588)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_597 rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_369 rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_591 rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_591 rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_591 rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_591 rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_587)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_594 rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_588)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_594 rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_588)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_594 rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_588)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_369 rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_369 rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_599 : FcLB (evalCNF [[2, 3], [3, 8], [6, 7], [6, 10], [7, 8], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_598

theorem s_COVER_M8_600 : FcLB (evalCNF [[2, 3], [3, 8], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_599

theorem s_COVER_M8_601 : FcLB (evalCNF [[9], [2, 3], [3, 8], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_600

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_602 : FcLB (evalCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]]) 14 :=
  have hn : isNormCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 0 false = [[1, 9], [2, 3], [3, 8], [5, 9], [6, 7], [7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hr1_0 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 0 true = [[2, 3], [3, 8], [5, 9], [6, 7], [1, 2, 10], [5, 6, 10]] := rfl
  have hr0_1 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 1 false = [[0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 1 true = [[2, 3], [3, 8], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 2 false = [[3], [1, 10], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [1, 10], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 2 true = [[3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 3 false = [[2], [8], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 3 true = [[5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 5 false = [[9], [2, 3], [3, 8], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]] := rfl
  have hn0_5 : isNormCNF [[9], [2, 3], [3, 8], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 5 true = [[2, 3], [3, 8], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [3, 8], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 6 false = [[7], [2, 3], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_6 : isNormCNF [[7], [2, 3], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 6 true = [[2, 3], [3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr0_7 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 7 false = [[6], [0, 8], [2, 3], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 8], [2, 3], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 7 true = [[2, 3], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[2, 3], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 8 false = [[3], [0, 7], [5, 9], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 7], [5, 9], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 8 true = [[2, 3], [5, 9], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [5, 9], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 9 false = [[5], [0, 1], [2, 3], [3, 8], [6, 7], [0, 7, 8], [1, 2, 10]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [2, 3], [3, 8], [6, 7], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr1_9 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 9 true = [[2, 3], [3, 8], [6, 7], [0, 7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [3, 8], [6, 7], [0, 7, 8], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 10 false = [[1, 2], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] 10 true = [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_297) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_297) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_297) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_297) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_297) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_297) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_297) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_297) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_586) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_297) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_297)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_562) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km3 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_348)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_392) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_497) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_419) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km3 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_429)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_562) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_348) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_278) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_348)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_392) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_392)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_417) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_417)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_402) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_419) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_373) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_373)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_562) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_278)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_392) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_392)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_417) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_348) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_348)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_402) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_419) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_373) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_373)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_348)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_392) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_392) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_392) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_392) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_601) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_392) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_392)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_402) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_419) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_373) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_373)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_417)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_419) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_402) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_402) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_402)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_419) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_537) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_419) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_419)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_373)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_603 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_604 : FcLB (evalCNF [[3, 8], [6, 7], [6, 10], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_605 : FcLB (evalCNF [[2, 3], [2, 10], [6, 7], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_606 : FcLB (evalCNF [[3, 8], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_607 : FcLB (evalCNF [[2], [3, 8], [7, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_606

theorem s_COVER_M8_608 : FcLB (evalCNF [[2], [6], [3, 8], [7, 8]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_607

theorem s_COVER_M8_609 : FcLB (evalCNF [[2, 3], [2, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_610 : FcLB (evalCNF [[8], [2, 3], [2, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_609

theorem s_COVER_M8_611 : FcLB (evalCNF [[6], [8], [2, 3], [2, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_610

theorem s_COVER_M8_612 : FcLB (evalCNF [[6, 7], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_613 : FcLB (evalCNF [[10], [6, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_612

theorem s_COVER_M8_614 : FcLB (evalCNF [[3], [10], [6, 7], [7, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_613

theorem s_COVER_M8_615 : FcLB (evalCNF [[2, 10], [6, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_616 : FcLB (evalCNF [[7], [2, 10], [6, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_615

theorem s_COVER_M8_617 : FcLB (evalCNF [[3], [7], [2, 10], [6, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_616

theorem s_COVER_M8_618 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 false = [[3], [10], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 true = [[3, 8], [6, 7], [6, 10], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 false = [[2], [8], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 true = [[2, 10], [6, 7], [6, 10], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 false = [[7], [10], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 true = [[2, 3], [2, 10], [3, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [2, 10], [3, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 7 false = [[6], [8], [2, 3], [2, 10]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [2, 3], [2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 7 true = [[2, 3], [2, 10], [3, 8], [6, 10]] := rfl
  have hr0_8 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 8 false = [[3], [7], [2, 10], [6, 10]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [2, 10], [6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 8 true = [[2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 10 false = [[2], [6], [3, 8], [7, 8]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [3, 8], [7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 10 true = [[2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [2, 3, 6, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_614 rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_604)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_614 rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_604)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_611 rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_614 rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_604)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_614 rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_604)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_360 rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_349)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_611 rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_360 rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_349)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_608 rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_611 rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_617 rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_608 rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_611 rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_603)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_611 rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_603)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_608 rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_619 : FcLB (evalCNF [[2, 10], [3, 8], [6, 10], [7, 8], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_618

theorem s_COVER_M8_620 : FcLB (evalCNF [[2, 10], [3, 8], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_619

theorem s_COVER_M8_621 : FcLB (evalCNF [[2, 10], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_137

theorem s_COVER_M8_622 : FcLB (evalCNF [[2, 10], [3, 8], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_620 s_COVER_M8_621

theorem s_COVER_M8_623 : FcLB (evalCNF [[3, 8], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_622

theorem s_COVER_M8_624 : FcLB (evalCNF [[1, 10], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_561

theorem s_COVER_M8_625 : FcLB (evalCNF [[5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_624

theorem s_COVER_M8_626 : FcLB (evalCNF [[2, 11], [5, 6], [5, 9], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_627 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_628 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_629 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_630 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_631 : FcLB (evalCNF [[1, 9], [5, 6], [5, 9], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_632 : FcLB (evalCNF [[1, 9], [5, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_633 : FcLB (evalCNF [[6], [1, 9], [5, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_632

theorem s_COVER_M8_634 : FcLB (evalCNF [[2], [6], [1, 9], [5, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_633

theorem s_COVER_M8_635 : FcLB (evalCNF [[5, 6], [6, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_636 : FcLB (evalCNF [[9], [5, 6], [6, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_635

theorem s_COVER_M8_637 : FcLB (evalCNF [[2], [9], [5, 6], [6, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_636

theorem s_COVER_M8_638 : FcLB (evalCNF [[1, 2], [1, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_639 : FcLB (evalCNF [[11], [1, 2], [1, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_638

theorem s_COVER_M8_640 : FcLB (evalCNF [[5], [11], [1, 2], [1, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_639

theorem s_COVER_M8_641 : FcLB (evalCNF [[2, 11], [6, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_642 : FcLB (evalCNF [[1], [2, 11], [6, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_641

theorem s_COVER_M8_643 : FcLB (evalCNF [[1], [5], [2, 11], [6, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_642

theorem s_COVER_M8_644 : FcLB (evalCNF [[1, 2], [2, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_645 : FcLB (evalCNF [[6], [1, 2], [2, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_644

theorem s_COVER_M8_646 : FcLB (evalCNF [[6], [9], [1, 2], [2, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_645

theorem s_COVER_M8_647 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 false = [[2], [9], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 true = [[2, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 false = [[1], [11], [5, 6], [5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [5, 6], [5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 true = [[1, 9], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 false = [[6], [9], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 true = [[1, 2], [1, 9], [2, 11], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 11], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 false = [[5], [11], [1, 2], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [1, 2], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 true = [[1, 2], [1, 9], [2, 11], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 false = [[1], [5], [2, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 true = [[1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 false = [[2], [6], [1, 9], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [1, 9], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 true = [[1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_637 rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_626)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_637 rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_626)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_637 rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_626)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_637 rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_626)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_637 rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_626)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_640 rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_643 rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_634 rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_640 rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_634 rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_640 rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_627)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_640 rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_627)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_634 rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_648 : FcLB (evalCNF [[1, 9], [2, 11], [5, 9], [6, 11], [1, 2, 10], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_647

theorem s_COVER_M8_649 : FcLB (evalCNF [[2, 11], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_648

theorem s_COVER_M8_650 : FcLB (evalCNF [[1, 9], [1, 10], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_336 s_COVER_M8_315

theorem s_COVER_M8_651 : FcLB (evalCNF [[1, 10], [6, 11], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_652 : FcLB (evalCNF [[6, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_289

theorem s_COVER_M8_653 : FcLB (evalCNF [[10], [6, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_652

theorem s_COVER_M8_654 : FcLB (evalCNF [[1, 10], [6, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_653

theorem s_COVER_M8_655 : FcLB (evalCNF [[5], [1, 10], [6, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_654

theorem s_COVER_M8_656 : FcLB (evalCNF [[1, 10], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_651 s_COVER_M8_300 s_COVER_M8_655 s_COVER_M8_343 s_COVER_M8_344

theorem s_COVER_M8_657 : FcLB (evalCNF [[1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_650 s_COVER_M8_656

theorem s_COVER_M8_658 : FcLB (evalCNF [[5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_657

theorem s_COVER_M8_659 : FcLB (evalCNF [[5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 12 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_649 s_COVER_M8_658

theorem s_COVER_M8_660 : FcLB (evalCNF [[5, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_659

theorem s_COVER_M8_661 : FcLB (evalCNF [[3, 8], [3, 11], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_662 : FcLB (evalCNF [[3, 8], [3, 11], [6, 7, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_185

theorem s_COVER_M8_663 : FcLB (evalCNF [[3, 8], [3, 11], [0, 7, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_661 s_COVER_M8_662

theorem s_COVER_M8_664 : FcLB (evalCNF [[5], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_663

theorem s_COVER_M8_665 : FcLB (evalCNF [[3, 8], [3, 11], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_666 : FcLB (evalCNF [[3, 8], [3, 11], [0, 7, 8]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_665

theorem s_COVER_M8_667 : FcLB (evalCNF [[3, 8], [3, 11], [0, 7, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_75 s_COVER_M8_666

theorem s_COVER_M8_668 : FcLB (evalCNF [[3, 8], [3, 11], [5, 6], [0, 7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_667

theorem s_COVER_M8_669 : FcLB (evalCNF [[3, 8], [3, 11], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_664 s_COVER_M8_668

theorem s_COVER_M8_670 : FcLB (evalCNF [[3, 8], [3, 11], [5, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_669

theorem s_COVER_M8_671 : FcLB (evalCNF [[0, 8], [5, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_672 : FcLB (evalCNF [[9], [0, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_379

theorem s_COVER_M8_673 : FcLB (evalCNF [[0, 8], [5, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_672

theorem s_COVER_M8_674 : FcLB (evalCNF [[1], [0, 8], [5, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_673

theorem s_COVER_M8_675 : FcLB (evalCNF [[0, 8], [1, 10], [5, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_671 s_COVER_M8_322 s_COVER_M8_674 s_COVER_M8_329 s_COVER_M8_330

theorem s_COVER_M8_676 : FcLB (evalCNF [[3], [0, 8], [1, 10], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_675

theorem s_COVER_M8_677 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_675

theorem s_COVER_M8_678 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_676 s_COVER_M8_677

theorem s_COVER_M8_679 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_678

theorem s_COVER_M8_680 : FcLB (evalCNF [[1, 10], [5, 9], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_681 : FcLB (evalCNF [[0], [1, 10], [5, 9], [5, 10]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_680

theorem s_COVER_M8_682 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [5, 10], [0, 1, 9]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_681 s_COVER_M8_0

theorem s_COVER_M8_683 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_682 s_COVER_M8_556

theorem s_COVER_M8_684 : FcLB (evalCNF [[1, 10], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_683

theorem s_COVER_M8_685 : FcLB (evalCNF [[1, 10], [3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_684

theorem s_COVER_M8_686 : FcLB (evalCNF [[3], [1, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_656

theorem s_COVER_M8_687 : FcLB (evalCNF [[1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_656

theorem s_COVER_M8_688 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_686 s_COVER_M8_687

theorem s_COVER_M8_689 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 9], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_688

theorem s_COVER_M8_690 : FcLB (evalCNF [[1, 10], [5, 9], [0, 1, 9], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_560

theorem s_COVER_M8_691 : FcLB (evalCNF [[1, 10], [3, 11], [5, 9], [0, 1, 9], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_690

theorem s_COVER_M8_692 : FcLB (evalCNF [[9], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_667

theorem s_COVER_M8_693 : FcLB (evalCNF [[0, 9], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_663

theorem s_COVER_M8_694 : FcLB (evalCNF [[0, 9], [3, 8], [3, 11], [5, 9], [0, 7, 8], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_692 s_COVER_M8_693

theorem s_COVER_M8_695 : FcLB (evalCNF [[3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_694

theorem s_COVER_M8_696 : FcLB (evalCNF [[1], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_667

theorem s_COVER_M8_697 : FcLB (evalCNF [[0, 1], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_663

theorem s_COVER_M8_698 : FcLB (evalCNF [[0, 1], [1, 10], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_696 s_COVER_M8_697

theorem s_COVER_M8_699 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_698

theorem s_COVER_M8_700 : FcLB (evalCNF [[10], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_663

theorem s_COVER_M8_701 : FcLB (evalCNF [[3, 8], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_667

theorem s_COVER_M8_702 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_700 s_COVER_M8_701

theorem s_COVER_M8_703 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_702

theorem s_COVER_M8_704 : FcLB (evalCNF [[10], [0, 9], [3, 8], [3, 11], [5, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_694

theorem s_COVER_M8_705 : FcLB (evalCNF [[0], [1, 10], [5, 9], [5, 10]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_6

theorem s_COVER_M8_706 : FcLB (evalCNF [[0, 8], [1, 10], [5, 9], [5, 10], [0, 1, 9]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_705 s_COVER_M8_332

theorem s_COVER_M8_707 : FcLB (evalCNF [[0, 8], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_706 s_COVER_M8_675

theorem s_COVER_M8_708 : FcLB (evalCNF [[0, 8], [1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_707

theorem s_COVER_M8_709 : FcLB (evalCNF [[3, 8], [3, 11], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_710 : FcLB (evalCNF [[5], [3, 8], [3, 11], [6, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_709

theorem s_COVER_M8_711 : FcLB (evalCNF [[3, 8], [3, 11], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_712 : FcLB (evalCNF [[3, 8], [3, 11], [5, 6], [5, 9], [6, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_710 s_COVER_M8_711

theorem s_COVER_M8_713 : FcLB (evalCNF [[3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_712

theorem s_COVER_M8_714 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_713

theorem s_COVER_M8_715 : FcLB (evalCNF [[1, 9], [1, 10], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_558 s_COVER_M8_299

theorem s_COVER_M8_716 : FcLB (evalCNF [[5, 9], [6, 11], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_717 : FcLB (evalCNF [[5], [6, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_652

theorem s_COVER_M8_718 : FcLB (evalCNF [[5, 9], [6, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_717

theorem s_COVER_M8_719 : FcLB (evalCNF [[10], [5, 9], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_718

theorem s_COVER_M8_720 : FcLB (evalCNF [[1, 10], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_716 s_COVER_M8_520 s_COVER_M8_719 s_COVER_M8_526 s_COVER_M8_528

theorem s_COVER_M8_721 : FcLB (evalCNF [[1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_715 s_COVER_M8_720

theorem s_COVER_M8_722 : FcLB (evalCNF [[1, 10], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_721

theorem s_COVER_M8_723 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [5, 9], [0, 1, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_707

theorem s_COVER_M8_724 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_725 : FcLB (evalCNF [[9], [0, 8], [3, 8], [3, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_724

theorem s_COVER_M8_726 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_727 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [3, 11], [5, 9]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_725 s_COVER_M8_726

theorem s_COVER_M8_728 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_727

theorem s_COVER_M8_729 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_728

theorem s_COVER_M8_730 : FcLB (evalCNF [[3], [1, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_720

theorem s_COVER_M8_731 : FcLB (evalCNF [[1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_720

theorem s_COVER_M8_732 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_730 s_COVER_M8_731

theorem s_COVER_M8_733 : FcLB (evalCNF [[1], [0, 8], [3, 8], [3, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_724

theorem s_COVER_M8_734 : FcLB (evalCNF [[0, 1], [0, 8], [3, 8], [3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_735 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [3, 8], [3, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_733 s_COVER_M8_734

theorem s_COVER_M8_736 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [3, 11], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_735

theorem s_COVER_M8_737 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_736

theorem s_COVER_M8_738 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_739 : FcLB (evalCNF [[6], [0, 8], [3, 8], [3, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_738

theorem s_COVER_M8_740 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_741 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_739 s_COVER_M8_740

theorem s_COVER_M8_742 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11], [5, 6], [5, 9], [6, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_741

theorem s_COVER_M8_743 : FcLB (evalCNF [[1], [0, 8], [3, 8], [3, 11], [5, 6], [5, 9], [6, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_742

theorem s_COVER_M8_744 : FcLB (evalCNF [[1, 10], [6, 11], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_745 : FcLB (evalCNF [[5, 9], [6, 11], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_746 : FcLB (evalCNF [[1, 10], [6, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_306

theorem s_COVER_M8_747 : FcLB (evalCNF [[5], [1, 10], [6, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_746

theorem s_COVER_M8_748 : FcLB (evalCNF [[5, 9], [6, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_286

theorem s_COVER_M8_749 : FcLB (evalCNF [[10], [5, 9], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_748

end FcKernel.Certs
