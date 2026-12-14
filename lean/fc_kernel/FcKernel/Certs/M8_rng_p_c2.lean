import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0
import FcKernel.Certs.M8_rng_p_c1

namespace FcKernel.Certs

theorem s_M8_rng_p_500 : FcLB (evalCNF [[12], [9, 16], [13, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_499

theorem s_M8_rng_p_501 : FcLB (evalCNF [[12], [16], [13, 14]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_290

theorem s_M8_rng_p_502 : FcLB (evalCNF [[9, 16], [11, 12], [13, 14], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_494 s_M8_rng_p_495 s_M8_rng_p_498 s_M8_rng_p_500 s_M8_rng_p_501

theorem s_M8_rng_p_503 : FcLB (evalCNF [[11, 12], [13, 14], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_502

theorem s_M8_rng_p_504 : FcLB (evalCNF [[8, 15], [11, 12], [13, 14], [8, 9, 16], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_503

theorem s_M8_rng_p_505 : FcLB (evalCNF [[8, 16], [13, 14], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_506 : FcLB (evalCNF [[13], [8, 16]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_279

theorem s_M8_rng_p_507 : FcLB (evalCNF [[8, 16], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_506

theorem s_M8_rng_p_508 : FcLB (evalCNF [[12], [8, 16], [13, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_507

theorem s_M8_rng_p_509 : FcLB (evalCNF [[8, 16], [11, 12], [13, 14], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_494 s_M8_rng_p_505 s_M8_rng_p_498 s_M8_rng_p_508 s_M8_rng_p_501

theorem s_M8_rng_p_510 : FcLB (evalCNF [[11, 12], [13, 14], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_509

theorem s_M8_rng_p_511 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [8, 9, 16], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_510

theorem s_M8_rng_p_512 : FcLB (evalCNF [[8], [11, 12], [13, 14], [12, 13, 16]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_494

theorem s_M8_rng_p_513 : FcLB (evalCNF [[8, 15], [11, 12], [13, 14], [12, 13, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_512

theorem s_M8_rng_p_514 : FcLB (evalCNF [[9], [8, 15], [11, 12], [13, 14], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_513

theorem s_M8_rng_p_515 : FcLB (evalCNF [[10], [11, 12], [13, 14], [12, 13, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_494

theorem s_M8_rng_p_516 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [12, 13, 16]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_515

theorem s_M8_rng_p_517 : FcLB (evalCNF [[8], [9, 10], [11, 12], [13, 14], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_516

theorem s_M8_rng_p_518 : FcLB (evalCNF [[11, 12], [13, 14], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_519 : FcLB (evalCNF [[9], [11, 12], [13, 14], [12, 13, 16]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_518

theorem s_M8_rng_p_520 : FcLB (evalCNF [[8], [9], [11, 12], [13, 14], [12, 13, 16]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_519

theorem s_M8_rng_p_521 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [12, 13, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_504 s_M8_rng_p_511 s_M8_rng_p_514 s_M8_rng_p_517 s_M8_rng_p_520

theorem s_M8_rng_p_522 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_523 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 false = [[12], [18], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 true = [[12, 13], [13, 14], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 false = [[11], [13], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 true = [[11, 18], [13, 14], [14, 18]] := rfl
  have hn1_12 : isNormCNF [[11, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 false = [[12], [14], [11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 true = [[11, 12], [11, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 false = [[13], [18], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 true = [[11, 12], [11, 18], [12, 13]] := rfl
  have hr0_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 false = [[11], [14], [12, 13]] := rfl
  have hn0_18 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_483 rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_476)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_483 rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_476)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_485 rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_483 rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_476)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_488 rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_475)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_485 rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_481 rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_478)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_485 rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_488 rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_475)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_485 rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_477)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_524 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [14, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_523

theorem s_M8_rng_p_525 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_524

theorem s_M8_rng_p_526 : FcLB (evalCNF [[11, 12], [13, 14], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_525

theorem s_M8_rng_p_527 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_526

theorem s_M8_rng_p_528 : FcLB (evalCNF [[8, 15], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_406

theorem s_M8_rng_p_529 : FcLB (evalCNF [[8, 15], [9, 10], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_528

theorem s_M8_rng_p_530 : FcLB (evalCNF [[11], [8, 15], [9, 10], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_529

theorem s_M8_rng_p_531 : FcLB (evalCNF [[11, 12], [13, 14], [14, 18], [10, 11, 18], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_524

theorem s_M8_rng_p_532 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [14, 18], [10, 11, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_531

theorem s_M8_rng_p_533 : FcLB (evalCNF [[8], [9, 10], [11, 12], [13, 14], [14, 18], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_532

theorem s_M8_rng_p_534 : FcLB (evalCNF [[12, 13], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_535 : FcLB (evalCNF [[8], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_534

theorem s_M8_rng_p_536 : FcLB (evalCNF [[8, 15], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_537 : FcLB (evalCNF [[8, 9], [8, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_535 s_M8_rng_p_536

theorem s_M8_rng_p_538 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [12, 13], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_537

theorem s_M8_rng_p_539 : FcLB (evalCNF [[10], [11, 12], [12, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_522

theorem s_M8_rng_p_540 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_541 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 13], [13, 14]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_539 s_M8_rng_p_540

theorem s_M8_rng_p_542 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_541

theorem s_M8_rng_p_543 : FcLB (evalCNF [[12], [8, 15], [13, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_469

theorem s_M8_rng_p_544 : FcLB (evalCNF [[8, 15], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_545 : FcLB (evalCNF [[8, 15], [11, 12], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_543 s_M8_rng_p_544

theorem s_M8_rng_p_546 : FcLB (evalCNF [[8, 15], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_545

theorem s_M8_rng_p_547 : FcLB (evalCNF [[9], [8, 15], [13, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_394

theorem s_M8_rng_p_548 : FcLB (evalCNF [[8, 9], [8, 15], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_549 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_547 s_M8_rng_p_548

theorem s_M8_rng_p_550 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_549

theorem s_M8_rng_p_551 : FcLB (evalCNF [[8, 9], [8, 15], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_552 : FcLB (evalCNF [[10], [8, 9], [8, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_551

theorem s_M8_rng_p_553 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_554 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [14, 15]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_552 s_M8_rng_p_553

theorem s_M8_rng_p_555 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_554

theorem s_M8_rng_p_556 : FcLB (evalCNF [[8, 9], [8, 15], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_557 : FcLB (evalCNF [[13], [8, 9], [8, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_556

theorem s_M8_rng_p_558 : FcLB (evalCNF [[8, 9], [8, 15], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_559 : FcLB (evalCNF [[8, 9], [8, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_557 s_M8_rng_p_558

theorem s_M8_rng_p_560 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [12, 13], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_559

theorem s_M8_rng_p_561 : FcLB (evalCNF [[11], [8, 9], [8, 15], [9, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_463

theorem s_M8_rng_p_562 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_563 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_561 s_M8_rng_p_562

theorem s_M8_rng_p_564 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_563

theorem s_M8_rng_p_565 : FcLB (evalCNF [[12, 13], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_566 : FcLB (evalCNF [[11], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_565

theorem s_M8_rng_p_567 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_568 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_566 s_M8_rng_p_567

theorem s_M8_rng_p_569 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_568

theorem s_M8_rng_p_570 : FcLB (evalCNF [[12], [8, 9], [8, 15], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_558

theorem s_M8_rng_p_571 : FcLB (evalCNF [[10], [12], [8, 9], [8, 15], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_570

theorem s_M8_rng_p_572 : FcLB (evalCNF [[11], [8, 15], [12, 13], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_536

theorem s_M8_rng_p_573 : FcLB (evalCNF [[9], [11], [8, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_572

theorem s_M8_rng_p_574 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_575 : FcLB (evalCNF [[15], [8, 9], [9, 10], [10, 11], [11, 12]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_574

theorem s_M8_rng_p_576 : FcLB (evalCNF [[13], [15], [8, 9], [9, 10], [10, 11], [11, 12]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_575

theorem s_M8_rng_p_577 : FcLB (evalCNF [[12], [8, 9], [8, 15], [9, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_562

theorem s_M8_rng_p_578 : FcLB (evalCNF [[12], [14], [8, 9], [8, 15], [9, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_577

theorem s_M8_rng_p_579 : FcLB (evalCNF [[11], [8, 9], [8, 15], [9, 10], [14, 15]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_553

theorem s_M8_rng_p_580 : FcLB (evalCNF [[11], [13], [8, 9], [8, 15], [9, 10], [14, 15]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_579

theorem s_M8_rng_p_581 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_582 : FcLB (evalCNF [[14], [9, 10], [10, 11], [11, 12], [12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_581

theorem s_M8_rng_p_583 : FcLB (evalCNF [[8], [14], [9, 10], [10, 11], [11, 12], [12, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_582

theorem s_M8_rng_p_584 : FcLB (evalCNF [[10], [11, 12], [12, 13], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_567

theorem s_M8_rng_p_585 : FcLB (evalCNF [[8], [10], [11, 12], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_584

theorem s_M8_rng_p_586 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 8 false = [[9], [15], [10, 11], [11, 12], [12, 13], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 11], [11, 12], [12, 13], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 8 true = [[9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 9 false = [[8], [10], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 9 true = [[8, 15], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 10 false = [[9], [11], [8, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 10 true = [[8, 9], [8, 15], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 11 false = [[10], [12], [8, 9], [8, 15], [13, 14], [14, 15]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [8, 9], [8, 15], [13, 14], [14, 15]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 11 true = [[8, 9], [8, 15], [9, 10], [12, 13], [13, 14], [14, 15]] := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 12 false = [[11], [13], [8, 9], [8, 15], [9, 10], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [8, 9], [8, 15], [9, 10], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 12 true = [[8, 9], [8, 15], [9, 10], [10, 11], [13, 14], [14, 15]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [13, 14], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 13 false = [[12], [14], [8, 9], [8, 15], [9, 10], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [8, 9], [8, 15], [9, 10], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 13 true = [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 14 false = [[13], [15], [8, 9], [9, 10], [10, 11], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 9], [9, 10], [10, 11], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 14 true = [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 15 false = [[8], [14], [9, 10], [10, 11], [11, 12], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [9, 10], [10, 11], [11, 12], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 15 true = [[8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_585 rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_569) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_573 rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_569) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_560)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_569) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_569) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_550)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_578 rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_569) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_576 rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_569) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_569) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_585 rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_585 rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_546)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_585 rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_546)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_585 rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_546)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_585 rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_546)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_550)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_578 rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_573 rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_560)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_550)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_550)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_550) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_550)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_578 rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_555)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_587 : FcLB (evalCNF [[8, 15], [9, 10], [10, 11], [11, 12], [13, 14], [14, 15], [8, 9, 16], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_586

theorem s_M8_rng_p_588 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [12, 13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_471

theorem s_M8_rng_p_589 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [13, 14], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_588

theorem s_M8_rng_p_590 : FcLB (evalCNF [[10], [8, 15], [8, 16], [11, 12], [13, 14], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_589

theorem s_M8_rng_p_591 : FcLB (evalCNF [[11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_490

theorem s_M8_rng_p_592 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_591

theorem s_M8_rng_p_593 : FcLB (evalCNF [[9], [8, 15], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_592

theorem s_M8_rng_p_594 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_595 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 false = [[10], [16], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 true = [[10, 11], [11, 12], [12, 16]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 false = [[9], [11], [12, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 true = [[9, 16], [11, 12], [12, 16]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [11, 12], [12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 false = [[10], [12], [9, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 16]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 true = [[9, 10], [9, 16], [12, 16]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [9, 16], [12, 16]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 false = [[11], [16], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 true = [[9, 10], [9, 16], [10, 11]] := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 false = [[9], [12], [10, 11]] := rfl
  have hn0_16 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 true = [[9, 10], [10, 11], [11, 12]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_420 rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_411)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_420 rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_411)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_423 rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_420 rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_411)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_424 rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_423 rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_417 rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_413)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_423 rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_424 rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_410)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_423 rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_412)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_596 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_595

theorem s_M8_rng_p_597 : FcLB (evalCNF [[9, 10], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_596

theorem s_M8_rng_p_598 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_597

theorem s_M8_rng_p_599 : FcLB (evalCNF [[14], [8, 15], [9, 10], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_598

theorem s_M8_rng_p_600 : FcLB (evalCNF [[9, 10], [9, 16], [11, 12], [10, 11, 18], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_426

theorem s_M8_rng_p_601 : FcLB (evalCNF [[9, 10], [9, 16], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_600

theorem s_M8_rng_p_602 : FcLB (evalCNF [[15], [9, 10], [9, 16], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_601

theorem s_M8_rng_p_603 : FcLB (evalCNF [[8, 15], [9, 10], [10, 18], [8, 9, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_387

theorem s_M8_rng_p_604 : FcLB (evalCNF [[8, 15], [9, 10], [10, 18], [13, 14], [8, 9, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_603

theorem s_M8_rng_p_605 : FcLB (evalCNF [[12], [8, 15], [9, 10], [10, 18], [13, 14], [8, 9, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_604

theorem s_M8_rng_p_606 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_607 : FcLB (evalCNF [[15], [8, 9], [9, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_606

theorem s_M8_rng_p_608 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_609 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [14, 15]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_607 s_M8_rng_p_608

theorem s_M8_rng_p_610 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_609

theorem s_M8_rng_p_611 : FcLB (evalCNF [[13], [9, 10], [10, 11], [11, 12]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_414

theorem s_M8_rng_p_612 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 13], [13, 14]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_611 s_M8_rng_p_581

theorem s_M8_rng_p_613 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_612

theorem s_M8_rng_p_614 : FcLB (evalCNF [[14], [8, 9], [8, 15], [9, 10]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_376

theorem s_M8_rng_p_615 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_616 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_614 s_M8_rng_p_615

theorem s_M8_rng_p_617 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [12, 13], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_616

theorem s_M8_rng_p_618 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_619 : FcLB (evalCNF [[12], [8, 9], [9, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_618

theorem s_M8_rng_p_620 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11], [11, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_619 s_M8_rng_p_574

theorem s_M8_rng_p_621 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_620

theorem s_M8_rng_p_622 : FcLB (evalCNF [[12], [8, 9], [8, 15], [9, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_608

theorem s_M8_rng_p_623 : FcLB (evalCNF [[12], [14], [8, 9], [8, 15], [9, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_622

theorem s_M8_rng_p_624 : FcLB (evalCNF [[8], [11, 12], [12, 13], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_567

theorem s_M8_rng_p_625 : FcLB (evalCNF [[8], [10], [11, 12], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_624

theorem s_M8_rng_p_626 : FcLB (evalCNF [[11], [8, 15], [12, 13], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_544

theorem s_M8_rng_p_627 : FcLB (evalCNF [[9], [11], [8, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_626

theorem s_M8_rng_p_628 : FcLB (evalCNF [[9], [10, 11], [11, 12], [12, 13], [13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_540

theorem s_M8_rng_p_629 : FcLB (evalCNF [[9], [15], [10, 11], [11, 12], [12, 13], [13, 14]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_628

theorem s_M8_rng_p_630 : FcLB (evalCNF [[13], [8, 9], [9, 10], [10, 11], [11, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_574

theorem s_M8_rng_p_631 : FcLB (evalCNF [[13], [15], [8, 9], [9, 10], [10, 11], [11, 12]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_630

theorem s_M8_rng_p_632 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 8 false = [[9], [15], [10, 11], [11, 12], [12, 13], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 11], [11, 12], [12, 13], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 8 true = [[9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 9 false = [[8], [10], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 9 true = [[8, 15], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 10 false = [[9], [11], [8, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 10 true = [[8, 9], [8, 15], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 11 false = [[10], [12], [8, 9], [8, 15], [13, 14], [14, 15]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [8, 9], [8, 15], [13, 14], [14, 15]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 11 true = [[8, 9], [8, 15], [9, 10], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 15], [9, 10], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 12 false = [[11], [13], [8, 9], [8, 15], [9, 10], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [8, 9], [8, 15], [9, 10], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 12 true = [[8, 9], [8, 15], [9, 10], [10, 11], [13, 14], [14, 15]] := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 13 false = [[12], [14], [8, 9], [8, 15], [9, 10], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [8, 9], [8, 15], [9, 10], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 13 true = [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 14 false = [[13], [15], [8, 9], [9, 10], [10, 11], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 9], [9, 10], [10, 11], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 14 true = [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 15 false = [[8], [14], [9, 10], [10, 11], [11, 12], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [9, 10], [10, 11], [11, 12], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 15 true = [[8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_629 rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_613)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_629 rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_613)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_617)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_629 rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_613)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_631 rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_629 rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_621) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_613)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_627 rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_560)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_617)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_623 rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_631 rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_625 rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_621) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_546) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_546)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_617)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_627 rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_560)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_631 rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_627 rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_621) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_560) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_560)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_617)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_631 rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_621) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_617) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_617)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_610)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_610)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_580 rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_621) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_610)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_631 rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_564)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_623 rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_621) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_555) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_555)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_631 rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_621) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_564) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_564)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_633 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [11, 12], [12, 13], [13, 14], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_632

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_634 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 14 :=
  have hn : isNormCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 8 false = [[15], [9, 10], [9, 16], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_8 : isNormCNF [[15], [9, 10], [9, 16], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 8 true = [[9, 10], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 9 false = [[10], [8, 15], [8, 16], [11, 12], [13, 14], [12, 13, 16], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[10], [8, 15], [8, 16], [11, 12], [13, 14], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 9 true = [[8, 15], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 10 false = [[9], [8, 15], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]] := rfl
  have hn0_10 : isNormCNF [[9], [8, 15], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 10 true = [[8, 15], [11, 12], [13, 14], [8, 9, 16], [12, 13, 16], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 15], [11, 12], [13, 14], [8, 9, 16], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 11 false = [[12], [8, 15], [9, 10], [10, 18], [13, 14], [8, 9, 16], [14, 15, 18]] := rfl
  have hr1_11 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 11 true = [[8, 15], [9, 10], [13, 14], [8, 9, 16], [12, 13, 16], [14, 15, 18]] := rfl
  have hr0_12 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 12 false = [[11], [8, 15], [9, 10], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [8, 15], [9, 10], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 12 true = [[8, 15], [9, 10], [13, 14], [8, 9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [9, 10], [13, 14], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 13 false = [[14], [8, 15], [9, 10], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[14], [8, 15], [9, 10], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 13 true = [[8, 15], [9, 10], [11, 12], [8, 9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [9, 10], [11, 12], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 14 false = [[13], [8, 15], [9, 10], [11, 12], [15, 18], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_14 : isNormCNF [[13], [8, 15], [9, 10], [11, 12], [15, 18], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 14 true = [[8, 15], [9, 10], [11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [9, 10], [11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 15 false = [[8], [9, 10], [11, 12], [13, 14], [14, 18], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [9, 10], [11, 12], [13, 14], [14, 18], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 15 true = [[9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 16 false = [[8, 9], [8, 15], [9, 10], [11, 12], [12, 13], [13, 14], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [8, 15], [9, 10], [11, 12], [12, 13], [13, 14], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 16 true = [[8, 15], [9, 10], [11, 12], [13, 14], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [9, 10], [11, 12], [13, 14], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 18 false = [[8, 15], [9, 10], [10, 11], [11, 12], [13, 14], [14, 15], [8, 9, 16], [12, 13, 16]] := rfl
  have hn0_18 : isNormCNF [[8, 15], [9, 10], [10, 11], [11, 12], [13, 14], [14, 15], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]] 18 true = [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [12, 13, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [9, 10], [11, 12], [13, 14], [8, 9, 16], [12, 13, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 14, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_602) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_602) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_527) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_527)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_474) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_474)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_409) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_409)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_390) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_390)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_468) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_602) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_602) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_527) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_527)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_533) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_429) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_533) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_429)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_602) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_602) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_527) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_527)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_474) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_474)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_409) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_409)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_390) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_390)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_468) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_590) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_590) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_493) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_493)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_533) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_429) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_533) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_429)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_587) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_521) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_587) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_521)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_409) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_474) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_474) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_474) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_474) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_474)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_474) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_474)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_409) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_409) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_409) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_409) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_409) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_605) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_409) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_409)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_390) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_390) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_390) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_390)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_530) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_390) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_390)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_468) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_468) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_468)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_468) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_468)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_533) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_429) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_533) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_429)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_587) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_521) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_587) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_521)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_533) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_533) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_429) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_429)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_633) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_462) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_462)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_635 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [0, 8, 15], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_634

theorem s_M8_rng_p_636 : FcLB (evalCNF [[11, 12], [13, 14], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_635

theorem s_M8_rng_p_637 : FcLB (evalCNF [[9, 10], [10, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_638 : FcLB (evalCNF [[8, 9], [8, 15], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_639 : FcLB (evalCNF [[9], [8, 15]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_397

theorem s_M8_rng_p_640 : FcLB (evalCNF [[9], [18], [8, 15]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_639

theorem s_M8_rng_p_641 : FcLB (evalCNF [[15], [8, 9]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_347

theorem s_M8_rng_p_642 : FcLB (evalCNF [[10], [15], [8, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_641

theorem s_M8_rng_p_643 : FcLB (evalCNF [[15], [10, 18]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_240

theorem s_M8_rng_p_644 : FcLB (evalCNF [[9], [15], [10, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_643

theorem s_M8_rng_p_645 : FcLB (evalCNF [[15, 18]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_239

theorem s_M8_rng_p_646 : FcLB (evalCNF [[10], [15, 18]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_645

theorem s_M8_rng_p_647 : FcLB (evalCNF [[8], [10], [15, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_646

theorem s_M8_rng_p_648 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 false = [[9], [15], [10, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 true = [[9, 10], [10, 18], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 false = [[8], [10], [15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 true = [[8, 15], [10, 18], [15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 18], [15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 false = [[9], [18], [8, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [8, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 true = [[8, 9], [8, 15], [15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 false = [[8], [18], [9, 10]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [9, 10]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 true = [[8, 9], [9, 10], [10, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 10], [10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 false = [[10], [15], [8, 9]] := rfl
  have hn0_18 : isNormCNF [[10], [15], [8, 9]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 true = [[8, 9], [8, 15], [9, 10]] := rfl
  cnf_first_gate (vs := [8, 9, 10, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_644 rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_637)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_644 rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_637)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_644 rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_637)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_642 rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_640 rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_647 rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_24)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_642 rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_640 rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_638)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_642 rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_642 rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_649 : FcLB (evalCNF [[8, 9], [9, 10], [10, 18], [15, 18], [0, 8, 15]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_648

theorem s_M8_rng_p_650 : FcLB (evalCNF [[8, 9], [9, 10], [10, 18], [0, 8, 15], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_649

theorem s_M8_rng_p_651 : FcLB (evalCNF [[8, 9], [10, 18], [0, 8, 15], [2, 9, 10], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_650

theorem s_M8_rng_p_652 : FcLB (evalCNF [[8, 9], [0, 8, 15], [2, 9, 10], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_651

theorem s_M8_rng_p_653 : FcLB (evalCNF [[0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_652

theorem s_M8_rng_p_654 : FcLB (evalCNF [[8, 15], [13, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_655 : FcLB (evalCNF [[2, 9], [13, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_656 : FcLB (evalCNF [[8, 15], [13, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_398

theorem s_M8_rng_p_657 : FcLB (evalCNF [[9], [8, 15], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_656

theorem s_M8_rng_p_658 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_M8_rng_p_659 : FcLB (evalCNF [[2, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_658

theorem s_M8_rng_p_660 : FcLB (evalCNF [[16], [2, 9]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_659

theorem s_M8_rng_p_661 : FcLB (evalCNF [[2, 9], [13, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_660

theorem s_M8_rng_p_662 : FcLB (evalCNF [[8], [2, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_661

theorem s_M8_rng_p_663 : FcLB (evalCNF [[13, 16]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_121

theorem s_M8_rng_p_664 : FcLB (evalCNF [[8], [13, 16]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_663

theorem s_M8_rng_p_665 : FcLB (evalCNF [[8], [9], [13, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_664

theorem s_M8_rng_p_666 : FcLB (evalCNF [[2, 9], [8, 15], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_654 s_M8_rng_p_655 s_M8_rng_p_657 s_M8_rng_p_662 s_M8_rng_p_665

theorem s_M8_rng_p_667 : FcLB (evalCNF [[18], [2, 9], [8, 15], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_666

theorem s_M8_rng_p_668 : FcLB (evalCNF [[2, 9], [8, 15], [11, 18], [13, 16], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_667

theorem s_M8_rng_p_669 : FcLB (evalCNF [[2, 9], [11, 18], [13, 16], [0, 8, 15], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_668

theorem s_M8_rng_p_670 : FcLB (evalCNF [[8, 15], [11, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_671 : FcLB (evalCNF [[9], [8, 15], [11, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_670

theorem s_M8_rng_p_672 : FcLB (evalCNF [[8, 9], [8, 15], [11, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_673 : FcLB (evalCNF [[2, 9], [8, 9], [8, 15], [11, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_671 s_M8_rng_p_672

theorem s_M8_rng_p_674 : FcLB (evalCNF [[2, 9], [8, 15], [11, 18], [15, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_673

theorem s_M8_rng_p_675 : FcLB (evalCNF [[2, 9], [8, 15], [11, 18], [8, 9, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_674

theorem s_M8_rng_p_676 : FcLB (evalCNF [[2, 9], [11, 18], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_675

theorem s_M8_rng_p_677 : FcLB (evalCNF [[8, 15], [13, 14], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_678 : FcLB (evalCNF [[11, 18], [13, 14], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_679 : FcLB (evalCNF [[8, 15], [13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_63

theorem s_M8_rng_p_680 : FcLB (evalCNF [[18], [8, 15], [13, 14]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_679

theorem s_M8_rng_p_681 : FcLB (evalCNF [[14], [11, 18]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_486

theorem s_M8_rng_p_682 : FcLB (evalCNF [[11, 18], [13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_681

theorem s_M8_rng_p_683 : FcLB (evalCNF [[15], [11, 18], [13, 14]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_682

theorem s_M8_rng_p_684 : FcLB (evalCNF [[15], [13, 14]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_264

theorem s_M8_rng_p_685 : FcLB (evalCNF [[15], [18], [13, 14]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_684

theorem s_M8_rng_p_686 : FcLB (evalCNF [[8, 15], [11, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_677 s_M8_rng_p_678 s_M8_rng_p_680 s_M8_rng_p_683 s_M8_rng_p_685

theorem s_M8_rng_p_687 : FcLB (evalCNF [[2], [8, 15], [11, 18], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_686

theorem s_M8_rng_p_688 : FcLB (evalCNF [[2, 9], [8, 15], [11, 18], [13, 14], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_687

theorem s_M8_rng_p_689 : FcLB (evalCNF [[2, 9], [11, 18], [13, 14], [0, 8, 15], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_688

theorem s_M8_rng_p_690 : FcLB (evalCNF [[11, 18], [13, 14], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_691 : FcLB (evalCNF [[0, 15], [11, 18], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_692 : FcLB (evalCNF [[11, 18], [13, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_482

theorem s_M8_rng_p_693 : FcLB (evalCNF [[15], [11, 18], [13, 14]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_692

theorem s_M8_rng_p_694 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_M8_rng_p_695 : FcLB (evalCNF [[0, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_694

theorem s_M8_rng_p_696 : FcLB (evalCNF [[18], [0, 15]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_695

theorem s_M8_rng_p_697 : FcLB (evalCNF [[0, 15], [11, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_696

theorem s_M8_rng_p_698 : FcLB (evalCNF [[14], [0, 15], [11, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_697

theorem s_M8_rng_p_699 : FcLB (evalCNF [[11, 18]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_239

theorem s_M8_rng_p_700 : FcLB (evalCNF [[14], [11, 18]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_699

theorem s_M8_rng_p_701 : FcLB (evalCNF [[14], [15], [11, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_700

theorem s_M8_rng_p_702 : FcLB (evalCNF [[0, 15], [11, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_690 s_M8_rng_p_691 s_M8_rng_p_693 s_M8_rng_p_698 s_M8_rng_p_701

theorem s_M8_rng_p_703 : FcLB (evalCNF [[16], [0, 15], [11, 18], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_702

theorem s_M8_rng_p_704 : FcLB (evalCNF [[0, 15], [11, 18], [13, 14], [13, 16], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_702

theorem s_M8_rng_p_705 : FcLB (evalCNF [[0, 15], [9, 16], [11, 18], [13, 14], [13, 16], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_703 s_M8_rng_p_704

theorem s_M8_rng_p_706 : FcLB (evalCNF [[0, 15], [2, 9], [9, 16], [11, 18], [13, 14], [13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_705

theorem s_M8_rng_p_707 : FcLB (evalCNF [[13, 14], [13, 16], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_708 : FcLB (evalCNF [[8, 16], [13, 14], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_709 : FcLB (evalCNF [[14, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_51

theorem s_M8_rng_p_710 : FcLB (evalCNF [[13], [14, 15]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_709

theorem s_M8_rng_p_711 : FcLB (evalCNF [[8], [13], [14, 15]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_710

theorem s_M8_rng_p_712 : FcLB (evalCNF [[15], [16], [13, 14]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_684

theorem s_M8_rng_p_713 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  have hn : isNormCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 false = [[15], [16], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 true = [[13, 14], [13, 16], [14, 15]] := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 false = [[14], [16], [8, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [8, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 true = [[8, 15], [8, 16], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [8, 16], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 false = [[13], [15], [8, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 true = [[8, 15], [8, 16], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 false = [[8], [14], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 true = [[8, 16], [13, 14], [13, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [13, 14], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 false = [[8], [13], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [13], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 true = [[8, 15], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_712 rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_707)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_712 rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_707)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_712 rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_707)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_712 rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_707)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_396 rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_399 rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_392)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_711 rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_396 rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_396 rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_4)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_711 rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_714 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_713

theorem s_M8_rng_p_715 : FcLB (evalCNF [[8, 16], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_714

theorem s_M8_rng_p_716 : FcLB (evalCNF [[8, 16], [11, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_715

theorem s_M8_rng_p_717 : FcLB (evalCNF [[2], [8, 16], [11, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_716

theorem s_M8_rng_p_718 : FcLB (evalCNF [[0, 8], [13, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_719 : FcLB (evalCNF [[0, 8], [2, 9], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_720 : FcLB (evalCNF [[0, 8], [13, 16]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_664

theorem s_M8_rng_p_721 : FcLB (evalCNF [[9], [0, 8], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_720

theorem s_M8_rng_p_722 : FcLB (evalCNF [[8], [2, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_659

theorem s_M8_rng_p_723 : FcLB (evalCNF [[0, 8], [2, 9]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_722

theorem s_M8_rng_p_724 : FcLB (evalCNF [[16], [0, 8], [2, 9]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_723

theorem s_M8_rng_p_725 : FcLB (evalCNF [[0, 8]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_278

theorem s_M8_rng_p_726 : FcLB (evalCNF [[16], [0, 8]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_725

theorem s_M8_rng_p_727 : FcLB (evalCNF [[9], [16], [0, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_726

theorem s_M8_rng_p_728 : FcLB (evalCNF [[0, 8], [2, 9], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_718 s_M8_rng_p_719 s_M8_rng_p_721 s_M8_rng_p_724 s_M8_rng_p_727

theorem s_M8_rng_p_729 : FcLB (evalCNF [[14], [0, 8], [2, 9], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_728

theorem s_M8_rng_p_730 : FcLB (evalCNF [[0, 8], [2, 9], [13, 14], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_728

theorem s_M8_rng_p_731 : FcLB (evalCNF [[0, 8], [2, 9], [13, 14], [13, 16], [14, 18], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_729 s_M8_rng_p_730

theorem s_M8_rng_p_732 : FcLB (evalCNF [[0, 8], [2, 9], [11, 18], [13, 14], [13, 16], [14, 18], [8, 9, 16]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_731

theorem s_M8_rng_p_733 : FcLB (evalCNF [[8, 15], [8, 16], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_734 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_735 : FcLB (evalCNF [[14, 15]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_61

theorem s_M8_rng_p_736 : FcLB (evalCNF [[8], [14, 15]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_735

theorem s_M8_rng_p_737 : FcLB (evalCNF [[8], [13], [14, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_736

theorem s_M8_rng_p_738 : FcLB (evalCNF [[14], [16], [8, 15]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_63

theorem s_M8_rng_p_739 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  have hn : isNormCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 false = [[15], [16], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 true = [[13, 14], [13, 16], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 false = [[14], [16], [8, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [8, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 true = [[8, 15], [8, 16], [14, 15]] := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 false = [[13], [15], [8, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 true = [[8, 15], [8, 16], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 false = [[8], [14], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 true = [[8, 16], [13, 14], [13, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [13, 14], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 false = [[8], [13], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [13], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 true = [[8, 15], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_738 rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_733)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_401 rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_393)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_404 rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_737 rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_738 rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_733)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_738 rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_733)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_738 rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_733)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_404 rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_737 rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_404 rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_391)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_740 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_739

theorem s_M8_rng_p_741 : FcLB (evalCNF [[8, 15], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_740

theorem s_M8_rng_p_742 : FcLB (evalCNF [[13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_741

theorem s_M8_rng_p_743 : FcLB (evalCNF [[11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_742

theorem s_M8_rng_p_744 : FcLB (evalCNF [[9], [13, 14], [13, 16], [14, 15]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_707

theorem s_M8_rng_p_745 : FcLB (evalCNF [[9, 16], [13, 14], [13, 16], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_746 : FcLB (evalCNF [[2, 9], [9, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_744 s_M8_rng_p_745

theorem s_M8_rng_p_747 : FcLB (evalCNF [[2, 9], [13, 14], [13, 16], [14, 15], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_746

theorem s_M8_rng_p_748 : FcLB (evalCNF [[2, 9], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_747

theorem s_M8_rng_p_749 : FcLB (evalCNF [[2, 9], [11, 18], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_748

end FcKernel.Certs
