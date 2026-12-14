import FcKernel.CertHelpers
import FcKernel.Certs.W5_rim_p_c0
import FcKernel.Certs.W5_rim_p_c1

namespace FcKernel.Certs

theorem s_W5_rim_p_500 : FcLB (evalCNF [[12, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_116

theorem s_W5_rim_p_501 : FcLB (evalCNF [[10], [12, 14]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_500

theorem s_W5_rim_p_502 : FcLB (evalCNF [[6], [10], [12, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_501

theorem s_W5_rim_p_503 : FcLB (evalCNF [[14], [10, 12]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_148

theorem s_W5_rim_p_504 : FcLB (evalCNF [[9], [14], [10, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_503

theorem s_W5_rim_p_505 : FcLB (evalCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]]) 7 :=
  have hn : isNormCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 6 false = [[9], [14], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[9], [14], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 6 true = [[9, 10], [10, 12], [12, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 9 false = [[6], [10], [12, 14]] := rfl
  have hn0_9 : isNormCNF [[6], [10], [12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 9 true = [[6, 14], [10, 12], [12, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 14], [10, 12], [12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 10 false = [[9], [12], [6, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [12], [6, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 10 true = [[6, 9], [6, 14], [12, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 9], [6, 14], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 12 false = [[10], [14], [6, 9]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [6, 9]] = true := rfl
  have hr1_12 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 12 true = [[6, 9], [6, 14], [9, 10]] := rfl
  have hr0_14 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 14 false = [[6], [12], [9, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 14 true = [[6, 9], [9, 10], [10, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 9], [9, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [6, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_502 rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_273)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_504 rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_494) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_491)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_499 rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_492)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_496 rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_502 rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_494) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_273)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_499 rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_492)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_502 rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_273)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_499 rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_494) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_492)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_496 rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_494) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_499 rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_492)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_506 : FcLB (evalCNF [[6, 9], [6, 14], [10, 12], [12, 14], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_505

theorem s_W5_rim_p_507 : FcLB (evalCNF [[2, 8], [6, 9], [6, 14], [10, 12], [12, 14], [8, 9, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_506

theorem s_W5_rim_p_508 : FcLB (evalCNF [[10], [6, 13], [6, 14], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_289

theorem s_W5_rim_p_509 : FcLB (evalCNF [[6, 13], [6, 14], [10, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_289

theorem s_W5_rim_p_510 : FcLB (evalCNF [[6, 13], [6, 14], [8, 10], [10, 12], [12, 13, 14]]) 8 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_508 s_W5_rim_p_509

theorem s_W5_rim_p_511 : FcLB (evalCNF [[2, 8], [6, 13], [6, 14], [8, 10], [10, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_510

theorem s_W5_rim_p_512 : FcLB (evalCNF [[2, 8], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_513 : FcLB (evalCNF [[2, 8], [9, 13], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_514 : FcLB (evalCNF [[8], [10, 12]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_248

theorem s_W5_rim_p_515 : FcLB (evalCNF [[2, 8], [10, 12]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_514

theorem s_W5_rim_p_516 : FcLB (evalCNF [[9], [2, 8], [10, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_515

theorem s_W5_rim_p_517 : FcLB (evalCNF [[9, 13]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_17

theorem s_W5_rim_p_518 : FcLB (evalCNF [[8], [9, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_517

theorem s_W5_rim_p_519 : FcLB (evalCNF [[2, 8], [9, 13]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_518

theorem s_W5_rim_p_520 : FcLB (evalCNF [[10], [2, 8], [9, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_519

theorem s_W5_rim_p_521 : FcLB (evalCNF [[10], [2, 8]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_457

theorem s_W5_rim_p_522 : FcLB (evalCNF [[9], [10], [2, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_521

theorem s_W5_rim_p_523 : FcLB (evalCNF [[2, 8], [9, 13], [10, 12], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_512 s_W5_rim_p_513 s_W5_rim_p_516 s_W5_rim_p_520 s_W5_rim_p_522

theorem s_W5_rim_p_524 : FcLB (evalCNF [[2, 8], [10, 12], [6, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_523

theorem s_W5_rim_p_525 : FcLB (evalCNF [[2, 8], [6, 14], [6, 9, 13], [8, 9, 10]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_526 : FcLB (evalCNF [[6, 14], [13, 14], [6, 9, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_85

theorem s_W5_rim_p_527 : FcLB (evalCNF [[8], [6, 14], [13, 14], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_526

theorem s_W5_rim_p_528 : FcLB (evalCNF [[2, 8], [6, 14], [13, 14], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_527

theorem s_W5_rim_p_529 : FcLB (evalCNF [[10], [2, 8], [6, 14], [13, 14], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_528

theorem s_W5_rim_p_530 : FcLB (evalCNF [[6, 14], [10, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_531 : FcLB (evalCNF [[9, 10], [10, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_532 : FcLB (evalCNF [[9], [12], [6, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_329

theorem s_W5_rim_p_533 : FcLB (evalCNF [[12, 14]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_19

theorem s_W5_rim_p_534 : FcLB (evalCNF [[6], [12, 14]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_533

theorem s_W5_rim_p_535 : FcLB (evalCNF [[6], [10], [12, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_534

theorem s_W5_rim_p_536 : FcLB (evalCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]]) 7 :=
  have hn : isNormCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 6 false = [[9], [14], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[9], [14], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 6 true = [[9, 10], [10, 12], [12, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 9 false = [[6], [10], [12, 14]] := rfl
  have hn0_9 : isNormCNF [[6], [10], [12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 9 true = [[6, 14], [10, 12], [12, 14]] := rfl
  have hr0_10 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 10 false = [[9], [12], [6, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [12], [6, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 10 true = [[6, 9], [6, 14], [12, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 9], [6, 14], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 12 false = [[10], [14], [6, 9]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [6, 9]] = true := rfl
  have hr1_12 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 12 true = [[6, 9], [6, 14], [9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 9], [6, 14], [9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 14 false = [[6], [12], [9, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 14 true = [[6, 9], [9, 10], [10, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 9], [9, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [6, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_535 rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_530)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_532 rfl (le_of_ble rfl) s_W5_rim_p_494) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_494) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_494)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_499 rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_492)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_496 rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_535 rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_494) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_530)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_535 rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_530)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_535 rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_530)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_532 rfl (le_of_ble rfl) s_W5_rim_p_494) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_494) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_494)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_496 rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_494) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_496 rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_492) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_493)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_537 : FcLB (evalCNF [[6, 14], [9, 10], [10, 12], [6, 9, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_536

theorem s_W5_rim_p_538 : FcLB (evalCNF [[2], [6, 14], [9, 10], [10, 12], [6, 9, 13], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_537

theorem s_W5_rim_p_539 : FcLB (evalCNF [[6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_537

theorem s_W5_rim_p_540 : FcLB (evalCNF [[2, 8], [10, 12], [12, 13], [8, 9, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_541 : FcLB (evalCNF [[2, 8], [10, 12], [8, 9, 10], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_540

theorem s_W5_rim_p_542 : FcLB (evalCNF [[2, 8], [9, 13]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_465

theorem s_W5_rim_p_543 : FcLB (evalCNF [[10], [2, 8], [9, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_542

theorem s_W5_rim_p_544 : FcLB (evalCNF [[8], [10, 12]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_148

theorem s_W5_rim_p_545 : FcLB (evalCNF [[2, 8], [10, 12]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_544

theorem s_W5_rim_p_546 : FcLB (evalCNF [[9], [2, 8], [10, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_545

theorem s_W5_rim_p_547 : FcLB (evalCNF [[9], [10], [2, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_458

theorem s_W5_rim_p_548 : FcLB (evalCNF [[2, 8], [9, 13], [10, 12], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_513 s_W5_rim_p_512 s_W5_rim_p_543 s_W5_rim_p_546 s_W5_rim_p_547

theorem s_W5_rim_p_549 : FcLB (evalCNF [[14], [2, 8], [9, 13], [10, 12], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_548

theorem s_W5_rim_p_550 : FcLB (evalCNF [[6, 14], [10, 12], [6, 9, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_488

theorem s_W5_rim_p_551 : FcLB (evalCNF [[8], [6, 14], [10, 12], [6, 9, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_550

theorem s_W5_rim_p_552 : FcLB (evalCNF [[6], [2, 8], [10, 12], [12, 13], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_540

theorem s_W5_rim_p_553 : FcLB (evalCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]]) 11 :=
  have hn : isNormCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 2 false = [[8], [6, 14], [10, 12], [6, 9, 13], [12, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[8], [6, 14], [10, 12], [6, 9, 13], [12, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 2 true = [[6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 6 false = [[14], [2, 8], [9, 13], [10, 12], [8, 9, 10]] := rfl
  have hn0_6 : isNormCNF [[14], [2, 8], [9, 13], [10, 12], [8, 9, 10]] = true := rfl
  have hr1_6 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 6 true = [[2, 8], [10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[2, 8], [10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 8 false = [[2], [6, 14], [9, 10], [10, 12], [6, 9, 13], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[2], [6, 14], [9, 10], [10, 12], [6, 9, 13], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 8 true = [[6, 14], [10, 12], [6, 9, 13], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [10, 12], [6, 9, 13], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 9 false = [[2, 8], [6, 13], [6, 14], [8, 10], [10, 12], [12, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[2, 8], [6, 13], [6, 14], [8, 10], [10, 12], [12, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 9 true = [[2, 8], [6, 14], [10, 12], [12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[2, 8], [6, 14], [10, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 10 false = [[12], [2, 8], [6, 14], [8, 9], [6, 9, 13]] := rfl
  have hn0_10 : isNormCNF [[12], [2, 8], [6, 14], [8, 9], [6, 9, 13]] = true := rfl
  have hr1_10 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 10 true = [[2, 8], [6, 14], [6, 9, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 8], [6, 14], [6, 9, 13], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 12 false = [[10], [2, 8], [6, 14], [13, 14], [6, 9, 13]] := rfl
  have hr1_12 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 12 true = [[2, 8], [6, 14], [6, 9, 13], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[2, 8], [6, 14], [6, 9, 13], [8, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 13 false = [[2, 8], [6, 9], [6, 14], [10, 12], [12, 14], [8, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[2, 8], [6, 9], [6, 14], [10, 12], [12, 14], [8, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 13 true = [[2, 8], [6, 14], [10, 12], [8, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[2, 8], [6, 14], [10, 12], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 14 false = [[6], [2, 8], [10, 12], [12, 13], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [2, 8], [10, 12], [12, 13], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [12, 13, 14]] 14 true = [[2, 8], [10, 12], [6, 9, 13], [8, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[2, 8], [10, 12], [6, 9, 13], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [2, 6, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_539) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km4 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_539) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_539) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_539) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_539)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_539) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_551) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_539) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_539)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km5 hn hn0_10 hr1_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_541 rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km6 hn hn1_6 hr1_6 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_525 rfl (le_of_ble rfl) s_W5_rim_p_529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_507) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km5 hn hn0_14 hr1_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_541 rfl (le_of_ble rfl) s_W5_rim_p_549) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_524)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km3 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_507) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km3 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_538) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_524)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km3 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_507) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_511) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_524)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km6 hn hn0_10 hr0_10 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_525 rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_507) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_507) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_507) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_490)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_552 rfl (le_of_ble rfl) s_W5_rim_p_524) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_524) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_490) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_524)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_507) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km5 hn hn0_14 hr1_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_525 rfl (le_of_ble rfl) s_W5_rim_p_529) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_524)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_507) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_524) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_507) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_524)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_554 : FcLB (evalCNF [[2, 8], [6, 14], [10, 12], [6, 9, 13], [8, 9, 10], [5, 12, 13, 14]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_553

theorem s_W5_rim_p_555 : FcLB (evalCNF [[2, 8], [10, 12], [1, 6, 14], [6, 9, 13], [8, 9, 10], [5, 12, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_554

theorem s_W5_rim_p_556 : FcLB (evalCNF [[9, 11]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_0

theorem s_W5_rim_p_557 : FcLB (evalCNF [[9], [11]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_155

theorem s_W5_rim_p_558 : FcLB (evalCNF [[9], [10]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_431

theorem s_W5_rim_p_559 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 false = [[10], [11]] := rfl
  have hn0_9 : isNormCNF [[10], [11]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 true = [[10, 11]] := rfl
  have hn1_9 : isNormCNF [[10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 false = [[9], [11]] := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 true = [[9, 11]] := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 false = [[9], [10]] := rfl
  have hn0_11 : isNormCNF [[9], [10]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 true = [[9, 10]] := rfl
  have hn1_11 : isNormCNF [[9, 10]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_557) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_556) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_557) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_556)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_558) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_409) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_558) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_409)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_557) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_557) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_556) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_556)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_560 : FcLB (evalCNF [[9, 10], [10, 11], [9, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_559

theorem s_W5_rim_p_561 : FcLB (evalCNF [[14], [9, 10], [10, 11], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_560

theorem s_W5_rim_p_562 : FcLB (evalCNF [[9, 10], [10, 11], [13, 14], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_560

theorem s_W5_rim_p_563 : FcLB (evalCNF [[1, 14], [9, 10], [10, 11], [13, 14], [9, 11, 13]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_561 s_W5_rim_p_562

theorem s_W5_rim_p_564 : FcLB (evalCNF [[1, 14], [9, 10], [10, 11], [5, 13, 14], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_563

theorem s_W5_rim_p_565 : FcLB (evalCNF [[5, 13], [9, 10], [10, 11], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_560

theorem s_W5_rim_p_566 : FcLB (evalCNF [[1], [5, 13], [9, 10], [10, 11], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_565

theorem s_W5_rim_p_567 : FcLB (evalCNF [[1, 6], [5, 13], [6, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_568 : FcLB (evalCNF [[1, 6], [5, 13], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_567

theorem s_W5_rim_p_569 : FcLB (evalCNF [[9, 10], [10, 11], [6, 9, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_559

theorem s_W5_rim_p_570 : FcLB (evalCNF [[1, 6], [9, 10], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_569

theorem s_W5_rim_p_571 : FcLB (evalCNF [[5], [1, 6], [9, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_570

theorem s_W5_rim_p_572 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_W5_rim_p_573 : FcLB (evalCNF [[5, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_572

theorem s_W5_rim_p_574 : FcLB (evalCNF [[1], [5, 13]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_573

theorem s_W5_rim_p_575 : FcLB (evalCNF [[1, 6], [5, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_574

theorem s_W5_rim_p_576 : FcLB (evalCNF [[10], [1, 6], [5, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_575

theorem s_W5_rim_p_577 : FcLB (evalCNF [[1, 6], [5, 13], [9, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_576

theorem s_W5_rim_p_578 : FcLB (evalCNF [[1, 6], [5, 13], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_579 : FcLB (evalCNF [[10], [1, 6], [5, 13], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_578

theorem s_W5_rim_p_580 : FcLB (evalCNF [[9, 10], [10, 11], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_434

theorem s_W5_rim_p_581 : FcLB (evalCNF [[1, 6], [9, 10], [10, 11], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_580

theorem s_W5_rim_p_582 : FcLB (evalCNF [[9, 10], [10, 11], [6, 9, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_433

theorem s_W5_rim_p_583 : FcLB (evalCNF [[9, 10], [10, 11], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_582

theorem s_W5_rim_p_584 : FcLB (evalCNF [[5, 13], [9, 10], [10, 11], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_583

theorem s_W5_rim_p_585 : FcLB (evalCNF [[5, 13]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_17

theorem s_W5_rim_p_586 : FcLB (evalCNF [[6], [5, 13]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_585

theorem s_W5_rim_p_587 : FcLB (evalCNF [[1, 6], [5, 13]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_586

theorem s_W5_rim_p_588 : FcLB (evalCNF [[9], [1, 6], [5, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_587

theorem s_W5_rim_p_589 : FcLB (evalCNF [[9], [11], [1, 6], [5, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_588

theorem s_W5_rim_p_590 : FcLB (evalCNF [[10], [1, 6], [5, 13], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_567

theorem s_W5_rim_p_591 : FcLB (evalCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 1 false = [[6], [5, 13], [9, 10], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[6], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 1 true = [[5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 5 false = [[13], [1, 6], [9, 10], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[13], [1, 6], [9, 10], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 5 true = [[1, 6], [9, 10], [10, 11], [6, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [9, 10], [10, 11], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 6 false = [[1], [5, 13], [9, 10], [10, 11], [9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [5, 13], [9, 10], [10, 11], [9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 6 true = [[5, 13], [9, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[5, 13], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 9 false = [[10], [1, 6], [5, 13], [6, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [1, 6], [5, 13], [6, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 9 true = [[1, 6], [5, 13], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [5, 13], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 10 false = [[9], [11], [1, 6], [5, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [1, 6], [5, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 10 true = [[1, 6], [5, 13], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 11 false = [[10], [1, 6], [5, 13], [6, 9, 13]] := rfl
  have hr1_11 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 11 true = [[1, 6], [5, 13], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [5, 13], [9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 13 false = [[5], [1, 6], [9, 10], [10, 11], [6, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[5], [1, 6], [9, 10], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 13 true = [[1, 6], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [1, 5, 6, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_584) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_581) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_584) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_584) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_584) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_584)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_584) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_568) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_584) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_568)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_584) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km4 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_584)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_581)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km3 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_581) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_581) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_581)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_581) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_568) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_581) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_568)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km3 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_581) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_581)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_581)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_568)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_566) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_566)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_568) (fg_km6 hn hn1_9 hr1_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_589 rfl (le_of_ble rfl) s_W5_rim_p_568) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_568)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km6 hn hn1_9 hr1_9 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_577 rfl (le_of_ble rfl) s_W5_rim_p_579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km6 hn hn0_10 hr0_10 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_577 rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_568)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_568) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_568)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_571)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_592 : FcLB (evalCNF [[13, 14], [1, 6, 14], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_283

theorem s_W5_rim_p_593 : FcLB (evalCNF [[1, 6, 14], [5, 13, 14], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_592

theorem s_W5_rim_p_594 : FcLB (evalCNF [[1, 6, 14], [5, 13, 14], [6, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_593

theorem s_W5_rim_p_595 : FcLB (evalCNF [[14], [9, 10], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_569

theorem s_W5_rim_p_596 : FcLB (evalCNF [[6, 14], [9, 10], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_569

theorem s_W5_rim_p_597 : FcLB (evalCNF [[5, 14], [6, 14], [9, 10], [10, 11], [6, 9, 11]]) 8 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_595 s_W5_rim_p_596

theorem s_W5_rim_p_598 : FcLB (evalCNF [[5, 14], [9, 10], [10, 11], [1, 6, 14], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_597

theorem s_W5_rim_p_599 : FcLB (evalCNF [[6, 13], [1, 6, 14], [5, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_278

theorem s_W5_rim_p_600 : FcLB (evalCNF [[10], [6, 13], [1, 6, 14], [5, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_599

theorem s_W5_rim_p_601 : FcLB (evalCNF [[9, 10], [10, 11], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_569

theorem s_W5_rim_p_602 : FcLB (evalCNF [[5, 13], [9, 10], [10, 11], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_601

theorem s_W5_rim_p_603 : FcLB (evalCNF [[9, 10], [10, 11], [5, 13, 14], [6, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_602

theorem s_W5_rim_p_604 : FcLB (evalCNF [[9, 10], [10, 11], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_560

theorem s_W5_rim_p_605 : FcLB (evalCNF [[6, 14], [9, 10], [10, 11], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_604

theorem s_W5_rim_p_606 : FcLB (evalCNF [[9, 10], [10, 11], [1, 6, 14], [6, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_605

theorem s_W5_rim_p_607 : FcLB (evalCNF [[6, 14], [5, 13, 14], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_26

theorem s_W5_rim_p_608 : FcLB (evalCNF [[1, 6, 14], [5, 13, 14], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_607

theorem s_W5_rim_p_609 : FcLB (evalCNF [[13, 14], [1, 6, 14], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_283

theorem s_W5_rim_p_610 : FcLB (evalCNF [[1, 6, 14], [5, 13, 14], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_609

theorem s_W5_rim_p_611 : FcLB (evalCNF [[10], [1, 6, 14], [5, 13, 14], [6, 11, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_610

theorem s_W5_rim_p_612 : FcLB (evalCNF [[6, 14], [13, 14], [6, 9, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_25

theorem s_W5_rim_p_613 : FcLB (evalCNF [[6, 14], [5, 13, 14], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_612

theorem s_W5_rim_p_614 : FcLB (evalCNF [[1, 6, 14], [5, 13, 14], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_613

theorem s_W5_rim_p_615 : FcLB (evalCNF [[10], [1, 6, 14], [5, 13, 14], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_593

theorem s_W5_rim_p_616 : FcLB (evalCNF [[10], [6, 14], [13, 14], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_86

theorem s_W5_rim_p_617 : FcLB (evalCNF [[6, 14], [13, 14], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_526

theorem s_W5_rim_p_618 : FcLB (evalCNF [[14], [9, 10], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_582

theorem s_W5_rim_p_619 : FcLB (evalCNF [[10], [6, 14], [13, 14], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_526

theorem s_W5_rim_p_620 : FcLB (evalCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]]) 8 :=
  have hn : isNormCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 6 false = [[14], [9, 10], [10, 11], [9, 11, 13]] := rfl
  have hr1_6 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 6 true = [[9, 10], [10, 11], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 11], [13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 9 false = [[10], [6, 14], [13, 14], [6, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [6, 14], [13, 14], [6, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 9 true = [[6, 14], [10, 11], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 14], [10, 11], [13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 10 false = [[9], [11], [6, 14], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [6, 14], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 10 true = [[6, 14], [13, 14], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 14], [13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 11 false = [[10], [6, 14], [13, 14], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 14], [13, 14], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 11 true = [[6, 14], [9, 10], [13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [9, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 13 false = [[14], [9, 10], [10, 11], [6, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[14], [9, 10], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 13 true = [[6, 14], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [9, 10], [10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 14 false = [[6], [13], [9, 10], [10, 11]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [9, 10], [10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 14 true = [[9, 10], [10, 11], [6, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [10, 11], [6, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km3 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km3 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km3 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_617) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_617) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_617)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km3 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_617) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_617) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_617)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_617) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_617) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_617)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583) (fg_km4 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_621 : FcLB (evalCNF [[6, 14], [9, 10], [10, 11], [5, 13, 14], [6, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_620

theorem s_W5_rim_p_622 : FcLB (evalCNF [[10], [6, 14], [13, 14], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_26

theorem s_W5_rim_p_623 : FcLB (evalCNF [[6, 14], [13, 14], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_612

theorem s_W5_rim_p_624 : FcLB (evalCNF [[10], [6, 14], [13, 14], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_612

theorem s_W5_rim_p_625 : FcLB (evalCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]]) 8 :=
  have hn : isNormCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 6 false = [[14], [9, 10], [10, 11], [9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[14], [9, 10], [10, 11], [9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 6 true = [[9, 10], [10, 11], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 11], [13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 9 false = [[10], [6, 14], [13, 14], [6, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [6, 14], [13, 14], [6, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 9 true = [[6, 14], [10, 11], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 14], [10, 11], [13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 10 false = [[9], [11], [6, 14], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [6, 14], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 10 true = [[6, 14], [13, 14], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 14], [13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 11 false = [[10], [6, 14], [13, 14], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 14], [13, 14], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 11 true = [[6, 14], [9, 10], [13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [9, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 13 false = [[14], [9, 10], [10, 11], [6, 9, 11]] := rfl
  have hr1_13 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 13 true = [[6, 14], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [9, 10], [10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 14 false = [[6], [13], [9, 10], [10, 11]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [9, 10], [10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 14 true = [[9, 10], [10, 11], [6, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [10, 11], [6, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_623) (fg_km4 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_623) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_624) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_435)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km3 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_580)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km3 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_624) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_622) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_580)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_624) (fg_km3 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_623) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_623) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_623)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_623)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_623) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_580) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_623) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_623)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_624) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_624) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_580) (fg_km4 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_580) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_580)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_580)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_626 : FcLB (evalCNF [[9, 10], [10, 11], [13, 14], [1, 6, 14], [6, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_625

theorem s_W5_rim_p_627 : FcLB (evalCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]]) 11 :=
  have hn : isNormCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 1 false = [[6, 14], [9, 10], [10, 11], [5, 13, 14], [6, 9, 11, 13]] := rfl
  have hn0_1 : isNormCNF [[6, 14], [9, 10], [10, 11], [5, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr1_1 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 1 true = [[9, 10], [10, 11], [5, 13, 14], [6, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[9, 10], [10, 11], [5, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 5 false = [[9, 10], [10, 11], [13, 14], [1, 6, 14], [6, 9, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[9, 10], [10, 11], [13, 14], [1, 6, 14], [6, 9, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 5 true = [[9, 10], [10, 11], [1, 6, 14], [6, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[9, 10], [10, 11], [1, 6, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 6 false = [[1, 14], [9, 10], [10, 11], [5, 13, 14], [9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1, 14], [9, 10], [10, 11], [5, 13, 14], [9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 6 true = [[9, 10], [10, 11], [5, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 11], [5, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 9 false = [[10], [1, 6, 14], [5, 13, 14], [6, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [1, 6, 14], [5, 13, 14], [6, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 9 true = [[10, 11], [1, 6, 14], [5, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [1, 6, 14], [5, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 10 false = [[9], [11], [1, 6, 14], [5, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [1, 6, 14], [5, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 10 true = [[1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 11 false = [[10], [1, 6, 14], [5, 13, 14], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [1, 6, 14], [5, 13, 14], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 11 true = [[9, 10], [1, 6, 14], [5, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [1, 6, 14], [5, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 13 false = [[5, 14], [9, 10], [10, 11], [1, 6, 14], [6, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[5, 14], [9, 10], [10, 11], [1, 6, 14], [6, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 13 true = [[9, 10], [10, 11], [1, 6, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [10, 11], [1, 6, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 14 false = [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 9, 11, 13]] 14 true = [[9, 10], [10, 11], [6, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [10, 11], [6, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [1, 5, 6, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_606) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_606)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W5_rim_p_621) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km4 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_611) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_621) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_611) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_621) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_594) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_603) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_594)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_621) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_621) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_603) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_603)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_621) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_603)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W5_rim_p_621) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591) (fg_km4 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_606) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_606) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_594) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_606) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_594)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_606) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_606) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_626) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_606) (fg_km4 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_611) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_594) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_594)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_615) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_564) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_564)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_611) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_594) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_9 hr1_9 hr0_10 hr0_9 rfl (Or.inr ⟨rfl, hn0_10, rfl⟩) (Or.inr ⟨rfl, hn1_9, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_608) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_594)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_611) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_611) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_615) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_9 hr1_9 hr1_11 hr0_9 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn1_9, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_611) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_611) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_611) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_615) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_10 hr0_10 hr1_11 hr1_10 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn0_10, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_614) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_594) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_594)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_594) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_594)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591) (fg_km4 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_594) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_594)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_615) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_598)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_615) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_598) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_591) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_598)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_628 : FcLB (evalCNF [[10, 11], [1, 6, 14], [5, 13, 14], [8, 9, 10], [6, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_627

theorem s_W5_rim_p_629 : FcLB (evalCNF [[2, 8], [10, 11], [1, 6, 14], [5, 13, 14], [8, 9, 10], [6, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_628

theorem s_W5_rim_p_630 : FcLB (evalCNF [[5, 14], [10, 11], [1, 6, 14], [6, 9, 11], [8, 9, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_598

theorem s_W5_rim_p_631 : FcLB (evalCNF [[6, 14], [11, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_632 : FcLB (evalCNF [[9], [6, 14], [11, 12], [12, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_631

theorem s_W5_rim_p_633 : FcLB (evalCNF [[6, 14], [11, 12], [12, 14], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_634 : FcLB (evalCNF [[6, 14], [8, 9], [11, 12], [12, 14], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_632 s_W5_rim_p_633

theorem s_W5_rim_p_635 : FcLB (evalCNF [[6, 14], [8, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_636 : FcLB (evalCNF [[6, 14], [11, 12], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_637 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_387

theorem s_W5_rim_p_638 : FcLB (evalCNF [[6], [8, 9]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_637

theorem s_W5_rim_p_639 : FcLB (evalCNF [[6, 14], [8, 9]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_638

theorem s_W5_rim_p_640 : FcLB (evalCNF [[11], [6, 14], [8, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_639

theorem s_W5_rim_p_641 : FcLB (evalCNF [[6], [11, 12]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_117

theorem s_W5_rim_p_642 : FcLB (evalCNF [[6, 14], [11, 12]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_641

theorem s_W5_rim_p_643 : FcLB (evalCNF [[9], [6, 14], [11, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_642

theorem s_W5_rim_p_644 : FcLB (evalCNF [[9], [6, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_60

theorem s_W5_rim_p_645 : FcLB (evalCNF [[9], [11], [6, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_644

theorem s_W5_rim_p_646 : FcLB (evalCNF [[6, 14], [8, 9], [11, 12], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_635 s_W5_rim_p_636 s_W5_rim_p_640 s_W5_rim_p_643 s_W5_rim_p_645

theorem s_W5_rim_p_647 : FcLB (evalCNF [[6, 14], [8, 9], [11, 12], [5, 12, 14], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_634 s_W5_rim_p_646

theorem s_W5_rim_p_648 : FcLB (evalCNF [[8, 9], [11, 12], [1, 6, 14], [5, 12, 14], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_647

theorem s_W5_rim_p_649 : FcLB (evalCNF [[14], [9, 10], [9, 11], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_393

theorem s_W5_rim_p_650 : FcLB (evalCNF [[9, 10], [9, 11], [12, 14], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_393

theorem s_W5_rim_p_651 : FcLB (evalCNF [[1, 14], [9, 10], [9, 11], [12, 14], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_649 s_W5_rim_p_650

theorem s_W5_rim_p_652 : FcLB (evalCNF [[1, 14], [9, 10], [9, 11], [5, 12, 14], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_651

theorem s_W5_rim_p_653 : FcLB (evalCNF [[1, 14], [9, 11], [5, 12, 14], [8, 9, 10], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_652

theorem s_W5_rim_p_654 : FcLB (evalCNF [[6, 9], [6, 14], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_655 : FcLB (evalCNF [[6, 9], [6, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_656 : FcLB (evalCNF [[6, 9], [9, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_657 : FcLB (evalCNF [[9], [12], [6, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_644

theorem s_W5_rim_p_658 : FcLB (evalCNF [[6, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_59

theorem s_W5_rim_p_659 : FcLB (evalCNF [[14], [6, 9]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_658

theorem s_W5_rim_p_660 : FcLB (evalCNF [[10], [14], [6, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_659

theorem s_W5_rim_p_661 : FcLB (evalCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]]) 7 :=
  have hn : isNormCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 6 false = [[9], [14], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[9], [14], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 6 true = [[9, 10], [10, 12], [12, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 9 false = [[6], [10], [12, 14]] := rfl
  have hn0_9 : isNormCNF [[6], [10], [12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 9 true = [[6, 14], [10, 12], [12, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 14], [10, 12], [12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 10 false = [[9], [12], [6, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [12], [6, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 10 true = [[6, 9], [6, 14], [12, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 9], [6, 14], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 12 false = [[10], [14], [6, 9]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [6, 9]] = true := rfl
  have hr1_12 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 12 true = [[6, 9], [6, 14], [9, 10]] := rfl
  have hr0_14 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 14 false = [[6], [12], [9, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 14 true = [[6, 9], [9, 10], [10, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 9], [9, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [6, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_504 rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_491)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_504 rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_491)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_660 rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_654)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_504 rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_656) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_491) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_491)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_657 rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_655)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_660 rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_654)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_502 rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_656) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_273) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_273)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_660 rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_654)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_657 rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_656) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_655)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_660 rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_656) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_654)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_662 : FcLB (evalCNF [[6, 9], [9, 10], [10, 12], [12, 14], [1, 6, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_661

theorem s_W5_rim_p_663 : FcLB (evalCNF [[6, 9], [9, 10], [10, 12], [1, 6, 14], [5, 12, 14]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_662

theorem s_W5_rim_p_664 : FcLB (evalCNF [[6, 9], [10, 12], [1, 6, 14], [5, 12, 14], [8, 9, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_663

theorem s_W5_rim_p_665 : FcLB (evalCNF [[6, 11], [6, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_666 : FcLB (evalCNF [[10], [6, 11], [6, 14], [12, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_665

theorem s_W5_rim_p_667 : FcLB (evalCNF [[6, 11], [6, 14], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_668 : FcLB (evalCNF [[6, 11], [6, 14], [8, 10], [12, 14], [10, 11, 12]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_666 s_W5_rim_p_667

theorem s_W5_rim_p_669 : FcLB (evalCNF [[8, 10], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_670 : FcLB (evalCNF [[6, 11], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_671 : FcLB (evalCNF [[8, 10]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_224

theorem s_W5_rim_p_672 : FcLB (evalCNF [[12], [8, 10]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_671

theorem s_W5_rim_p_673 : FcLB (evalCNF [[8, 10], [12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_672

theorem s_W5_rim_p_674 : FcLB (evalCNF [[11], [8, 10], [12, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_673

theorem s_W5_rim_p_675 : FcLB (evalCNF [[6, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_59

theorem s_W5_rim_p_676 : FcLB (evalCNF [[12], [6, 11]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_675

theorem s_W5_rim_p_677 : FcLB (evalCNF [[6, 11], [12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_676

theorem s_W5_rim_p_678 : FcLB (evalCNF [[10], [6, 11], [12, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_677

theorem s_W5_rim_p_679 : FcLB (evalCNF [[10], [11], [12, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_501

theorem s_W5_rim_p_680 : FcLB (evalCNF [[6, 11], [8, 10], [12, 14], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_669 s_W5_rim_p_670 s_W5_rim_p_674 s_W5_rim_p_678 s_W5_rim_p_679

theorem s_W5_rim_p_681 : FcLB (evalCNF [[6, 11], [8, 10], [12, 14], [1, 6, 14], [10, 11, 12]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_668 s_W5_rim_p_680

theorem s_W5_rim_p_682 : FcLB (evalCNF [[6, 11], [8, 10], [1, 6, 14], [5, 12, 14], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_681

theorem s_W5_rim_p_683 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 false = [[10], [11]] := rfl
  have hn0_9 : isNormCNF [[10], [11]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 true = [[10, 11]] := rfl
  have hn1_9 : isNormCNF [[10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 false = [[9], [11]] := rfl
  have hn0_10 : isNormCNF [[9], [11]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 true = [[9, 11]] := rfl
  have hn1_10 : isNormCNF [[9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 false = [[9], [10]] := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 true = [[9, 10]] := rfl
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_557) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_556) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_557) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_556)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_558) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_409) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_558) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_409)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_558) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_409) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_558) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_409)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_684 : FcLB (evalCNF [[9, 11], [10, 11], [8, 9, 10]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_683

theorem s_W5_rim_p_685 : FcLB (evalCNF [[9, 11], [8, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_684

theorem s_W5_rim_p_686 : FcLB (evalCNF [[6, 9, 11], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_685

theorem s_W5_rim_p_687 : FcLB (evalCNF [[6, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_686

theorem s_W5_rim_p_688 : FcLB (evalCNF [[1, 6, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_687

theorem s_W5_rim_p_689 : FcLB (evalCNF [[8, 9], [11, 12], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_690 : FcLB (evalCNF [[1, 6], [8, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_691 : FcLB (evalCNF [[9], [11, 12]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1

theorem s_W5_rim_p_692 : FcLB (evalCNF [[8, 9], [11, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_691

theorem s_W5_rim_p_693 : FcLB (evalCNF [[6], [8, 9], [11, 12]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_692

theorem s_W5_rim_p_694 : FcLB (evalCNF [[9], [1, 6]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_310

theorem s_W5_rim_p_695 : FcLB (evalCNF [[1, 6], [8, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_694

theorem s_W5_rim_p_696 : FcLB (evalCNF [[11], [1, 6], [8, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_695

theorem s_W5_rim_p_697 : FcLB (evalCNF [[11], [8, 9]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_637

theorem s_W5_rim_p_698 : FcLB (evalCNF [[6], [11], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_697

theorem s_W5_rim_p_699 : FcLB (evalCNF [[1, 6], [8, 9], [11, 12], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_689 s_W5_rim_p_690 s_W5_rim_p_693 s_W5_rim_p_696 s_W5_rim_p_698

theorem s_W5_rim_p_700 : FcLB (evalCNF [[1, 6], [5, 12], [8, 9], [11, 12], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_699

theorem s_W5_rim_p_701 : FcLB (evalCNF [[9, 11], [8, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_441

theorem s_W5_rim_p_702 : FcLB (evalCNF [[5, 12], [9, 11], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_701

theorem s_W5_rim_p_703 : FcLB (evalCNF [[1], [5, 12], [9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_702

theorem s_W5_rim_p_704 : FcLB (evalCNF [[6, 11], [8, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_705 : FcLB (evalCNF [[5, 12], [8, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_706 : FcLB (evalCNF [[6, 11]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_0

theorem s_W5_rim_p_707 : FcLB (evalCNF [[10], [6, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_706

theorem s_W5_rim_p_708 : FcLB (evalCNF [[6, 11], [8, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_707

theorem s_W5_rim_p_709 : FcLB (evalCNF [[12], [6, 11], [8, 10]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_708

theorem s_W5_rim_p_710 : FcLB (evalCNF [[5, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_572

theorem s_W5_rim_p_711 : FcLB (evalCNF [[10], [5, 12]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_710

theorem s_W5_rim_p_712 : FcLB (evalCNF [[5, 12], [8, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_711

theorem s_W5_rim_p_713 : FcLB (evalCNF [[11], [5, 12], [8, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_712

theorem s_W5_rim_p_714 : FcLB (evalCNF [[11], [8, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_671

theorem s_W5_rim_p_715 : FcLB (evalCNF [[11], [12], [8, 10]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_714

theorem s_W5_rim_p_716 : FcLB (evalCNF [[5, 12], [6, 11], [8, 10], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_704 s_W5_rim_p_705 s_W5_rim_p_709 s_W5_rim_p_713 s_W5_rim_p_715

theorem s_W5_rim_p_717 : FcLB (evalCNF [[1, 6], [5, 12], [6, 11], [8, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_716

theorem s_W5_rim_p_718 : FcLB (evalCNF [[1, 6], [6, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_719 : FcLB (evalCNF [[12], [1, 6], [6, 9], [9, 10]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_718

theorem s_W5_rim_p_720 : FcLB (evalCNF [[1, 6], [6, 9], [9, 10], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_721 : FcLB (evalCNF [[1, 6], [5, 12], [6, 9], [9, 10], [10, 12]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_719 s_W5_rim_p_720

theorem s_W5_rim_p_722 : FcLB (evalCNF [[1, 6], [5, 12], [6, 9], [10, 12], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_721

theorem s_W5_rim_p_723 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 false = [[10], [11]] := rfl
  have hn0_9 : isNormCNF [[10], [11]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 true = [[10, 11]] := rfl
  have hn1_9 : isNormCNF [[10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 false = [[9], [11]] := rfl
  have hn0_10 : isNormCNF [[9], [11]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 true = [[9, 11]] := rfl
  have hn1_10 : isNormCNF [[9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 false = [[9], [10]] := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 true = [[9, 10]] := rfl
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_389) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_389) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_174) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_174)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_391) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_388) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_391) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_388)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_391) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_388) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_391) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_388)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_724 : FcLB (evalCNF [[9, 11], [10, 11], [8, 9, 10]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_723

theorem s_W5_rim_p_725 : FcLB (evalCNF [[10, 11], [6, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_724

theorem s_W5_rim_p_726 : FcLB (evalCNF [[6, 9, 11], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_725

theorem s_W5_rim_p_727 : FcLB (evalCNF [[5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_726

theorem s_W5_rim_p_728 : FcLB (evalCNF [[1, 6], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_686

theorem s_W5_rim_p_729 : FcLB (evalCNF [[1, 6], [5, 12], [6, 9, 11], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_730 : FcLB (evalCNF [[10, 11], [6, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_582

theorem s_W5_rim_p_731 : FcLB (evalCNF [[1, 6], [10, 11], [6, 9, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_730

theorem s_W5_rim_p_732 : FcLB (evalCNF [[5], [1, 6], [10, 11], [6, 9, 11], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_731

theorem s_W5_rim_p_733 : FcLB (evalCNF [[9, 10], [6, 9, 11], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_393

theorem s_W5_rim_p_734 : FcLB (evalCNF [[5, 12], [9, 10], [6, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_733

theorem s_W5_rim_p_735 : FcLB (evalCNF [[1, 6], [5, 12], [9, 10], [6, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_734

theorem s_W5_rim_p_736 : FcLB (evalCNF [[1, 6], [9, 10], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_737 : FcLB (evalCNF [[1, 6], [6, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_736

theorem s_W5_rim_p_738 : FcLB (evalCNF [[12], [1, 6], [6, 9, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_737

theorem s_W5_rim_p_739 : FcLB (evalCNF [[5, 12], [9, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_740 : FcLB (evalCNF [[5, 12], [8, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_739

theorem s_W5_rim_p_741 : FcLB (evalCNF [[6], [5, 12], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_740

theorem s_W5_rim_p_742 : FcLB (evalCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 1 false = [[6], [5, 12], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [5, 12], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 1 true = [[5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_1 : isNormCNF [[5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 5 false = [[12], [1, 6], [6, 9, 11], [8, 9, 10]] := rfl
  have hn0_5 : isNormCNF [[12], [1, 6], [6, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 5 true = [[1, 6], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 6 false = [[1], [5, 12], [9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [5, 12], [9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 6 true = [[5, 12], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[5, 12], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 8 false = [[1, 6], [5, 12], [9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[1, 6], [5, 12], [9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 8 true = [[1, 6], [5, 12], [6, 9, 11], [10, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[1, 6], [5, 12], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 9 false = [[1, 6], [5, 12], [6, 11], [8, 10], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[1, 6], [5, 12], [6, 11], [8, 10], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 9 true = [[1, 6], [5, 12], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [5, 12], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 10 false = [[1, 6], [5, 12], [8, 9], [11, 12], [6, 9, 11]] := rfl
  have hr1_10 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 10 true = [[1, 6], [5, 12], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 12], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 11 false = [[1, 6], [5, 12], [6, 9], [10, 12], [8, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [5, 12], [6, 9], [10, 12], [8, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 11 true = [[1, 6], [5, 12], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [5, 12], [8, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 12 false = [[5], [1, 6], [10, 11], [6, 9, 11], [8, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[5], [1, 6], [10, 11], [6, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 12 true = [[1, 6], [6, 9, 11], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [6, 9, 11], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [1, 5, 6, 8, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_727) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_727) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_727) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_727) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_727) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_727) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_728) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_728) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_728) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_728)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_735) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_703)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_W5_rim_p_735) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_W5_rim_p_735) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_735) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_735) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_729)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_717)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_700)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_722) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_722)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_743 : FcLB (evalCNF [[6, 11], [6, 14], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_744 : FcLB (evalCNF [[6, 11], [12, 14], [1, 6, 14], [10, 11, 12]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_743 s_W5_rim_p_670

theorem s_W5_rim_p_745 : FcLB (evalCNF [[12, 14], [1, 6, 14], [6, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_744

theorem s_W5_rim_p_746 : FcLB (evalCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_745

theorem s_W5_rim_p_747 : FcLB (evalCNF [[12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_726

theorem s_W5_rim_p_748 : FcLB (evalCNF [[5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_747

theorem s_W5_rim_p_749 : FcLB (evalCNF [[6, 14], [9, 10], [12, 14], [6, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_505

end FcKernel.Certs
