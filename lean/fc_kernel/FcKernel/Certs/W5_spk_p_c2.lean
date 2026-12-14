import FcKernel.CertHelpers
import FcKernel.Certs.W5_spk_p_c0
import FcKernel.Certs.W5_spk_p_c1

namespace FcKernel.Certs

theorem s_W5_spk_p_500 : FcLB (evalCNF [[13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_499

theorem s_W5_spk_p_501 : FcLB (evalCNF [[4, 10], [6, 7, 8], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_460

theorem s_W5_spk_p_502 : FcLB (evalCNF [[4, 10], [13, 14], [7, 9, 13], [8, 9, 10]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_503 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hn0_8 : isNormCNF [[7], [9]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hn1_8 : isNormCNF [[7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hn0_9 : isNormCNF [[7], [8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 8]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_473) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_473) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_171) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_473) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_473) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_171) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_171)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_472) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_472) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_471) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_471)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_504 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_503

theorem s_W5_spk_p_505 : FcLB (evalCNF [[7, 9], [6, 7, 8], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_504

theorem s_W5_spk_p_506 : FcLB (evalCNF [[4, 10], [7, 9], [6, 7, 8], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_505

theorem s_W5_spk_p_507 : FcLB (evalCNF [[14], [4, 10], [7, 9], [6, 7, 8], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_506

theorem s_W5_spk_p_508 : FcLB (evalCNF [[7, 8], [7, 9, 13], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_418

theorem s_W5_spk_p_509 : FcLB (evalCNF [[7, 8], [13, 14], [7, 9, 13], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_508

theorem s_W5_spk_p_510 : FcLB (evalCNF [[4, 10], [7, 8], [13, 14], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_509

theorem s_W5_spk_p_511 : FcLB (evalCNF [[4, 10], [7, 8], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_512 : FcLB (evalCNF [[4, 10], [6, 7, 8], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_511

theorem s_W5_spk_p_513 : FcLB (evalCNF [[13], [4, 10], [6, 7, 8], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_512

theorem s_W5_spk_p_514 : FcLB (evalCNF [[7, 8], [13, 14], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_515 : FcLB (evalCNF [[13, 14], [6, 7, 8], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_514

theorem s_W5_spk_p_516 : FcLB (evalCNF [[10], [13, 14], [6, 7, 8], [7, 9, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_515

theorem s_W5_spk_p_517 : FcLB (evalCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]]) 10 :=
  have hn : isNormCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 4 false = [[10], [13, 14], [6, 7, 8], [7, 9, 13]] := rfl
  have hn0_4 : isNormCNF [[10], [13, 14], [6, 7, 8], [7, 9, 13]] = true := rfl
  have hr1_4 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 4 true = [[13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 6 false = [[4, 10], [7, 8], [13, 14], [7, 9, 13], [8, 9, 10]] := rfl
  have hn0_6 : isNormCNF [[4, 10], [7, 8], [13, 14], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr1_6 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 6 true = [[4, 10], [13, 14], [7, 9, 13], [8, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[4, 10], [13, 14], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 7 false = [[4, 10], [6, 8], [9, 13], [13, 14], [8, 9, 10]] := rfl
  have hr1_7 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 7 true = [[4, 10], [13, 14], [8, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[4, 10], [13, 14], [8, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 8 false = [[4, 10], [6, 7], [9, 10], [13, 14], [7, 9, 13]] := rfl
  have hn0_8 : isNormCNF [[4, 10], [6, 7], [9, 10], [13, 14], [7, 9, 13]] = true := rfl
  have hr1_8 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 8 true = [[4, 10], [13, 14], [7, 9, 13]] := rfl
  have hn1_8 : isNormCNF [[4, 10], [13, 14], [7, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 9 false = [[4, 10], [7, 13], [8, 10], [13, 14], [6, 7, 8]] := rfl
  have hn0_9 : isNormCNF [[4, 10], [7, 13], [8, 10], [13, 14], [6, 7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 9 true = [[4, 10], [13, 14], [6, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[4, 10], [13, 14], [6, 7, 8]] = true := rfl
  have hr0_10 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 10 false = [[4], [8, 9], [13, 14], [6, 7, 8], [7, 9, 13]] := rfl
  have hn0_10 : isNormCNF [[4], [8, 9], [13, 14], [6, 7, 8], [7, 9, 13]] = true := rfl
  have hr1_10 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 10 true = [[13, 14], [6, 7, 8], [7, 9, 13]] := rfl
  have hn1_10 : isNormCNF [[13, 14], [6, 7, 8], [7, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 13 false = [[14], [4, 10], [7, 9], [6, 7, 8], [8, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[14], [4, 10], [7, 9], [6, 7, 8], [8, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 13 true = [[4, 10], [6, 7, 8], [8, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[4, 10], [6, 7, 8], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 14 false = [[13], [4, 10], [6, 7, 8], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[13], [4, 10], [6, 7, 8], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] 14 true = [[4, 10], [6, 7, 8], [7, 9, 13], [8, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[4, 10], [6, 7, 8], [7, 9, 13], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [4, 6, 7, 8, 9, 10, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_500) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_500) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_500) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km4 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_478) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_500) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W5_spk_p_500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_500) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_516) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_500) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_500)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_510) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_470)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_490) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_510) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_490) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_510) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_502)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_478) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_510) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_478) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_502)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_507) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_510) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_507) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_502)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_513) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_501) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_513) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_501)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_490) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_470)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_470)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_478) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_470)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_507) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_470)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_470) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_513) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_501)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_490) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_490) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_490) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_478) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_490)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_490) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_490) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_507) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_490)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_490) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_490) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_513) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_501)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_478) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_507) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_495) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_513) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_501)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_478) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_478) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_507) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_513) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_501) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_513) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_501)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_513) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_501) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_507) (fg_km2_d1 hn hr1_14 rfl (le_of_ble rfl) s_W5_spk_p_501)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_518 : FcLB (evalCNF [[9, 10], [10, 12], [12, 13], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_519 : FcLB (evalCNF [[9, 10], [12, 13], [4, 10, 12], [7, 9, 13]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_518 s_W5_spk_p_445

theorem s_W5_spk_p_520 : FcLB (evalCNF [[12, 13], [4, 10, 12], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_519

theorem s_W5_spk_p_521 : FcLB (evalCNF [[4, 10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_520

theorem s_W5_spk_p_522 : FcLB (evalCNF [[12, 13], [6, 7, 8], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_499

theorem s_W5_spk_p_523 : FcLB (evalCNF [[6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_522

theorem s_W5_spk_p_524 : FcLB (evalCNF [[7, 8], [8, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_525 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_526 : FcLB (evalCNF [[8, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_527 : FcLB (evalCNF [[10], [7, 8]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_413

theorem s_W5_spk_p_528 : FcLB (evalCNF [[10], [13], [7, 8]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_527

theorem s_W5_spk_p_529 : FcLB (evalCNF [[7], [8, 10]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_212

theorem s_W5_spk_p_530 : FcLB (evalCNF [[7], [12], [8, 10]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_529

theorem s_W5_spk_p_531 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]]) 7 :=
  have hn : isNormCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 false = [[8], [13], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [13], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 true = [[8, 10], [10, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 false = [[7], [10], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 true = [[7, 13], [10, 12], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 13], [10, 12], [12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 false = [[8], [12], [7, 13]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [7, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 true = [[7, 8], [7, 13], [12, 13]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [7, 13], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 false = [[10], [13], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [13], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 true = [[7, 8], [7, 13], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [7, 13], [8, 10]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 false = [[7], [12], [8, 10]] := rfl
  have hn0_13 : isNormCNF [[7], [12], [8, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 true = [[7, 8], [8, 10], [10, 12]] := rfl
  cnf_first_gate (vs := [7, 8, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_435 rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_424)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_433 rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_528 rfl (le_of_ble rfl) s_W5_spk_p_525) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_525) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_525)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_530 rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_435 rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_435 rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_525) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_424)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_530 rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_528 rfl (le_of_ble rfl) s_W5_spk_p_525) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_525) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_525)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_530 rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_530 rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_525) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_532 : FcLB (evalCNF [[7, 8], [10, 12], [12, 13], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_531

theorem s_W5_spk_p_533 : FcLB (evalCNF [[7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_532

theorem s_W5_spk_p_534 : FcLB (evalCNF [[10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_533

theorem s_W5_spk_p_535 : FcLB (evalCNF [[7, 8], [4, 10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_533

theorem s_W5_spk_p_536 : FcLB (evalCNF [[7, 8], [7, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_537 : FcLB (evalCNF [[7, 13], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_538 : FcLB (evalCNF [[13], [7, 8]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_388

theorem s_W5_spk_p_539 : FcLB (evalCNF [[10], [13], [7, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_538

theorem s_W5_spk_p_540 : FcLB (evalCNF [[7, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_387

theorem s_W5_spk_p_541 : FcLB (evalCNF [[8], [7, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_540

theorem s_W5_spk_p_542 : FcLB (evalCNF [[8], [12], [7, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_541

theorem s_W5_spk_p_543 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]]) 7 :=
  have hn : isNormCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 false = [[8], [13], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [13], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 true = [[8, 10], [10, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 false = [[7], [10], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 true = [[7, 13], [10, 12], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 13], [10, 12], [12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 false = [[8], [12], [7, 13]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [7, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 true = [[7, 8], [7, 13], [12, 13]] := rfl
  have hr0_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 false = [[10], [13], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [13], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 true = [[7, 8], [7, 13], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [7, 13], [8, 10]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 false = [[7], [12], [8, 10]] := rfl
  have hn0_13 : isNormCNF [[7], [12], [8, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 true = [[7, 8], [8, 10], [10, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_429 rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_537) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_427)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_542 rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_536)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_429 rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_427)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_429 rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_427)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_542 rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_537) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_536)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_539 rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_537) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_430 rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_537) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_542 rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_536)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_542 rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_536)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_539 rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_428)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_544 : FcLB (evalCNF [[7, 8], [10, 12], [12, 13], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_543

theorem s_W5_spk_p_545 : FcLB (evalCNF [[7, 8], [12, 13], [4, 10, 12], [7, 9, 13], [8, 9, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_544

theorem s_W5_spk_p_546 : FcLB (evalCNF [[12, 13], [4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_545

set_option maxHeartbeats 4000000 in
theorem s_W5_spk_p_547 : FcLB (evalCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]]) 12 :=
  have hn : isNormCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 4 false = [[10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] := rfl
  have hr1_4 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 4 true = [[6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_4 : isNormCNF [[6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 6 false = [[7, 8], [4, 10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[7, 8], [4, 10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 6 true = [[4, 10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[4, 10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 7 false = [[6, 8], [9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 7 true = [[4, 10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[4, 10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 8 false = [[6, 7], [9, 10], [4, 10, 12], [7, 9, 13], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [9, 10], [4, 10, 12], [7, 9, 13], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 8 true = [[4, 10, 12], [7, 9, 13], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[4, 10, 12], [7, 9, 13], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 9 false = [[7, 13], [8, 10], [4, 10, 12], [6, 7, 8], [12, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[7, 13], [8, 10], [4, 10, 12], [6, 7, 8], [12, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 9 true = [[4, 10, 12], [6, 7, 8], [12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[4, 10, 12], [6, 7, 8], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 10 false = [[4, 12], [8, 9], [6, 7, 8], [7, 9, 13], [12, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[4, 12], [8, 9], [6, 7, 8], [7, 9, 13], [12, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 10 true = [[6, 7, 8], [7, 9, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7, 8], [7, 9, 13], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 12 false = [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 12 true = [[6, 7, 8], [7, 9, 13], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 7, 8], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 13 false = [[7, 9], [12, 14], [4, 10, 12], [6, 7, 8], [8, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[7, 9], [12, 14], [4, 10, 12], [6, 7, 8], [8, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 13 true = [[4, 10, 12], [6, 7, 8], [8, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[4, 10, 12], [6, 7, 8], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 14 false = [[12, 13], [4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[12, 13], [4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 14 true = [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [4, 6, 7, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_523) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_523) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_523) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_523) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_523) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_523) (fg_km4 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_523) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_534) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_523) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_523)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_521) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_411)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_521) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_456)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_521) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_521) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_521) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_535) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_521) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_521)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_411) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_411) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_456) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_411)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_439) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_411) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_439) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_411) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_411) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_423) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_411)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_411) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_411) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_411)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_411) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_411) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_411)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_439) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_456) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_439) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_439)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_423) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_456) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_423) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_456) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_456) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_456)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_456) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_439) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_439) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_423) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_439) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_439) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_439) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_439) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_439)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_423) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_423) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_423) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_398)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_517)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_462) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_546) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_398)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_548 : FcLB (evalCNF [[4, 10, 12], [6, 7, 8], [8, 9, 10], [12, 13, 14], [0, 7, 9, 13]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_547

theorem s_W5_spk_p_549 : FcLB (evalCNF [[4, 10, 12], [6, 7, 8], [12, 13, 14], [0, 7, 9, 13], [3, 8, 9, 10]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_548

theorem s_W5_spk_p_550 : FcLB (evalCNF [[11, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_90

theorem s_W5_spk_p_551 : FcLB (evalCNF [[11], [13]]) 1 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_94

theorem s_W5_spk_p_552 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_W5_spk_p_553 : FcLB (evalCNF [[12], [13]]) 1 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_552

theorem s_W5_spk_p_554 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hn0_11 : isNormCNF [[12], [13]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hn0_13 : isNormCNF [[11], [12]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  have hn1_13 : isNormCNF [[11, 12]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_551) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_550) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_551) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_553) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_553) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_273) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_273)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_551) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_551) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_550) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_550)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_555 : FcLB (evalCNF [[11, 12], [12, 13], [7, 11, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_554

theorem s_W5_spk_p_556 : FcLB (evalCNF [[8], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_555

theorem s_W5_spk_p_557 : FcLB (evalCNF [[7, 8], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_555

theorem s_W5_spk_p_558 : FcLB (evalCNF [[3, 8], [7, 8], [11, 12], [12, 13], [7, 11, 13]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_556 s_W5_spk_p_557

theorem s_W5_spk_p_559 : FcLB (evalCNF [[3, 8], [11, 12], [12, 13], [6, 7, 8], [7, 11, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_558

theorem s_W5_spk_p_560 : FcLB (evalCNF [[3, 8], [11, 12], [6, 7, 8], [7, 11, 13], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_559

theorem s_W5_spk_p_561 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_562 : FcLB (evalCNF [[13], [7, 8], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_561

theorem s_W5_spk_p_563 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_564 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11], [13, 14], [7, 11, 13]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_562 s_W5_spk_p_563

theorem s_W5_spk_p_565 : FcLB (evalCNF [[7, 8], [13, 14], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_566 : FcLB (evalCNF [[7, 8], [10, 11], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_567 : FcLB (evalCNF [[7], [13, 14]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_56

theorem s_W5_spk_p_568 : FcLB (evalCNF [[7, 8], [13, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_567

theorem s_W5_spk_p_569 : FcLB (evalCNF [[11], [7, 8], [13, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_568

theorem s_W5_spk_p_570 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_92

theorem s_W5_spk_p_571 : FcLB (evalCNF [[7], [10, 11]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_570

theorem s_W5_spk_p_572 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_571

theorem s_W5_spk_p_573 : FcLB (evalCNF [[13], [7, 8], [10, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_572

theorem s_W5_spk_p_574 : FcLB (evalCNF [[11], [13], [7, 8]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_538

theorem s_W5_spk_p_575 : FcLB (evalCNF [[7, 8], [10, 11], [13, 14], [7, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_565 s_W5_spk_p_566 s_W5_spk_p_569 s_W5_spk_p_573 s_W5_spk_p_574

theorem s_W5_spk_p_576 : FcLB (evalCNF [[7, 8], [10, 11], [13, 14], [3, 8, 10], [7, 11, 13]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_564 s_W5_spk_p_575

theorem s_W5_spk_p_577 : FcLB (evalCNF [[10, 11], [13, 14], [3, 8, 10], [6, 7, 8], [7, 11, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_576

theorem s_W5_spk_p_578 : FcLB (evalCNF [[8], [11, 13], [12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_267

theorem s_W5_spk_p_579 : FcLB (evalCNF [[8, 10], [11, 13], [12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_267

theorem s_W5_spk_p_580 : FcLB (evalCNF [[6, 8], [8, 10], [11, 13], [12, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_578 s_W5_spk_p_579

theorem s_W5_spk_p_581 : FcLB (evalCNF [[6, 8], [11, 13], [12, 13], [3, 8, 10], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_580

theorem s_W5_spk_p_582 : FcLB (evalCNF [[6, 8], [11, 13], [3, 8, 10], [10, 11, 12], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_581

theorem s_W5_spk_p_583 : FcLB (evalCNF [[7, 13], [8, 10], [10, 12], [12, 13], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_543

theorem s_W5_spk_p_584 : FcLB (evalCNF [[7, 13], [10, 12], [12, 13], [3, 8, 10], [6, 7, 8]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_583

theorem s_W5_spk_p_585 : FcLB (evalCNF [[7, 13], [10, 12], [3, 8, 10], [6, 7, 8], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_584

theorem s_W5_spk_p_586 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_587 : FcLB (evalCNF [[12], [7, 8], [7, 11], [8, 10]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_586

theorem s_W5_spk_p_588 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_589 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [12, 14], [10, 11, 12]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_587 s_W5_spk_p_588

theorem s_W5_spk_p_590 : FcLB (evalCNF [[8, 10], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_591 : FcLB (evalCNF [[7, 11], [8, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_592 : FcLB (evalCNF [[8, 10], [12, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_208

theorem s_W5_spk_p_593 : FcLB (evalCNF [[11], [8, 10], [12, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_592

theorem s_W5_spk_p_594 : FcLB (evalCNF [[7, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_387

theorem s_W5_spk_p_595 : FcLB (evalCNF [[10], [7, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_594

theorem s_W5_spk_p_596 : FcLB (evalCNF [[7, 11], [8, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_595

theorem s_W5_spk_p_597 : FcLB (evalCNF [[12], [7, 11], [8, 10]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_596

theorem s_W5_spk_p_598 : FcLB (evalCNF [[11], [12], [8, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_251

theorem s_W5_spk_p_599 : FcLB (evalCNF [[7, 11], [8, 10], [12, 14], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_590 s_W5_spk_p_591 s_W5_spk_p_593 s_W5_spk_p_597 s_W5_spk_p_598

theorem s_W5_spk_p_600 : FcLB (evalCNF [[7, 11], [8, 10], [12, 14], [6, 7, 8], [10, 11, 12]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_589 s_W5_spk_p_599

theorem s_W5_spk_p_601 : FcLB (evalCNF [[7, 11], [12, 14], [3, 8, 10], [6, 7, 8], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_600

theorem s_W5_spk_p_602 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hn0_12 : isNormCNF [[11], [13]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hn1_12 : isNormCNF [[11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hn0_13 : isNormCNF [[11], [12]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  have hn1_13 : isNormCNF [[11, 12]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_553) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_553) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_273) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_553) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_553) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_273) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_273)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_551) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_551) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_550) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_550)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_603 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_602

theorem s_W5_spk_p_604 : FcLB (evalCNF [[11, 13], [10, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_603

theorem s_W5_spk_p_605 : FcLB (evalCNF [[7, 11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_604

theorem s_W5_spk_p_606 : FcLB (evalCNF [[7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_605

theorem s_W5_spk_p_607 : FcLB (evalCNF [[6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_606

theorem s_W5_spk_p_608 : FcLB (evalCNF [[10, 11], [13, 14], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_609 : FcLB (evalCNF [[6, 7], [13, 14], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_610 : FcLB (evalCNF [[13], [10, 11]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_285

theorem s_W5_spk_p_611 : FcLB (evalCNF [[10, 11], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_610

theorem s_W5_spk_p_612 : FcLB (evalCNF [[7], [10, 11], [13, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_611

theorem s_W5_spk_p_613 : FcLB (evalCNF [[6, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_62

theorem s_W5_spk_p_614 : FcLB (evalCNF [[13], [6, 7]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_613

theorem s_W5_spk_p_615 : FcLB (evalCNF [[6, 7], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_614

theorem s_W5_spk_p_616 : FcLB (evalCNF [[11], [6, 7], [13, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_615

theorem s_W5_spk_p_617 : FcLB (evalCNF [[11], [13, 14]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_56

theorem s_W5_spk_p_618 : FcLB (evalCNF [[7], [11], [13, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_617

theorem s_W5_spk_p_619 : FcLB (evalCNF [[6, 7], [10, 11], [13, 14], [7, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_608 s_W5_spk_p_609 s_W5_spk_p_612 s_W5_spk_p_616 s_W5_spk_p_618

theorem s_W5_spk_p_620 : FcLB (evalCNF [[3, 10], [6, 7], [10, 11], [13, 14], [7, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_619

theorem s_W5_spk_p_621 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_8

theorem s_W5_spk_p_622 : FcLB (evalCNF [[11, 13]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_55

theorem s_W5_spk_p_623 : FcLB (evalCNF [[11], [12]]) 1 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_552

theorem s_W5_spk_p_624 : FcLB (evalCNF [[11], [13]]) 1 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_264

theorem s_W5_spk_p_625 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hn0_11 : isNormCNF [[12], [13]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hn0_12 : isNormCNF [[11], [13]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hn1_12 : isNormCNF [[11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_624) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_622) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_624) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_623) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_621) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_623) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_621)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_623) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_621) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_623) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_621)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_626 : FcLB (evalCNF [[11, 13], [12, 13], [10, 11, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_625

theorem s_W5_spk_p_627 : FcLB (evalCNF [[11, 13], [10, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_626

theorem s_W5_spk_p_628 : FcLB (evalCNF [[3, 10], [11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_627

theorem s_W5_spk_p_629 : FcLB (evalCNF [[6], [3, 10], [11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_628

theorem s_W5_spk_p_630 : FcLB (evalCNF [[7, 11], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_631 : FcLB (evalCNF [[3, 10], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_632 : FcLB (evalCNF [[7, 11]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_90

theorem s_W5_spk_p_633 : FcLB (evalCNF [[12], [7, 11]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_632

theorem s_W5_spk_p_634 : FcLB (evalCNF [[7, 11], [12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_633

theorem s_W5_spk_p_635 : FcLB (evalCNF [[10], [7, 11], [12, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_634

theorem s_W5_spk_p_636 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_W5_spk_p_637 : FcLB (evalCNF [[3, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_636

theorem s_W5_spk_p_638 : FcLB (evalCNF [[12], [3, 10]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_637

theorem s_W5_spk_p_639 : FcLB (evalCNF [[3, 10], [12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_638

theorem s_W5_spk_p_640 : FcLB (evalCNF [[11], [3, 10], [12, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_639

theorem s_W5_spk_p_641 : FcLB (evalCNF [[11], [12, 14]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_207

theorem s_W5_spk_p_642 : FcLB (evalCNF [[10], [11], [12, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_641

theorem s_W5_spk_p_643 : FcLB (evalCNF [[3, 10], [7, 11], [12, 14], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_630 s_W5_spk_p_631 s_W5_spk_p_635 s_W5_spk_p_640 s_W5_spk_p_642

theorem s_W5_spk_p_644 : FcLB (evalCNF [[3, 10], [6, 7], [7, 11], [12, 14], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_643

theorem s_W5_spk_p_645 : FcLB (evalCNF [[6, 7], [7, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_646 : FcLB (evalCNF [[10], [6, 7], [7, 13], [12, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_645

theorem s_W5_spk_p_647 : FcLB (evalCNF [[6, 7], [7, 13], [10, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_648 : FcLB (evalCNF [[3, 10], [6, 7], [7, 13], [10, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_646 s_W5_spk_p_647

theorem s_W5_spk_p_649 : FcLB (evalCNF [[3, 10], [6, 7], [7, 13], [10, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_648

theorem s_W5_spk_p_650 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hn0_12 : isNormCNF [[11], [13]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hn1_12 : isNormCNF [[11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hn0_13 : isNormCNF [[11], [12]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  have hn1_13 : isNormCNF [[11, 12]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_265) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_265) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_74) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_74)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_265) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_265) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_74) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_74)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_263) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_262) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_263) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_262)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_651 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_650

theorem s_W5_spk_p_652 : FcLB (evalCNF [[11, 12], [7, 11, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_651

theorem s_W5_spk_p_653 : FcLB (evalCNF [[7, 11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_652

theorem s_W5_spk_p_654 : FcLB (evalCNF [[3, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_653

theorem s_W5_spk_p_655 : FcLB (evalCNF [[6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_605

theorem s_W5_spk_p_656 : FcLB (evalCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_657 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hn0_11 : isNormCNF [[12], [13]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hn0_13 : isNormCNF [[11], [12]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  have hn1_13 : isNormCNF [[11, 12]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_624) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_622) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_624) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_623) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_621) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_623) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_621)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_624) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_624) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_622) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_622)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_658 : FcLB (evalCNF [[11, 12], [12, 13], [7, 11, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_657

theorem s_W5_spk_p_659 : FcLB (evalCNF [[11, 12], [7, 11, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_658

theorem s_W5_spk_p_660 : FcLB (evalCNF [[6, 7], [11, 12], [7, 11, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_659

theorem s_W5_spk_p_661 : FcLB (evalCNF [[3], [6, 7], [11, 12], [7, 11, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_660

theorem s_W5_spk_p_662 : FcLB (evalCNF [[12, 13], [7, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_267

theorem s_W5_spk_p_663 : FcLB (evalCNF [[3, 10], [12, 13], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_662

theorem s_W5_spk_p_664 : FcLB (evalCNF [[3, 10], [6, 7], [12, 13], [7, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_663

theorem s_W5_spk_p_665 : FcLB (evalCNF [[6, 7], [12, 13], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_666 : FcLB (evalCNF [[6, 7], [7, 11, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_665

theorem s_W5_spk_p_667 : FcLB (evalCNF [[10], [6, 7], [7, 11, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_666

theorem s_W5_spk_p_668 : FcLB (evalCNF [[3, 10], [12, 13], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_669 : FcLB (evalCNF [[3, 10], [10, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_668

theorem s_W5_spk_p_670 : FcLB (evalCNF [[7], [3, 10], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_669

theorem s_W5_spk_p_671 : FcLB (evalCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  have hn : isNormCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 3 false = [[10], [6, 7], [7, 11, 13], [12, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[10], [6, 7], [7, 11, 13], [12, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 3 true = [[6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 6 false = [[7], [3, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[7], [3, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 6 true = [[3, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 7 false = [[6], [3, 10], [11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [3, 10], [11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 7 true = [[3, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[3, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 10 false = [[3], [6, 7], [11, 12], [7, 11, 13], [12, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[3], [6, 7], [11, 12], [7, 11, 13], [12, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 10 true = [[6, 7], [7, 11, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [7, 11, 13], [12, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 11 false = [[3, 10], [6, 7], [7, 13], [10, 12], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[3, 10], [6, 7], [7, 13], [10, 12], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 11 true = [[3, 10], [6, 7], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[3, 10], [6, 7], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 12 false = [[3, 10], [6, 7], [10, 11], [13, 14], [7, 11, 13]] := rfl
  have hr1_12 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 12 true = [[3, 10], [6, 7], [7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[3, 10], [6, 7], [7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 13 false = [[3, 10], [6, 7], [7, 11], [12, 14], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[3, 10], [6, 7], [7, 11], [12, 14], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 13 true = [[3, 10], [6, 7], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[3, 10], [6, 7], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 14 false = [[3, 10], [6, 7], [12, 13], [7, 11, 13], [10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[3, 10], [6, 7], [12, 13], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 14 true = [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [3, 6, 7, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_654) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_655) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_655) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn1_14 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_655) (fg_km1_d2 hn hn1_14 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_654) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_654) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_654) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_654) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_654) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_629)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_649)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_664) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_656)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_649)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_664) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_656)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_649) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_664) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_656)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_664) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_620)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_664) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_644)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_672 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_673 : FcLB (evalCNF [[7, 11], [8, 10], [6, 7, 8], [10, 11, 12]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_672 s_W5_spk_p_591

theorem s_W5_spk_p_674 : FcLB (evalCNF [[8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_673

theorem s_W5_spk_p_675 : FcLB (evalCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_674

theorem s_W5_spk_p_676 : FcLB (evalCNF [[8, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_653

theorem s_W5_spk_p_677 : FcLB (evalCNF [[3, 8, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_676

theorem s_W5_spk_p_678 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]]) 7 :=
  have hn : isNormCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 false = [[8], [13], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [13], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 true = [[8, 10], [10, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 false = [[7], [10], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 true = [[7, 13], [10, 12], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 13], [10, 12], [12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 false = [[8], [12], [7, 13]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [7, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 true = [[7, 8], [7, 13], [12, 13]] := rfl
  have hr0_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 false = [[10], [13], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [13], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 true = [[7, 8], [7, 13], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [7, 13], [8, 10]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 false = [[7], [12], [8, 10]] := rfl
  have hn0_13 : isNormCNF [[7], [12], [8, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 true = [[7, 8], [8, 10], [10, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_435 rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_424)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_433 rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_429 rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_525) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_427)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_430 rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_433 rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_435 rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_525) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_424)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_430 rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_433 rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_525) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_426)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_433 rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_426)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_430 rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_525) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_679 : FcLB (evalCNF [[7, 8], [8, 10], [12, 13], [7, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_678

theorem s_W5_spk_p_680 : FcLB (evalCNF [[7, 8], [12, 13], [3, 8, 10], [7, 11, 13], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_679

theorem s_W5_spk_p_681 : FcLB (evalCNF [[7, 8], [3, 8, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_680

theorem s_W5_spk_p_682 : FcLB (evalCNF [[12, 13], [3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_680

theorem s_W5_spk_p_683 : FcLB (evalCNF [[7], [10], [12, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_274

theorem s_W5_spk_p_684 : FcLB (evalCNF [[13], [10, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_9

theorem s_W5_spk_p_685 : FcLB (evalCNF [[8], [13], [10, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_684

theorem s_W5_spk_p_686 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]]) 7 :=
  have hn : isNormCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 false = [[8], [13], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [13], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 true = [[8, 10], [10, 12], [12, 13]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 false = [[7], [10], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 true = [[7, 13], [10, 12], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 13], [10, 12], [12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 false = [[8], [12], [7, 13]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [7, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 true = [[7, 8], [7, 13], [12, 13]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [7, 13], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 false = [[10], [13], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [13], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 true = [[7, 8], [7, 13], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [7, 13], [8, 10]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 false = [[7], [12], [8, 10]] := rfl
  have hn0_13 : isNormCNF [[7], [12], [8, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 true = [[7, 8], [8, 10], [10, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_685 rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_537) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_526)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_685 rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_526)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_685 rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_526)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_685 rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_526) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_526)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_683 rfl (le_of_ble rfl) s_W5_spk_p_537) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_537) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_537)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_539 rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_537) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_683 rfl (le_of_ble rfl) s_W5_spk_p_537) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_537) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_537)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_539 rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_542 rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_536) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_536)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_539 rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_524) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_428)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_687 : FcLB (evalCNF [[7, 8], [8, 10], [12, 13], [7, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_686

theorem s_W5_spk_p_688 : FcLB (evalCNF [[8, 10], [12, 13], [6, 7, 8], [7, 11, 13], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_687

theorem s_W5_spk_p_689 : FcLB (evalCNF [[8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_688

set_option maxHeartbeats 4000000 in
theorem s_W5_spk_p_690 : FcLB (evalCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 12 :=
  have hn : isNormCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 3 false = [[8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 3 true = [[6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 6 false = [[7, 8], [3, 8, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hr1_6 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 6 true = [[3, 8, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 8, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 7 false = [[6, 8], [11, 13], [3, 8, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [11, 13], [3, 8, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 7 true = [[3, 8, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[3, 8, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 8 false = [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 8 true = [[7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 10 false = [[3, 8], [11, 12], [6, 7, 8], [7, 11, 13], [12, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[3, 8], [11, 12], [6, 7, 8], [7, 11, 13], [12, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 10 true = [[6, 7, 8], [7, 11, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7, 8], [7, 11, 13], [12, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 11 false = [[7, 13], [10, 12], [3, 8, 10], [6, 7, 8], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[7, 13], [10, 12], [3, 8, 10], [6, 7, 8], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 11 true = [[3, 8, 10], [6, 7, 8], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[3, 8, 10], [6, 7, 8], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 12 false = [[10, 11], [13, 14], [3, 8, 10], [6, 7, 8], [7, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[10, 11], [13, 14], [3, 8, 10], [6, 7, 8], [7, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 12 true = [[3, 8, 10], [6, 7, 8], [7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 13 false = [[7, 11], [12, 14], [3, 8, 10], [6, 7, 8], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[7, 11], [12, 14], [3, 8, 10], [6, 7, 8], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 13 true = [[3, 8, 10], [6, 7, 8], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[3, 8, 10], [6, 7, 8], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 14 false = [[12, 13], [3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[12, 13], [3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 14 true = [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [3, 6, 7, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_677) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_607) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_607) (fg_km4 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_607) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_607) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_607) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_607) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn1_14 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_689) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_607) (fg_km1_d2 hn hn1_14 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_607)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_677) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_677) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_677) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_677) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_677) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_677) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_681) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_677) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_677)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_582) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_582) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_671) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_582)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_560) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_582) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_560) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_560)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_585) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_582) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_585) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_577) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_582) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_577) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_582) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_582) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_601) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_582)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_675) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_675)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_560) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_671) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_560) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_560)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_585) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_671) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_585) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_577) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_671) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_577) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_601) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_671) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_601) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_675) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_675)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_585) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_560) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_585) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_577) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_560) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_577) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_560) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_560) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_601) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_560)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_675) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_675)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_585) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_585) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_577) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_585) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_585) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_601) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_675) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_675)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_577) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_577) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_601) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_675) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_577)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_675) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_682) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_601)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_691 : FcLB (evalCNF [[3, 8, 10], [6, 7, 8], [7, 11, 13], [12, 13, 14], [4, 10, 11, 12]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_690

theorem s_W5_spk_p_692 : FcLB (evalCNF [[3, 8, 10], [6, 7, 8], [12, 13, 14], [0, 7, 11, 13], [4, 10, 11, 12]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_691

theorem s_W5_spk_p_693 : FcLB (evalCNF [[4, 10], [9, 13], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_694 : FcLB (evalCNF [[4, 10], [6, 8], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_695 : FcLB (evalCNF [[10], [9, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_14

theorem s_W5_spk_p_696 : FcLB (evalCNF [[4, 10], [9, 13]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_695

theorem s_W5_spk_p_697 : FcLB (evalCNF [[8], [4, 10], [9, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_696

theorem s_W5_spk_p_698 : FcLB (evalCNF [[10], [6, 8]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_63

theorem s_W5_spk_p_699 : FcLB (evalCNF [[4, 10], [6, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_698

theorem s_W5_spk_p_700 : FcLB (evalCNF [[9], [4, 10], [6, 8]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_699

theorem s_W5_spk_p_701 : FcLB (evalCNF [[4, 10]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_92

theorem s_W5_spk_p_702 : FcLB (evalCNF [[9], [4, 10]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_701

theorem s_W5_spk_p_703 : FcLB (evalCNF [[8], [9], [4, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_702

theorem s_W5_spk_p_704 : FcLB (evalCNF [[4, 10], [6, 8], [9, 13], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_693 s_W5_spk_p_694 s_W5_spk_p_697 s_W5_spk_p_700 s_W5_spk_p_703

theorem s_W5_spk_p_705 : FcLB (evalCNF [[4, 10], [6, 8], [9, 13], [13, 14], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_704

theorem s_W5_spk_p_706 : FcLB (evalCNF [[9, 10], [4, 10, 11], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_99

theorem s_W5_spk_p_707 : FcLB (evalCNF [[9, 10], [13, 14], [4, 10, 11], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_706

theorem s_W5_spk_p_708 : FcLB (evalCNF [[6], [9, 10], [13, 14], [4, 10, 11], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_707

theorem s_W5_spk_p_709 : FcLB (evalCNF [[4, 11], [8, 9], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_710 : FcLB (evalCNF [[4, 11], [13, 14], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_711 : FcLB (evalCNF [[11], [8, 9]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_133

theorem s_W5_spk_p_712 : FcLB (evalCNF [[4, 11], [8, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_711

theorem s_W5_spk_p_713 : FcLB (evalCNF [[13], [4, 11], [8, 9]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_712

theorem s_W5_spk_p_714 : FcLB (evalCNF [[11], [13, 14]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_138

theorem s_W5_spk_p_715 : FcLB (evalCNF [[4, 11], [13, 14]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_714

theorem s_W5_spk_p_716 : FcLB (evalCNF [[9], [4, 11], [13, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_715

theorem s_W5_spk_p_717 : FcLB (evalCNF [[4, 11]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_90

theorem s_W5_spk_p_718 : FcLB (evalCNF [[9], [4, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_717

theorem s_W5_spk_p_719 : FcLB (evalCNF [[9], [13], [4, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_718

theorem s_W5_spk_p_720 : FcLB (evalCNF [[4, 11], [8, 9], [13, 14], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_709 s_W5_spk_p_710 s_W5_spk_p_713 s_W5_spk_p_716 s_W5_spk_p_719

theorem s_W5_spk_p_721 : FcLB (evalCNF [[4, 11], [6, 8], [8, 9], [13, 14], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_720

theorem s_W5_spk_p_722 : FcLB (evalCNF [[6, 8], [8, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_723 : FcLB (evalCNF [[13], [6, 8], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_722

theorem s_W5_spk_p_724 : FcLB (evalCNF [[6, 8], [8, 10], [10, 11], [11, 13], [13, 14]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_723 s_W5_spk_p_220

theorem s_W5_spk_p_725 : FcLB (evalCNF [[6, 8], [8, 10], [11, 13], [13, 14], [4, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_724

theorem s_W5_spk_p_726 : FcLB (evalCNF [[9, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_13

theorem s_W5_spk_p_727 : FcLB (evalCNF [[10], [11]]) 1 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_96

theorem s_W5_spk_p_728 : FcLB (evalCNF [[9], [11]]) 1 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_288

theorem s_W5_spk_p_729 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 false = [[10], [11]] := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 true = [[10, 11]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 false = [[9], [11]] := rfl
  have hn0_10 : isNormCNF [[9], [11]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 true = [[9, 11]] := rfl
  have hn1_10 : isNormCNF [[9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 false = [[9], [10]] := rfl
  have hn0_11 : isNormCNF [[9], [10]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 true = [[9, 10]] := rfl
  have hn1_11 : isNormCNF [[9, 10]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_727) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_727) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_570) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_570)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_727) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_727) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_570) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_570)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_728) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_728) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_726) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_726)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_730 : FcLB (evalCNF [[9, 10], [9, 11], [4, 10, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_729

theorem s_W5_spk_p_731 : FcLB (evalCNF [[9, 11], [4, 10, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_730

theorem s_W5_spk_p_732 : FcLB (evalCNF [[4, 10, 11], [8, 9, 10], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_731

theorem s_W5_spk_p_733 : FcLB (evalCNF [[13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_732

theorem s_W5_spk_p_734 : FcLB (evalCNF [[9, 10], [4, 10, 11], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_321

theorem s_W5_spk_p_735 : FcLB (evalCNF [[4, 10, 11], [8, 9, 10], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_734

theorem s_W5_spk_p_736 : FcLB (evalCNF [[6, 8], [4, 10, 11], [8, 9, 10], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_735

theorem s_W5_spk_p_737 : FcLB (evalCNF [[6, 8], [13, 14], [8, 9, 10], [9, 11, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_738 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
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
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_95) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_91) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_95) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_91)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_97) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_93) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_97) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_93)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_97) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_93) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_97) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_93)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_739 : FcLB (evalCNF [[9, 11], [10, 11], [8, 9, 10]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_738

theorem s_W5_spk_p_740 : FcLB (evalCNF [[9, 11], [4, 10, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_739

theorem s_W5_spk_p_741 : FcLB (evalCNF [[6, 8], [9, 11], [4, 10, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_740

theorem s_W5_spk_p_742 : FcLB (evalCNF [[14], [6, 8], [9, 11], [4, 10, 11], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_741

theorem s_W5_spk_p_743 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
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
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_728) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_726) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_728) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_727) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_727) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_570) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_570)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_728) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_728) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_726) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_726)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_744 : FcLB (evalCNF [[9, 10], [10, 11], [9, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_743

theorem s_W5_spk_p_745 : FcLB (evalCNF [[10, 11], [8, 9, 10], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_744

theorem s_W5_spk_p_746 : FcLB (evalCNF [[10, 11], [13, 14], [8, 9, 10], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_745

theorem s_W5_spk_p_747 : FcLB (evalCNF [[6, 8], [10, 11], [13, 14], [8, 9, 10], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_746

theorem s_W5_spk_p_748 : FcLB (evalCNF [[6, 8], [10, 11], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_749 : FcLB (evalCNF [[6, 8], [4, 10, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_748

end FcKernel.Certs
