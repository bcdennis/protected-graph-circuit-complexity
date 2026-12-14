import FcKernel.CertHelpers
import FcKernel.Certs.COVER_W5_c0
import FcKernel.Certs.COVER_W5_c1

namespace FcKernel.Certs

theorem s_COVER_W5_500 : FcLB (evalCNF [[0, 9], [6, 7], [7, 9], [0, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_501 : FcLB (evalCNF [[0, 6], [6, 7], [7, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_502 : FcLB (evalCNF [[6, 7], [7, 9], [0, 4, 6]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_501

theorem s_COVER_W5_503 : FcLB (evalCNF [[6, 7], [7, 9], [0, 1, 9], [0, 4, 6]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_500 s_COVER_W5_502

theorem s_COVER_W5_504 : FcLB (evalCNF [[6, 7], [7, 9], [0, 1, 9], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_503

theorem s_COVER_W5_505 : FcLB (evalCNF [[3, 4], [4, 6], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_506 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_507 : FcLB (evalCNF [[1, 9], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_508 : FcLB (evalCNF [[6], [1, 9], [7, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_507

theorem s_COVER_W5_509 : FcLB (evalCNF [[3], [6], [1, 9], [7, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_508

theorem s_COVER_W5_510 : FcLB (evalCNF [[4, 6], [6, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_511 : FcLB (evalCNF [[9], [4, 6], [6, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_510

theorem s_COVER_W5_512 : FcLB (evalCNF [[3], [9], [4, 6], [6, 7]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_511

theorem s_COVER_W5_513 : FcLB (evalCNF [[1, 3], [1, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_514 : FcLB (evalCNF [[4], [1, 3], [1, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_513

theorem s_COVER_W5_515 : FcLB (evalCNF [[4], [7], [1, 3], [1, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_514

theorem s_COVER_W5_516 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 false = [[3], [9], [4, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [4, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 true = [[3, 4], [4, 6], [6, 7], [7, 9]] := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 false = [[1], [4], [6, 7], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4], [6, 7], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 true = [[1, 9], [4, 6], [6, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 false = [[3], [6], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[3], [6], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 true = [[1, 3], [1, 9], [6, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [1, 9], [6, 7], [7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 false = [[4], [7], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[4], [7], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 true = [[1, 3], [1, 9], [3, 4], [7, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 false = [[6], [9], [1, 3], [3, 4]] := rfl
  have hn0_7 : isNormCNF [[6], [9], [1, 3], [3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 true = [[1, 3], [1, 9], [3, 4], [4, 6]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 false = [[1], [7], [3, 4], [4, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [3, 4], [4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 true = [[1, 3], [3, 4], [4, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 4], [4, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_512 rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_505)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_512 rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_505)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_512 rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_505)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_512 rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_505)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_512 rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_505)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_509 rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_515 rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_437 rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_440 rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_515 rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_509 rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_429)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_509 rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_429)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_515 rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_506)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_515 rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_506)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_437 rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_428)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_517 : FcLB (evalCNF [[1, 9], [3, 4], [6, 7], [7, 9], [1, 2, 3], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_516

theorem s_COVER_W5_518 : FcLB (evalCNF [[2, 3], [2, 4], [3, 4]]) 4 :=
  have hn : isNormCNF [[2, 3], [2, 4], [3, 4]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 4], [3, 4]] 2 false = [[3], [4]] := rfl
  have hn0_2 : isNormCNF [[3], [4]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 4], [3, 4]] 2 true = [[3, 4]] := rfl
  have hn1_2 : isNormCNF [[3, 4]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 4], [3, 4]] 3 false = [[2], [4]] := rfl
  have hn0_3 : isNormCNF [[2], [4]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 4], [3, 4]] 3 true = [[2, 4]] := rfl
  have hn1_3 : isNormCNF [[2, 4]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 4], [3, 4]] 4 false = [[2], [3]] := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 4], [3, 4]] 4 true = [[2, 3]] := rfl
  cnf_first_gate (vs := [2, 3, 4]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_224) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_224) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_225) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_223) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_225) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_223)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_225) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_223) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_225) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_223)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_519 : FcLB (evalCNF [[2, 4], [3, 4], [1, 2, 3]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_518

theorem s_COVER_W5_520 : FcLB (evalCNF [[3, 4], [0, 2, 4], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_519

theorem s_COVER_W5_521 : FcLB (evalCNF [[3, 4], [1, 2, 3], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_520

theorem s_COVER_W5_522 : FcLB (evalCNF [[3, 4], [6, 7], [1, 2, 3], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_521

theorem s_COVER_W5_523 : FcLB (evalCNF [[0, 9], [6, 7], [7, 9], [0, 2, 4, 6]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_255

theorem s_COVER_W5_524 : FcLB (evalCNF [[2, 3], [3, 4], [0, 2, 4, 6]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_251

theorem s_COVER_W5_525 : FcLB (evalCNF [[2, 3], [3, 4], [6, 7], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_524

theorem s_COVER_W5_526 : FcLB (evalCNF [[0, 9], [6, 7], [7, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_527 : FcLB (evalCNF [[2], [0, 9], [6, 7], [7, 9]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_526

theorem s_COVER_W5_528 : FcLB (evalCNF [[0, 9], [2, 3], [6, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_527

theorem s_COVER_W5_529 : FcLB (evalCNF [[2, 3], [3, 4], [0, 2, 4, 6]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_248

theorem s_COVER_W5_530 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_529

theorem s_COVER_W5_531 : FcLB (evalCNF [[4], [0, 9], [6, 7], [7, 9]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_526

theorem s_COVER_W5_532 : FcLB (evalCNF [[0, 9], [3, 4], [6, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_531

theorem s_COVER_W5_533 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4], [0, 2, 4]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_238

theorem s_COVER_W5_534 : FcLB (evalCNF [[7], [0, 9], [2, 3], [3, 4], [0, 2, 4]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_533

theorem s_COVER_W5_535 : FcLB (evalCNF [[2, 3], [3, 4], [6, 7], [2, 4, 6]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_190

theorem s_COVER_W5_536 : FcLB (evalCNF [[9], [2, 3], [3, 4], [6, 7], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_535

theorem s_COVER_W5_537 : FcLB (evalCNF [[2], [4], [0, 9], [6, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_531

theorem s_COVER_W5_538 : FcLB (evalCNF [[3], [0, 9], [6, 7], [7, 9], [0, 2, 6]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_231

theorem s_COVER_W5_539 : FcLB (evalCNF [[3], [0, 9], [6, 7], [7, 9], [0, 4, 6]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_500

theorem s_COVER_W5_540 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]]) 9 :=
  have hn : isNormCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 0 false = [[9], [2, 3], [3, 4], [6, 7], [2, 4, 6]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 3], [3, 4], [6, 7], [2, 4, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 0 true = [[2, 3], [3, 4], [6, 7], [7, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 4], [6, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 2 false = [[3], [0, 9], [6, 7], [7, 9], [0, 4, 6]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 9], [6, 7], [7, 9], [0, 4, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 2 true = [[0, 9], [3, 4], [6, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 4], [6, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 3 false = [[2], [4], [0, 9], [6, 7], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 9], [6, 7], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 3 true = [[0, 9], [6, 7], [7, 9], [0, 2, 4, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [6, 7], [7, 9], [0, 2, 4, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 4 false = [[3], [0, 9], [6, 7], [7, 9], [0, 2, 6]] := rfl
  have hn0_4 : isNormCNF [[3], [0, 9], [6, 7], [7, 9], [0, 2, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 4 true = [[0, 9], [2, 3], [6, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [2, 3], [6, 7], [7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 6 false = [[7], [0, 9], [2, 3], [3, 4], [0, 2, 4]] := rfl
  have hr1_6 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 6 true = [[0, 9], [2, 3], [3, 4], [7, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [2, 3], [3, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 7 false = [[6], [9], [2, 3], [3, 4]] := rfl
  have hn0_7 : isNormCNF [[6], [9], [2, 3], [3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 7 true = [[0, 9], [2, 3], [3, 4], [0, 2, 4, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [3, 4], [0, 2, 4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 9 false = [[0], [7], [2, 3], [3, 4]] := rfl
  have hn0_9 : isNormCNF [[0], [7], [2, 3], [3, 4]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 9 true = [[2, 3], [3, 4], [6, 7], [0, 2, 4, 6]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [3, 4], [6, 7], [0, 2, 4, 6]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_536) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_536) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_539) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_532)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_536) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_536) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_537) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_536) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_536) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_538) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_528)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_536) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_534)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_COVER_W5_536) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_536) (fg_km4 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_530) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_530)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_536) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525) (fg_km4 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_537) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_523) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_537) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_523)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_538) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_528) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_538) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_528)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_539) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_532)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_539) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_530) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_532) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_530)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_539) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_532) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_537) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_537) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_523) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_523)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_537) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_537) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_537) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_523) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_537) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_523) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_538) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_538) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_538) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_528) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_538) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_528) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km3 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_530)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_534) (fg_km4 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_530) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_525)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_541 : FcLB (evalCNF [[7], [3, 4], [0, 1, 9], [0, 2, 4], [1, 2, 3]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_498

theorem s_COVER_W5_542 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 false = [[3], [9], [4, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [4, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 true = [[3, 4], [4, 6], [6, 7], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 false = [[1], [4], [6, 7], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4], [6, 7], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 true = [[1, 9], [4, 6], [6, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 false = [[3], [6], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[3], [6], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 true = [[1, 3], [1, 9], [6, 7], [7, 9]] := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 false = [[4], [7], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[4], [7], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 true = [[1, 3], [1, 9], [3, 4], [7, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 false = [[6], [9], [1, 3], [3, 4]] := rfl
  have hn0_7 : isNormCNF [[6], [9], [1, 3], [3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 true = [[1, 3], [1, 9], [3, 4], [4, 6]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 false = [[1], [7], [3, 4], [4, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [3, 4], [4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 true = [[1, 3], [3, 4], [4, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 4], [4, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_512 rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_505)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_379 rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_512 rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_505)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_382 rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_388 rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_379 rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_385 rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_372)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_382 rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_388 rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_379 rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_379 rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_379 rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_373)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_382 rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_388 rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_388 rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_543 : FcLB (evalCNF [[1, 3], [3, 4], [6, 7], [7, 9], [0, 1, 9], [0, 4, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_542

theorem s_COVER_W5_544 : FcLB (evalCNF [[3], [0, 1]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_20

theorem s_COVER_W5_545 : FcLB (evalCNF [[0, 1], [3, 4]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_544

theorem s_COVER_W5_546 : FcLB (evalCNF [[3, 4], [1, 2, 3]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_380

theorem s_COVER_W5_547 : FcLB (evalCNF [[3], [0, 1], [0, 2]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_485

theorem s_COVER_W5_548 : FcLB (evalCNF [[0, 1], [0, 4], [1, 3], [3, 4]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_549 : FcLB (evalCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]]) 6 :=
  have hn : isNormCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 0 false = [[1], [2, 4], [3, 4]] := rfl
  have hn0_0 : isNormCNF [[1], [2, 4], [3, 4]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 0 true = [[3, 4], [1, 2, 3]] := rfl
  have hn1_0 : isNormCNF [[3, 4], [1, 2, 3]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 1 false = [[0], [2, 3], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 1 true = [[3, 4], [0, 2, 4]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [0, 2, 4]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 2 false = [[0, 1], [0, 4], [1, 3], [3, 4]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 4], [1, 3], [3, 4]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 2 true = [[0, 1], [3, 4]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [3, 4]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 3 false = [[4], [0, 1], [1, 2]] := rfl
  have hn0_3 : isNormCNF [[4], [0, 1], [1, 2]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 3 true = [[0, 1], [0, 2, 4]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 2, 4]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 4 false = [[3], [0, 1], [0, 2]] := rfl
  have hr1_4 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 4 true = [[0, 1], [1, 2, 3]] := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_11) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_11) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_546) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_11) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_11) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_546) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_546)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_14) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_14) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_547) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_547) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_548) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_545) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_548) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_14) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_14) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_547) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_547) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_14) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_14) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_547) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_547) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_547) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_547) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_550 : FcLB (evalCNF [[0, 1], [3, 4], [1, 2, 3], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_549

theorem s_COVER_W5_551 : FcLB (evalCNF [[7], [0, 1], [3, 4], [1, 2, 3], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_550

theorem s_COVER_W5_552 : FcLB (evalCNF [[6, 7], [7, 9], [0, 2, 6]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_501

theorem s_COVER_W5_553 : FcLB (evalCNF [[6, 7], [7, 9], [0, 1, 9], [0, 2, 6]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_231 s_COVER_W5_552

theorem s_COVER_W5_554 : FcLB (evalCNF [[3], [6, 7], [7, 9], [0, 1, 9], [0, 2, 6]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_553

theorem s_COVER_W5_555 : FcLB (evalCNF [[1, 2], [6, 7], [7, 9], [0, 1, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_556 : FcLB (evalCNF [[4], [1, 2], [6, 7], [7, 9], [0, 1, 9]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_555

theorem s_COVER_W5_557 : FcLB (evalCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]]) 11 :=
  have hn : isNormCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] = true := rfl
  have hr0_0 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 0 false = [[1, 9], [3, 4], [6, 7], [7, 9], [1, 2, 3], [2, 4, 6]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [3, 4], [6, 7], [7, 9], [1, 2, 3], [2, 4, 6]] = true := rfl
  have hr1_0 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 0 true = [[3, 4], [6, 7], [7, 9], [1, 2, 3]] := rfl
  have hn1_0 : isNormCNF [[3, 4], [6, 7], [7, 9], [1, 2, 3]] = true := rfl
  have hr0_1 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 1 false = [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] := rfl
  have hr1_1 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 1 true = [[3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] = true := rfl
  have hr0_2 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 2 false = [[1, 3], [3, 4], [6, 7], [7, 9], [0, 1, 9], [0, 4, 6]] := rfl
  have hn0_2 : isNormCNF [[1, 3], [3, 4], [6, 7], [7, 9], [0, 1, 9], [0, 4, 6]] = true := rfl
  have hr1_2 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 2 true = [[3, 4], [6, 7], [7, 9], [0, 1, 9]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 3 false = [[4], [1, 2], [6, 7], [7, 9], [0, 1, 9]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [6, 7], [7, 9], [0, 1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 3 true = [[6, 7], [7, 9], [0, 1, 9], [0, 2, 4, 6]] := rfl
  have hn1_3 : isNormCNF [[6, 7], [7, 9], [0, 1, 9], [0, 2, 4, 6]] = true := rfl
  have hr0_4 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 4 false = [[3], [6, 7], [7, 9], [0, 1, 9], [0, 2, 6]] := rfl
  have hn0_4 : isNormCNF [[3], [6, 7], [7, 9], [0, 1, 9], [0, 2, 6]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 4 true = [[6, 7], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[6, 7], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 6 false = [[7], [3, 4], [0, 1, 9], [0, 2, 4], [1, 2, 3]] := rfl
  have hn0_6 : isNormCNF [[7], [3, 4], [0, 1, 9], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr1_6 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 6 true = [[3, 4], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[3, 4], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 7 false = [[6], [9], [3, 4], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[6], [9], [3, 4], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 7 true = [[3, 4], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] := rfl
  have hn1_7 : isNormCNF [[3, 4], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 9 false = [[7], [0, 1], [3, 4], [1, 2, 3], [0, 2, 4, 6]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [3, 4], [1, 2, 3], [0, 2, 4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] 9 true = [[3, 4], [6, 7], [1, 2, 3], [0, 2, 4, 6]] := rfl
  have hn1_9 : isNormCNF [[3, 4], [6, 7], [1, 2, 3], [0, 2, 4, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km4 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_543) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km3 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_504)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_554) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_517)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km4 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_543) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km3 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_504)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_554) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km3 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_540) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_543) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_504) (fg_km3 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_543) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_504)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_554) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_543) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_554) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_543)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_543) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_543) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499) (fg_km4 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_554) (fg_km5 hn hn1_4 hr0_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_556 rfl (le_of_ble rfl) s_COVER_W5_504) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_504) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_504)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km4 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_504) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_504)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_504) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_504)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_554) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km4 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_554) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499) (fg_km4 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km3 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_551) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_522)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_558 : FcLB (evalCNF [[0, 2]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_47

theorem s_COVER_W5_559 : FcLB (evalCNF [[0], [2]]) 1 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_51

theorem s_COVER_W5_560 : FcLB (evalCNF [[1], [2]]) 1 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_23

theorem s_COVER_W5_561 : FcLB (evalCNF [[0, 1], [0, 2], [1, 2]]) 4 :=
  have hn : isNormCNF [[0, 1], [0, 2], [1, 2]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 2], [1, 2]] 0 false = [[1], [2]] := rfl
  have hn0_0 : isNormCNF [[1], [2]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 2], [1, 2]] 0 true = [[1, 2]] := rfl
  have hn1_0 : isNormCNF [[1, 2]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 2], [1, 2]] 1 false = [[0], [2]] := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 2], [1, 2]] 1 true = [[0, 2]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 2], [1, 2]] 2 false = [[0], [1]] := rfl
  have hn0_2 : isNormCNF [[0], [1]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 2], [1, 2]] 2 true = [[0, 1]] := rfl
  have hn1_2 : isNormCNF [[0, 1]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_559) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_558) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_559) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_560) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_560) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_146) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_146)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_559) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_559) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_558) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_558)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_562 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 6]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_561

theorem s_COVER_W5_563 : FcLB (evalCNF [[1, 2], [0, 1, 9], [0, 2, 6]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_562

theorem s_COVER_W5_564 : FcLB (evalCNF [[0, 1, 9], [0, 2, 6], [1, 2, 3]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_563

theorem s_COVER_W5_565 : FcLB (evalCNF [[3, 5], [0, 1, 9], [0, 2, 6], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_564

theorem s_COVER_W5_566 : FcLB (evalCNF [[2, 6], [3, 5], [5, 6], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_567 : FcLB (evalCNF [[2, 6], [3, 5], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_568 : FcLB (evalCNF [[2, 6], [3, 5], [1, 2, 3], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_566 s_COVER_W5_567

theorem s_COVER_W5_569 : FcLB (evalCNF [[3, 5], [0, 2, 6], [1, 2, 3], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_568

theorem s_COVER_W5_570 : FcLB (evalCNF [[0, 6], [6, 7], [7, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_571 : FcLB (evalCNF [[0, 6], [7, 9], [0, 1, 9], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_570 s_COVER_W5_357

theorem s_COVER_W5_572 : FcLB (evalCNF [[7, 9], [0, 1, 9], [0, 2, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_571

theorem s_COVER_W5_573 : FcLB (evalCNF [[3, 5], [0, 2, 6], [1, 2, 3], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_568

theorem s_COVER_W5_574 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 6]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_25

theorem s_COVER_W5_575 : FcLB (evalCNF [[0, 1], [0, 2, 6], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_574

theorem s_COVER_W5_576 : FcLB (evalCNF [[0, 1, 9], [0, 2, 6], [1, 2, 3]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_575

theorem s_COVER_W5_577 : FcLB (evalCNF [[7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_576

theorem s_COVER_W5_578 : FcLB (evalCNF [[0, 6], [7, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_579 : FcLB (evalCNF [[0, 6], [7, 9], [0, 1, 9], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_368 s_COVER_W5_578

theorem s_COVER_W5_580 : FcLB (evalCNF [[0, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_47

theorem s_COVER_W5_581 : FcLB (evalCNF [[1], [0, 6]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_580

theorem s_COVER_W5_582 : FcLB (evalCNF [[0, 6], [1, 3]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_581

theorem s_COVER_W5_583 : FcLB (evalCNF [[9], [0, 6], [1, 3]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_582

theorem s_COVER_W5_584 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_W5_585 : FcLB (evalCNF [[7, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_584

theorem s_COVER_W5_586 : FcLB (evalCNF [[1], [7, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_585

theorem s_COVER_W5_587 : FcLB (evalCNF [[1, 3], [7, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_586

theorem s_COVER_W5_588 : FcLB (evalCNF [[0], [1, 3], [7, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_587

theorem s_COVER_W5_589 : FcLB (evalCNF [[0], [1, 3]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_358

theorem s_COVER_W5_590 : FcLB (evalCNF [[0], [9], [1, 3]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_589

theorem s_COVER_W5_591 : FcLB (evalCNF [[0, 6], [1, 3], [7, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_395 s_COVER_W5_394 s_COVER_W5_583 s_COVER_W5_588 s_COVER_W5_590

theorem s_COVER_W5_592 : FcLB (evalCNF [[3], [0, 6], [6, 7], [7, 9], [0, 1, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_570

theorem s_COVER_W5_593 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_594 : FcLB (evalCNF [[6], [1, 3], [1, 9], [3, 5], [7, 9]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_593

theorem s_COVER_W5_595 : FcLB (evalCNF [[3, 5], [7, 9], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_596 : FcLB (evalCNF [[7], [3, 5]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_342

theorem s_COVER_W5_597 : FcLB (evalCNF [[3, 5], [7, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_596

theorem s_COVER_W5_598 : FcLB (evalCNF [[6], [3, 5], [7, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_597

theorem s_COVER_W5_599 : FcLB (evalCNF [[7], [0, 6]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_580

theorem s_COVER_W5_600 : FcLB (evalCNF [[0, 6], [7, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_599

theorem s_COVER_W5_601 : FcLB (evalCNF [[5], [0, 6], [7, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_600

theorem s_COVER_W5_602 : FcLB (evalCNF [[5], [7, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_585

theorem s_COVER_W5_603 : FcLB (evalCNF [[5], [6], [7, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_602

theorem s_COVER_W5_604 : FcLB (evalCNF [[0, 6], [3, 5], [7, 9], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_595 s_COVER_W5_314 s_COVER_W5_598 s_COVER_W5_601 s_COVER_W5_603

theorem s_COVER_W5_605 : FcLB (evalCNF [[3], [0, 6], [0, 9], [7, 9], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_327

theorem s_COVER_W5_606 : FcLB (evalCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]]) 9 :=
  have hn : isNormCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 0 false = [[6], [1, 3], [1, 9], [3, 5], [7, 9]] := rfl
  have hn0_0 : isNormCNF [[6], [1, 3], [1, 9], [3, 5], [7, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 0 true = [[1, 3], [3, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 1 false = [[3], [0, 6], [0, 9], [7, 9], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 6], [0, 9], [7, 9], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 1 true = [[0, 6], [3, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [3, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 3 false = [[1], [5], [0, 6], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [0, 6], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 3 true = [[0, 6], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 5 false = [[3], [0, 6], [6, 7], [7, 9], [0, 1, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [0, 6], [6, 7], [7, 9], [0, 1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 5 true = [[0, 6], [1, 3], [7, 9], [0, 1, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 6], [1, 3], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 6 false = [[0], [1, 3], [3, 5], [5, 7], [7, 9]] := rfl
  have hn0_6 : isNormCNF [[0], [1, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 6 true = [[1, 3], [3, 5], [7, 9], [0, 1, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [3, 5], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 7 false = [[9], [0, 6], [1, 3], [3, 5], [5, 6]] := rfl
  have hn0_7 : isNormCNF [[9], [0, 6], [1, 3], [3, 5], [5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 7 true = [[0, 6], [1, 3], [3, 5], [0, 1, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 6], [1, 3], [3, 5], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 9 false = [[7], [0, 1], [0, 6], [1, 3], [3, 5]] := rfl
  have hr1_9 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 9 true = [[0, 6], [1, 3], [3, 5], [5, 6, 7]] := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_330) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_330)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_579) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_330) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_330) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_330)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_605) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_579) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_604) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_592) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_591) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_592) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_591)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_592) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_591) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_579) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_579) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_579) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_346) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_346)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_607 : FcLB (evalCNF [[0, 2], [0, 9], [2, 3], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_608 : FcLB (evalCNF [[2, 3], [3, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_609 : FcLB (evalCNF [[0, 2], [0, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_610 : FcLB (evalCNF [[3], [0, 2], [0, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_609

theorem s_COVER_W5_611 : FcLB (evalCNF [[3], [7], [0, 2], [0, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_610

theorem s_COVER_W5_612 : FcLB (evalCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 false = [[2], [9], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[2], [9], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 true = [[2, 3], [3, 5], [5, 7], [7, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 false = [[0], [3], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[0], [3], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 true = [[0, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 false = [[2], [5], [0, 9], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [5], [0, 9], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 true = [[0, 2], [0, 9], [5, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [0, 9], [5, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 false = [[3], [7], [0, 2], [0, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 2], [0, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 true = [[0, 2], [0, 9], [2, 3], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 9], [2, 3], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [0, 2], [2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [0, 2], [2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 true = [[0, 2], [0, 9], [2, 3], [3, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 false = [[0], [7], [2, 3], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[0], [7], [2, 3], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 true = [[0, 2], [2, 3], [3, 5], [5, 7]] := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_269 rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_260)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_275 rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_263)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_611 rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_272 rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_266 rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_275 rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_269 rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_269 rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_260)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_266 rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_275 rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_275 rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_263)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_266 rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_611 rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_607)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_266 rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_266 rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_613 : FcLB (evalCNF [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_612

theorem s_COVER_W5_614 : FcLB (evalCNF [[3, 5], [7, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_602

theorem s_COVER_W5_615 : FcLB (evalCNF [[6], [3, 5], [7, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_614

theorem s_COVER_W5_616 : FcLB (evalCNF [[5], [0, 6]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_580

theorem s_COVER_W5_617 : FcLB (evalCNF [[0, 6], [3, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_616

theorem s_COVER_W5_618 : FcLB (evalCNF [[7], [0, 6], [3, 5]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_617

theorem s_COVER_W5_619 : FcLB (evalCNF [[6], [7], [3, 5]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_596

theorem s_COVER_W5_620 : FcLB (evalCNF [[0, 6], [3, 5], [7, 9], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_333 s_COVER_W5_332 s_COVER_W5_615 s_COVER_W5_618 s_COVER_W5_619

theorem s_COVER_W5_621 : FcLB (evalCNF [[3, 5], [7, 9], [0, 2, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_620

theorem s_COVER_W5_622 : FcLB (evalCNF [[3, 5], [7, 9], [0, 2, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_620

theorem s_COVER_W5_623 : FcLB (evalCNF [[6, 7], [7, 9], [0, 1, 9]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_526

theorem s_COVER_W5_624 : FcLB (evalCNF [[6, 7], [7, 9], [0, 1, 9], [0, 2, 6]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_570 s_COVER_W5_623

theorem s_COVER_W5_625 : FcLB (evalCNF [[3], [6, 7], [7, 9], [0, 1, 9], [0, 2, 6]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_624

theorem s_COVER_W5_626 : FcLB (evalCNF [[3], [6, 7], [7, 9], [0, 1, 9], [0, 2, 6]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_624

theorem s_COVER_W5_627 : FcLB (evalCNF [[1], [2]]) 1 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_21

theorem s_COVER_W5_628 : FcLB (evalCNF [[0], [1]]) 1 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_51

theorem s_COVER_W5_629 : FcLB (evalCNF [[0, 1], [0, 2], [1, 2]]) 4 :=
  have hn : isNormCNF [[0, 1], [0, 2], [1, 2]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 2], [1, 2]] 0 false = [[1], [2]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 2], [1, 2]] 0 true = [[1, 2]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 2], [1, 2]] 1 false = [[0], [2]] := rfl
  have hn0_1 : isNormCNF [[0], [2]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 2], [1, 2]] 1 true = [[0, 2]] := rfl
  have hn1_1 : isNormCNF [[0, 2]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 2], [1, 2]] 2 false = [[0], [1]] := rfl
  have hn0_2 : isNormCNF [[0], [1]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 2], [1, 2]] 2 true = [[0, 1]] := rfl
  have hn1_2 : isNormCNF [[0, 1]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_627) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_627) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_32) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_32)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_627) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_627) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_32) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_32)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_628) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_482) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_628) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_482)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_630 : FcLB (evalCNF [[0, 1], [0, 2], [1, 2, 3]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_629

theorem s_COVER_W5_631 : FcLB (evalCNF [[0, 1], [0, 2, 6], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_630

theorem s_COVER_W5_632 : FcLB (evalCNF [[0, 1], [3, 5], [0, 2, 6], [1, 2, 3]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_631

theorem s_COVER_W5_633 : FcLB (evalCNF [[7], [0, 1], [3, 5], [0, 2, 6], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_632

theorem s_COVER_W5_634 : FcLB (evalCNF [[3, 5], [5, 6], [1, 2, 3]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_103

theorem s_COVER_W5_635 : FcLB (evalCNF [[3, 5], [5, 6], [0, 2, 6], [1, 2, 3]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_566 s_COVER_W5_634

theorem s_COVER_W5_636 : FcLB (evalCNF [[9], [3, 5], [5, 6], [0, 2, 6], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_635

theorem s_COVER_W5_637 : FcLB (evalCNF [[0, 1], [0, 2], [1, 2]]) 4 :=
  have hn : isNormCNF [[0, 1], [0, 2], [1, 2]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 2], [1, 2]] 0 false = [[1], [2]] := rfl
  have hn0_0 : isNormCNF [[1], [2]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 2], [1, 2]] 0 true = [[1, 2]] := rfl
  have hn1_0 : isNormCNF [[1, 2]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 2], [1, 2]] 1 false = [[0], [2]] := rfl
  have hn0_1 : isNormCNF [[0], [2]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 2], [1, 2]] 1 true = [[0, 2]] := rfl
  have hn1_1 : isNormCNF [[0, 2]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 2], [1, 2]] 2 false = [[0], [1]] := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 2], [1, 2]] 2 true = [[0, 1]] := rfl
  cnf_first_gate (vs := [0, 1, 2]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_627) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_627) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_32) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_32)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_628) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_482) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_628) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_482)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_628) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_482) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_628) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_482)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_638 : FcLB (evalCNF [[0, 2], [1, 2], [0, 1, 9]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_637

theorem s_COVER_W5_639 : FcLB (evalCNF [[1, 2], [0, 1, 9], [0, 2, 6]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_638

theorem s_COVER_W5_640 : FcLB (evalCNF [[1, 2], [7, 9], [0, 1, 9], [0, 2, 6]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_639

theorem s_COVER_W5_641 : FcLB (evalCNF [[5], [1, 2], [7, 9], [0, 1, 9], [0, 2, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_640

theorem s_COVER_W5_642 : FcLB (evalCNF [[0, 9], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_643 : FcLB (evalCNF [[5], [0, 9], [7, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_642

theorem s_COVER_W5_644 : FcLB (evalCNF [[2], [5], [0, 9], [7, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_643

theorem s_COVER_W5_645 : FcLB (evalCNF [[3, 5], [5, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_646 : FcLB (evalCNF [[9], [3, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_645

theorem s_COVER_W5_647 : FcLB (evalCNF [[2], [9], [3, 5], [5, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_646

theorem s_COVER_W5_648 : FcLB (evalCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 false = [[2], [9], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[2], [9], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 true = [[2, 3], [3, 5], [5, 7], [7, 9]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 false = [[0], [3], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[0], [3], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 true = [[0, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 false = [[2], [5], [0, 9], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [5], [0, 9], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 true = [[0, 2], [0, 9], [5, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [0, 9], [5, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 false = [[3], [7], [0, 2], [0, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 2], [0, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 true = [[0, 2], [0, 9], [2, 3], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 9], [2, 3], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [0, 2], [2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [0, 2], [2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 true = [[0, 2], [0, 9], [2, 3], [3, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 false = [[0], [7], [2, 3], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[0], [7], [2, 3], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 true = [[0, 2], [2, 3], [3, 5], [5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [2, 3], [3, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_647 rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_608)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_647 rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_608)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_647 rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_608)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_647 rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_608)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_647 rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_608)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_644 rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_205)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_611 rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_217 rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_220 rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_611 rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_644 rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_205)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_644 rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_205)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_611 rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_607)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_611 rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_607)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_217 rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_204)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_649 : FcLB (evalCNF [[0, 9], [2, 3], [3, 5], [7, 9], [0, 2, 6], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_648

theorem s_COVER_W5_650 : FcLB (evalCNF [[1, 9], [2, 6], [7, 9], [1, 2, 3]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_651 : FcLB (evalCNF [[2, 6], [3, 5], [5, 6], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_652 : FcLB (evalCNF [[2, 6], [3, 5], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_653 : FcLB (evalCNF [[2, 6], [3, 5], [1, 2, 3], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_651 s_COVER_W5_652

theorem s_COVER_W5_654 : FcLB (evalCNF [[1, 9], [3, 5], [7, 9], [1, 2, 3]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_655 : FcLB (evalCNF [[1, 9], [2, 6], [7, 9], [5, 6, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_656 : FcLB (evalCNF [[1, 9], [2, 6], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_657 : FcLB (evalCNF [[1, 9], [3, 5], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_658 : FcLB (evalCNF [[2, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_17

theorem s_COVER_W5_659 : FcLB (evalCNF [[1], [2, 6]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_658

theorem s_COVER_W5_660 : FcLB (evalCNF [[1, 9], [2, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_659

theorem s_COVER_W5_661 : FcLB (evalCNF [[3], [1, 9], [2, 6]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_660

theorem s_COVER_W5_662 : FcLB (evalCNF [[1], [3, 5]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_342

theorem s_COVER_W5_663 : FcLB (evalCNF [[1, 9], [3, 5]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_662

theorem s_COVER_W5_664 : FcLB (evalCNF [[2], [1, 9], [3, 5]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_663

theorem s_COVER_W5_665 : FcLB (evalCNF [[1, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_19

theorem s_COVER_W5_666 : FcLB (evalCNF [[2], [1, 9]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_665

theorem s_COVER_W5_667 : FcLB (evalCNF [[2], [3], [1, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_666

theorem s_COVER_W5_668 : FcLB (evalCNF [[1, 9], [2, 6], [3, 5], [1, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_656 s_COVER_W5_657 s_COVER_W5_661 s_COVER_W5_664 s_COVER_W5_667

theorem s_COVER_W5_669 : FcLB (evalCNF [[1, 9], [3, 5], [7, 9], [5, 6, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_670 : FcLB (evalCNF [[1, 9], [3, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_671 : FcLB (evalCNF [[2], [1, 9], [3, 5], [5, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_670

theorem s_COVER_W5_672 : FcLB (evalCNF [[1, 9], [2, 6], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_673 : FcLB (evalCNF [[3], [1, 9], [2, 6], [6, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_672

theorem s_COVER_W5_674 : FcLB (evalCNF [[9], [2, 6], [3, 5], [5, 6], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_566

theorem s_COVER_W5_675 : FcLB (evalCNF [[1, 2], [1, 9], [2, 6], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_676 : FcLB (evalCNF [[5], [1, 2], [1, 9], [2, 6], [7, 9]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_675

theorem s_COVER_W5_677 : FcLB (evalCNF [[2, 6], [3, 5], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_678 : FcLB (evalCNF [[5], [2, 6]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_658

theorem s_COVER_W5_679 : FcLB (evalCNF [[2, 6], [3, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_678

theorem s_COVER_W5_680 : FcLB (evalCNF [[7], [2, 6], [3, 5]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_679

theorem s_COVER_W5_681 : FcLB (evalCNF [[2, 6], [3, 5], [7, 9], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_333 s_COVER_W5_677 s_COVER_W5_615 s_COVER_W5_680 s_COVER_W5_619

theorem s_COVER_W5_682 : FcLB (evalCNF [[2, 3], [2, 6], [3, 5], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_683 : FcLB (evalCNF [[9], [2, 3], [2, 6], [3, 5], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_682

theorem s_COVER_W5_684 : FcLB (evalCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 1 false = [[9], [2, 3], [2, 6], [3, 5], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 6], [3, 5], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 1 true = [[2, 6], [3, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[2, 6], [3, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 2 false = [[6], [1, 3], [1, 9], [3, 5], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[6], [1, 3], [1, 9], [3, 5], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 2 true = [[1, 9], [3, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 3 false = [[5], [1, 2], [1, 9], [2, 6], [7, 9]] := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 3 true = [[1, 9], [2, 6], [7, 9], [5, 6, 7]] := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 5 false = [[3], [1, 9], [2, 6], [6, 7], [7, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [1, 9], [2, 6], [6, 7], [7, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 5 true = [[1, 9], [2, 6], [7, 9], [1, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 6], [7, 9], [1, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 6 false = [[2], [1, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hn0_6 : isNormCNF [[2], [1, 9], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 6 true = [[1, 9], [3, 5], [7, 9], [1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [3, 5], [7, 9], [1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 7 false = [[9], [2, 6], [3, 5], [5, 6], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[9], [2, 6], [3, 5], [5, 6], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 7 true = [[1, 9], [2, 6], [3, 5], [1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [2, 6], [3, 5], [1, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 9 false = [[1], [7], [2, 6], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [2, 6], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 9 true = [[2, 6], [3, 5], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[2, 6], [3, 5], [1, 2, 3], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_674) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_668) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_674) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_683) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_653) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_681) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_653)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_669)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_653) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_653)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_653) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_653)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_653) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_653)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_674) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_653) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_668) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_653)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_685 : FcLB (evalCNF [[7], [0, 1], [3, 5], [0, 2, 6], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_632

theorem s_COVER_W5_686 : FcLB (evalCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]]) 11 :=
  have hn : isNormCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 0 false = [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr1_0 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 0 true = [[3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 1 false = [[0, 9], [2, 3], [3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 1 true = [[3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 2 false = [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 2 true = [[3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 3 false = [[5], [1, 2], [7, 9], [0, 1, 9], [0, 2, 6]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [7, 9], [0, 1, 9], [0, 2, 6]] = true := rfl
  have hr1_3 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 3 true = [[7, 9], [0, 1, 9], [0, 2, 6], [5, 6, 7]] := rfl
  have hn1_3 : isNormCNF [[7, 9], [0, 1, 9], [0, 2, 6], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 5 false = [[3], [6, 7], [7, 9], [0, 1, 9], [0, 2, 6]] := rfl
  have hn0_5 : isNormCNF [[3], [6, 7], [7, 9], [0, 1, 9], [0, 2, 6]] = true := rfl
  have hr1_5 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 5 true = [[7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 6 false = [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn0_6 : isNormCNF [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr1_6 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 6 true = [[3, 5], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[3, 5], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 7 false = [[9], [3, 5], [5, 6], [0, 2, 6], [1, 2, 3]] := rfl
  have hr1_7 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 7 true = [[3, 5], [0, 1, 9], [0, 2, 6], [1, 2, 3]] := rfl
  have hr0_9 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 9 false = [[7], [0, 1], [3, 5], [0, 2, 6], [1, 2, 3]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [3, 5], [0, 2, 6], [1, 2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 9 true = [[3, 5], [0, 2, 6], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[3, 5], [0, 2, 6], [1, 2, 3], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_649) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_621)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_606)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_572) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_613)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_649) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_572) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_649) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_606)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_572) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_633) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_569)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_625) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_687 : FcLB (evalCNF [[2, 3], [2, 6], [3, 5], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_688 : FcLB (evalCNF [[2, 6], [3, 5], [1, 2, 3], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_687 s_COVER_W5_677

theorem s_COVER_W5_689 : FcLB (evalCNF [[2, 6], [7, 9], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_690 : FcLB (evalCNF [[7], [2, 6]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_658

theorem s_COVER_W5_691 : FcLB (evalCNF [[2, 6], [7, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_690

theorem s_COVER_W5_692 : FcLB (evalCNF [[5], [2, 6], [7, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_691

theorem s_COVER_W5_693 : FcLB (evalCNF [[2, 6], [3, 5], [7, 9], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_595 s_COVER_W5_689 s_COVER_W5_598 s_COVER_W5_692 s_COVER_W5_603

theorem s_COVER_W5_694 : FcLB (evalCNF [[1, 9], [2, 6], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_695 : FcLB (evalCNF [[3], [1, 9], [2, 6], [6, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_694

theorem s_COVER_W5_696 : FcLB (evalCNF [[1, 9], [2, 6], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_697 : FcLB (evalCNF [[1, 9], [2, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_666

theorem s_COVER_W5_698 : FcLB (evalCNF [[3], [1, 9], [2, 6]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_697

theorem s_COVER_W5_699 : FcLB (evalCNF [[2], [3, 5]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_342

theorem s_COVER_W5_700 : FcLB (evalCNF [[2, 6], [3, 5]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_699

theorem s_COVER_W5_701 : FcLB (evalCNF [[1], [2, 6], [3, 5]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_700

theorem s_COVER_W5_702 : FcLB (evalCNF [[1], [3], [2, 6]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_659

theorem s_COVER_W5_703 : FcLB (evalCNF [[1, 9], [2, 6], [3, 5], [1, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_696 s_COVER_W5_652 s_COVER_W5_698 s_COVER_W5_701 s_COVER_W5_702

theorem s_COVER_W5_704 : FcLB (evalCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 1 false = [[9], [2, 3], [2, 6], [3, 5], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 6], [3, 5], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 1 true = [[2, 6], [3, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[2, 6], [3, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 2 false = [[6], [1, 3], [1, 9], [3, 5], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[6], [1, 3], [1, 9], [3, 5], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 2 true = [[1, 9], [3, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 3 false = [[5], [1, 2], [1, 9], [2, 6], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [1, 9], [2, 6], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 3 true = [[1, 9], [2, 6], [7, 9], [5, 6, 7]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [2, 6], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 5 false = [[3], [1, 9], [2, 6], [6, 7], [7, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [1, 9], [2, 6], [6, 7], [7, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 5 true = [[1, 9], [2, 6], [7, 9], [1, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 6], [7, 9], [1, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 6 false = [[2], [1, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hr1_6 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 6 true = [[1, 9], [3, 5], [7, 9], [1, 2, 3]] := rfl
  have hr0_7 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 7 false = [[9], [2, 6], [3, 5], [5, 6], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[9], [2, 6], [3, 5], [5, 6], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 7 true = [[1, 9], [2, 6], [3, 5], [1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [2, 6], [3, 5], [1, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 9 false = [[1], [7], [2, 6], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [2, 6], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 9 true = [[2, 6], [3, 5], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[2, 6], [3, 5], [1, 2, 3], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_695) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_695) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_683) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_683) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_693) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_693)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_683) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_688) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_693) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_688)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_669)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_688) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_688)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_688) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_688)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_695) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_695) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_695) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_688) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_688)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_674) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_688) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_703) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_688)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_705 : FcLB (evalCNF [[1, 2, 3], [2, 4, 6], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_191

theorem s_COVER_W5_706 : FcLB (evalCNF [[1, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_705

theorem s_COVER_W5_707 : FcLB (evalCNF [[1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_192

theorem s_COVER_W5_708 : FcLB (evalCNF [[5, 6], [2, 4, 6], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_413

theorem s_COVER_W5_709 : FcLB (evalCNF [[2, 4, 6], [3, 4, 5], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_708

theorem s_COVER_W5_710 : FcLB (evalCNF [[7, 9], [2, 4, 6], [3, 4, 5], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_709

theorem s_COVER_W5_711 : FcLB (evalCNF [[1, 2], [1, 9], [2, 4], [4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_712 : FcLB (evalCNF [[1, 9], [4, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_713 : FcLB (evalCNF [[1, 2], [1, 9], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_714 : FcLB (evalCNF [[2, 4], [4, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_715 : FcLB (evalCNF [[1, 2], [2, 4], [4, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_716 : FcLB (evalCNF [[1, 2], [1, 9], [2, 4], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_717 : FcLB (evalCNF [[2], [1, 9], [7, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_377

theorem s_COVER_W5_718 : FcLB (evalCNF [[2], [5], [1, 9], [7, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_717

theorem s_COVER_W5_719 : FcLB (evalCNF [[1, 2], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_720 : FcLB (evalCNF [[9], [1, 2], [2, 4]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_719

theorem s_COVER_W5_721 : FcLB (evalCNF [[5], [9], [1, 2], [2, 4]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_720

theorem s_COVER_W5_722 : FcLB (evalCNF [[4], [5, 7], [7, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_267

theorem s_COVER_W5_723 : FcLB (evalCNF [[1], [4], [5, 7], [7, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_722

theorem s_COVER_W5_724 : FcLB (evalCNF [[2, 4], [4, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_725 : FcLB (evalCNF [[7], [2, 4], [4, 5]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_724

theorem s_COVER_W5_726 : FcLB (evalCNF [[1], [7], [2, 4], [4, 5]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_725

theorem s_COVER_W5_727 : FcLB (evalCNF [[4, 5], [5, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_728 : FcLB (evalCNF [[2], [4, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_727

theorem s_COVER_W5_729 : FcLB (evalCNF [[2], [9], [4, 5], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_728

theorem s_COVER_W5_730 : FcLB (evalCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 false = [[2], [9], [4, 5], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [4, 5], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 true = [[2, 4], [4, 5], [5, 7], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 false = [[1], [4], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [4], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 true = [[1, 9], [4, 5], [5, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 false = [[2], [5], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[2], [5], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 true = [[1, 2], [1, 9], [5, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [5, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 false = [[4], [7], [1, 2], [1, 9]] := rfl
  have hn0_5 : isNormCNF [[4], [7], [1, 2], [1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 true = [[1, 2], [1, 9], [2, 4], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [1, 2], [2, 4]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [1, 2], [2, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 true = [[1, 2], [1, 9], [2, 4], [4, 5]] := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 false = [[1], [7], [2, 4], [4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [2, 4], [4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 true = [[1, 2], [2, 4], [4, 5], [5, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 4], [4, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_723 rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_712)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_718 rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_713)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_729 rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_714)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_721 rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_729 rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_714)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_723 rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_712)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_723 rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_712)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_721 rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_723 rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_712)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_718 rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_713)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_721 rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_718 rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_713)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_721 rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_726 rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_721 rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_711)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_731 : FcLB (evalCNF [[1, 2], [1, 9], [4, 5], [7, 9], [2, 4, 6], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_730

theorem s_COVER_W5_732 : FcLB (evalCNF [[2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]]) 8 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_289 s_COVER_W5_228

theorem s_COVER_W5_733 : FcLB (evalCNF [[9], [2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_732

theorem s_COVER_W5_734 : FcLB (evalCNF [[6], [2, 3]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_223

theorem s_COVER_W5_735 : FcLB (evalCNF [[2, 3], [5, 6]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_734

theorem s_COVER_W5_736 : FcLB (evalCNF [[2, 3], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_737 : FcLB (evalCNF [[2, 3], [2, 4, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_736

theorem s_COVER_W5_738 : FcLB (evalCNF [[2, 3], [3, 4, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_493

theorem s_COVER_W5_739 : FcLB (evalCNF [[2, 6], [5, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_740 : FcLB (evalCNF [[5, 6], [2, 4, 6]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_739

theorem s_COVER_W5_741 : FcLB (evalCNF [[6], [2, 3], [3, 4]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_493

theorem s_COVER_W5_742 : FcLB (evalCNF [[2, 3], [2, 6], [3, 5], [5, 6]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_743 : FcLB (evalCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]]) 6 :=
  have hn : isNormCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 2 false = [[3], [4, 6], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[3], [4, 6], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 2 true = [[5, 6], [3, 4, 5]] := rfl
  have hn1_2 : isNormCNF [[5, 6], [3, 4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 3 false = [[2], [4, 5], [5, 6]] := rfl
  have hn0_3 : isNormCNF [[2], [4, 5], [5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 3 true = [[5, 6], [2, 4, 6]] := rfl
  have hn1_3 : isNormCNF [[5, 6], [2, 4, 6]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 4 false = [[2, 3], [2, 6], [3, 5], [5, 6]] := rfl
  have hn0_4 : isNormCNF [[2, 3], [2, 6], [3, 5], [5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 4 true = [[2, 3], [5, 6]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 5 false = [[6], [2, 3], [3, 4]] := rfl
  have hr1_5 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 5 true = [[2, 3], [2, 4, 6]] := rfl
  have hr0_6 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 6 false = [[5], [2, 3], [2, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [2, 3], [2, 4]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 6 true = [[2, 3], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_284) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_740) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_284) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_740)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_742) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_735) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_742) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_735)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_741) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_737) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_741) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_737)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_287) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_738) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_287) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_738)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_284) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_284) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_740) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_740)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_741) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_737) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_741) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_737)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_287) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_738) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_287) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_738)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_741) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_737) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_741) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_737)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_287) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_738) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_287) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_738)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_741) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_741) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_737) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_737)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_744 : FcLB (evalCNF [[4, 5], [5, 6], [2, 4, 6]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_321

theorem s_COVER_W5_745 : FcLB (evalCNF [[5, 6], [2, 4, 6], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_744

theorem s_COVER_W5_746 : FcLB (evalCNF [[5, 6], [1, 2, 3], [2, 4, 6], [3, 4, 5]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_743 s_COVER_W5_745

theorem s_COVER_W5_747 : FcLB (evalCNF [[9], [5, 6], [1, 2, 3], [2, 4, 6], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_746

theorem s_COVER_W5_748 : FcLB (evalCNF [[2, 4], [4, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_749 : FcLB (evalCNF [[1, 2], [1, 9], [2, 4], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
