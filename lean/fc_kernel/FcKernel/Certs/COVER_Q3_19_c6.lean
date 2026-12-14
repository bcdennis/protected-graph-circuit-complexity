import FcKernel.DagDescent
import FcKernel.Certs.COVER_Q3_19_c0
import FcKernel.Certs.COVER_Q3_19_c1
import FcKernel.Certs.COVER_Q3_19_c2
import FcKernel.Certs.COVER_Q3_19_c3
import FcKernel.Certs.COVER_Q3_19_c4
import FcKernel.Certs.COVER_Q3_19_c5

namespace FcKernel.Certs

theorem s_COVER_Q3_19_1500 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7], [7, 11], [9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1499

theorem s_COVER_Q3_19_1501 : FcLB (evalCNF [[1, 5], [5, 7], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1502 : FcLB (evalCNF [[0], [1, 5], [5, 7], [7, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1501

theorem s_COVER_Q3_19_1503 : FcLB (evalCNF [[0, 1], [1, 5], [5, 7], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1504 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7], [7, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1502 s_COVER_Q3_19_1503

theorem s_COVER_Q3_19_1505 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1504

theorem s_COVER_Q3_19_1506 : FcLB (evalCNF [[0, 4], [4, 8], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1507 : FcLB (evalCNF [[1], [0, 4], [4, 8], [8, 9]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1506

theorem s_COVER_Q3_19_1508 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [8, 9]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1507 s_COVER_Q3_19_1459

theorem s_COVER_Q3_19_1509 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [8, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1508

theorem s_COVER_Q3_19_1510 : FcLB (evalCNF [[5], [4, 8], [7, 11], [8, 9], [9, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47

theorem s_COVER_Q3_19_1511 : FcLB (evalCNF [[0], [5], [4, 8], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1510

theorem s_COVER_Q3_19_1512 : FcLB (evalCNF [[8], [1, 5], [5, 7], [7, 11], [9, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_93

theorem s_COVER_Q3_19_1513 : FcLB (evalCNF [[0], [8], [1, 5], [5, 7], [7, 11], [9, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1512

theorem s_COVER_Q3_19_1514 : FcLB (evalCNF [[7], [0, 4], [4, 8], [8, 9], [9, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1495

theorem s_COVER_Q3_19_1515 : FcLB (evalCNF [[1], [7], [0, 4], [4, 8], [8, 9], [9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1514

theorem s_COVER_Q3_19_1516 : FcLB (evalCNF [[11], [0, 1], [0, 4], [4, 8], [8, 9]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1459

theorem s_COVER_Q3_19_1517 : FcLB (evalCNF [[5], [11], [0, 1], [0, 4], [4, 8], [8, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1516

theorem s_COVER_Q3_19_1518 : FcLB (evalCNF [[9], [0, 1], [1, 5], [5, 7], [7, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1503

theorem s_COVER_Q3_19_1519 : FcLB (evalCNF [[4], [9], [0, 1], [1, 5], [5, 7], [7, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1518

theorem s_COVER_Q3_19_1520 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1521 : FcLB (evalCNF [[11], [0, 1], [0, 4], [1, 5], [5, 7]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1520

theorem s_COVER_Q3_19_1522 : FcLB (evalCNF [[8], [11], [0, 1], [0, 4], [1, 5], [5, 7]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1521

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1523 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 0 false = [[1], [4], [5, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [5, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 0 true = [[1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 1 false = [[0], [5], [4, 8], [7, 11], [8, 9], [9, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [5], [4, 8], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 1 true = [[0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 4 false = [[0], [8], [1, 5], [5, 7], [7, 11], [9, 11]] := rfl
  have hn0_4 : isNormCNF [[0], [8], [1, 5], [5, 7], [7, 11], [9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 4 true = [[0, 1], [1, 5], [5, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 5], [5, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 5 false = [[1], [7], [0, 4], [4, 8], [8, 9], [9, 11]] := rfl
  have hn0_5 : isNormCNF [[1], [7], [0, 4], [4, 8], [8, 9], [9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 5 true = [[0, 1], [0, 4], [4, 8], [7, 11], [8, 9], [9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 4], [4, 8], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 7 false = [[5], [11], [0, 1], [0, 4], [4, 8], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [11], [0, 1], [0, 4], [4, 8], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 7 true = [[0, 1], [0, 4], [1, 5], [4, 8], [8, 9], [9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 8], [8, 9], [9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 8 false = [[4], [9], [0, 1], [1, 5], [5, 7], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [9], [0, 1], [1, 5], [5, 7], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 8 true = [[0, 1], [0, 4], [1, 5], [5, 7], [7, 11], [9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [1, 5], [5, 7], [7, 11], [9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 9 false = [[8], [11], [0, 1], [0, 4], [1, 5], [5, 7]] := rfl
  have hn0_9 : isNormCNF [[8], [11], [0, 1], [0, 4], [1, 5], [5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 9 true = [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 11 false = [[7], [9], [0, 1], [0, 4], [1, 5], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[7], [9], [0, 1], [0, 4], [1, 5], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 11 true = [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [8, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [8, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1480 rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1480 rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1480 rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1480 rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1497) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1480 rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1500) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1480 rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1480 rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1509) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1484)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1511 rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1511 rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1511 rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1497) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1511 rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1500) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1511 rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1511 rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1509) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1513 rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1513 rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1497) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1513 rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1500) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1513 rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1513 rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1509) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1515 rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1497) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1515 rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1500) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1515 rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1515 rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1509) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1492)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1517 rfl (le_of_ble rfl) s_COVER_Q3_19_1497) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1500) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1497) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1497)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1517 rfl (le_of_ble rfl) s_COVER_Q3_19_1497) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1497) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1497)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1517 rfl (le_of_ble rfl) s_COVER_Q3_19_1497) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1509) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1497) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1497)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1519 rfl (le_of_ble rfl) s_COVER_Q3_19_1500) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1500) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1500)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1519 rfl (le_of_ble rfl) s_COVER_Q3_19_1500) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1509) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1500) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1500)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1522 rfl (le_of_ble rfl) s_COVER_Q3_19_1505) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1509) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1524 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1523

theorem s_COVER_Q3_19_1525 : FcLB (evalCNF [[0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1439

theorem s_COVER_Q3_19_1526 : FcLB (evalCNF [[5], [0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1525

theorem s_COVER_Q3_19_1527 : FcLB (evalCNF [[0, 1], [0, 4], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1475

theorem s_COVER_Q3_19_1528 : FcLB (evalCNF [[4], [5, 7], [7, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_794

theorem s_COVER_Q3_19_1529 : FcLB (evalCNF [[1], [4], [5, 7], [7, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1528

theorem s_COVER_Q3_19_1530 : FcLB (evalCNF [[1, 5], [4, 10], [5, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1531 : FcLB (evalCNF [[0, 1], [1, 5], [5, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1532 : FcLB (evalCNF [[0, 1], [0, 4], [4, 10], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1533 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1534 : FcLB (evalCNF [[4, 10], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1535 : FcLB (evalCNF [[5], [4, 10], [7, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1534

theorem s_COVER_Q3_19_1536 : FcLB (evalCNF [[0], [5], [4, 10], [7, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1535

theorem s_COVER_Q3_19_1537 : FcLB (evalCNF [[10], [1, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_107

theorem s_COVER_Q3_19_1538 : FcLB (evalCNF [[0], [10], [1, 5], [5, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1537

theorem s_COVER_Q3_19_1539 : FcLB (evalCNF [[7], [0, 4], [4, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_844

theorem s_COVER_Q3_19_1540 : FcLB (evalCNF [[1], [7], [0, 4], [4, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1539

theorem s_COVER_Q3_19_1541 : FcLB (evalCNF [[0, 1], [0, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1542 : FcLB (evalCNF [[10], [0, 1], [0, 4]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1541

theorem s_COVER_Q3_19_1543 : FcLB (evalCNF [[5], [10], [0, 1], [0, 4]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1542

theorem s_COVER_Q3_19_1544 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 0 false = [[1], [4], [5, 7], [7, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [5, 7], [7, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 0 true = [[1, 5], [4, 10], [5, 7], [7, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 1 false = [[0], [5], [4, 10], [7, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [5], [4, 10], [7, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 1 true = [[0, 4], [4, 10], [5, 7], [7, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [4, 10], [5, 7], [7, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 4 false = [[0], [10], [1, 5], [5, 7]] := rfl
  have hn0_4 : isNormCNF [[0], [10], [1, 5], [5, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 4 true = [[0, 1], [1, 5], [5, 7], [7, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 5], [5, 7], [7, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 5 false = [[1], [7], [0, 4], [4, 10]] := rfl
  have hn0_5 : isNormCNF [[1], [7], [0, 4], [4, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 5 true = [[0, 1], [0, 4], [4, 10], [7, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 4], [4, 10], [7, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 7 false = [[5], [10], [0, 1], [0, 4]] := rfl
  have hn0_7 : isNormCNF [[5], [10], [0, 1], [0, 4]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 7 true = [[0, 1], [0, 4], [1, 5], [4, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 10 false = [[4], [7], [0, 1], [1, 5]] := rfl
  have hn0_10 : isNormCNF [[4], [7], [0, 1], [1, 5]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 10 true = [[0, 1], [0, 4], [1, 5], [5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 4], [1, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1529 rfl (le_of_ble rfl) s_COVER_Q3_19_1530) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_909) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1530) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1530)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1529 rfl (le_of_ble rfl) s_COVER_Q3_19_1530) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1531) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1530) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1530)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1529 rfl (le_of_ble rfl) s_COVER_Q3_19_1530) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1532) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1530) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1530)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1529 rfl (le_of_ble rfl) s_COVER_Q3_19_1530) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1533) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1530) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1530)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1529 rfl (le_of_ble rfl) s_COVER_Q3_19_1530) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1520) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1530) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1530)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1536 rfl (le_of_ble rfl) s_COVER_Q3_19_909) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1531) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_909) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_909)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1536 rfl (le_of_ble rfl) s_COVER_Q3_19_909) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1532) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_909) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_909)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1536 rfl (le_of_ble rfl) s_COVER_Q3_19_909) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1533) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_909) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_909)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1536 rfl (le_of_ble rfl) s_COVER_Q3_19_909) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1520) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_909) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_909)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1538 rfl (le_of_ble rfl) s_COVER_Q3_19_1531) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1532) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1531) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1531)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1538 rfl (le_of_ble rfl) s_COVER_Q3_19_1531) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1533) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1531) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1531)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1538 rfl (le_of_ble rfl) s_COVER_Q3_19_1531) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1520) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1531) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1531)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1540 rfl (le_of_ble rfl) s_COVER_Q3_19_1532) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1533) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1532) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1532)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1540 rfl (le_of_ble rfl) s_COVER_Q3_19_1532) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1520) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1532) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1532)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1543 rfl (le_of_ble rfl) s_COVER_Q3_19_1533) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1520) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1533) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1533)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1545 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1544

theorem s_COVER_Q3_19_1546 : FcLB (evalCNF [[0, 1], [0, 4], [4, 10], [5, 7], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1545

theorem s_COVER_Q3_19_1547 : FcLB (evalCNF [[9], [0, 1], [0, 4], [4, 10], [5, 7], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1546

theorem s_COVER_Q3_19_1548 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1452

theorem s_COVER_Q3_19_1549 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1451

theorem s_COVER_Q3_19_1550 : FcLB (evalCNF [[8], [0, 1], [0, 4], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1549

theorem s_COVER_Q3_19_1551 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1545

theorem s_COVER_Q3_19_1552 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [1, 5, 6], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1551

theorem s_COVER_Q3_19_1553 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1523

theorem s_COVER_Q3_19_1554 : FcLB (evalCNF [[0], [5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1412

theorem s_COVER_Q3_19_1555 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [6, 9], [8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1473

theorem s_COVER_Q3_19_1556 : FcLB (evalCNF [[7], [0, 1], [0, 4], [1, 6], [6, 9], [8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1555

theorem s_COVER_Q3_19_1557 : FcLB (evalCNF [[6, 9], [8, 9], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1558 : FcLB (evalCNF [[7], [6, 9], [8, 9], [8, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1557

theorem s_COVER_Q3_19_1559 : FcLB (evalCNF [[5, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1558 s_COVER_Q3_19_779

theorem s_COVER_Q3_19_1560 : FcLB (evalCNF [[5, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1559

theorem s_COVER_Q3_19_1561 : FcLB (evalCNF [[0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1560

theorem s_COVER_Q3_19_1562 : FcLB (evalCNF [[0, 4], [8, 9], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1563 : FcLB (evalCNF [[0], [8, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_704

theorem s_COVER_Q3_19_1564 : FcLB (evalCNF [[0, 4], [8, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1563

theorem s_COVER_Q3_19_1565 : FcLB (evalCNF [[10], [0, 4], [8, 9]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1564

theorem s_COVER_Q3_19_1566 : FcLB (evalCNF [[0, 4], [7, 10], [8, 9], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_699 s_COVER_Q3_19_1562 s_COVER_Q3_19_702 s_COVER_Q3_19_1565 s_COVER_Q3_19_709

theorem s_COVER_Q3_19_1567 : FcLB (evalCNF [[0, 4], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1566

theorem s_COVER_Q3_19_1568 : FcLB (evalCNF [[0, 1], [0, 4], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1567

theorem s_COVER_Q3_19_1569 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]]) 12 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1554 s_COVER_Q3_19_1556 s_COVER_Q3_19_1561 s_COVER_Q3_19_1568 s_COVER_Q3_19_1567

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1570 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 false = [[1], [4], [5, 7], [8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [5, 7], [8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 true = [[5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 false = [[0], [5, 6], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [5, 6], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 true = [[0, 4], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[0], [5, 7], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0], [5, 7], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[0, 1], [5, 7], [8, 9], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [5, 7], [8, 9], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 false = [[7], [0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[7], [0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 1], [0, 4], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 4], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[0, 1], [0, 4], [1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [0, 4], [1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 1], [0, 4], [5, 7], [8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 4], [5, 7], [8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[5], [0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[5], [0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 1], [0, 4], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[9], [0, 1], [0, 4], [4, 10], [5, 7], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 1], [0, 4], [4, 10], [5, 7], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 1], [0, 4], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[8], [0, 1], [0, 4], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [0, 4], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 1], [0, 4], [5, 7], [1, 5, 6], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [5, 7], [1, 5, 6], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[0, 1], [0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 1], [0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 1], [0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 1], [0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1527) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1548) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1552) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km4 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km4 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1442)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1441)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1453)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1477)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1527) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1527) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1527) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1527) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1527)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1548) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1548) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1548) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1548)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1552) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1552) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1552)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1571 : FcLB (evalCNF [[3], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_192

theorem s_COVER_Q3_19_1572 : FcLB (evalCNF [[3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_192

theorem s_COVER_Q3_19_1573 : FcLB (evalCNF [[0, 3], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1571 s_COVER_Q3_19_1572

theorem s_COVER_Q3_19_1574 : FcLB (evalCNF [[0, 3], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1573

theorem s_COVER_Q3_19_1575 : FcLB (evalCNF [[8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1003

theorem s_COVER_Q3_19_1576 : FcLB (evalCNF [[1], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_192

theorem s_COVER_Q3_19_1577 : FcLB (evalCNF [[1, 6], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_192

theorem s_COVER_Q3_19_1578 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1576 s_COVER_Q3_19_1577

theorem s_COVER_Q3_19_1579 : FcLB (evalCNF [[0, 1], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1578

theorem s_COVER_Q3_19_1580 : FcLB (evalCNF [[3], [6, 9], [7, 10], [8, 9], [8, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779

theorem s_COVER_Q3_19_1581 : FcLB (evalCNF [[1], [3], [6, 9], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1580

theorem s_COVER_Q3_19_1582 : FcLB (evalCNF [[3, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1558 s_COVER_Q3_19_779

theorem s_COVER_Q3_19_1583 : FcLB (evalCNF [[1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1582

theorem s_COVER_Q3_19_1584 : FcLB (evalCNF [[0, 3], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1582

theorem s_COVER_Q3_19_1585 : FcLB (evalCNF [[6], [7, 10], [8, 9], [8, 10]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_190

theorem s_COVER_Q3_19_1586 : FcLB (evalCNF [[1, 6], [6, 9], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1585 s_COVER_Q3_19_779

theorem s_COVER_Q3_19_1587 : FcLB (evalCNF [[0, 1], [1, 6], [6, 9], [7, 10], [8, 9], [8, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1586

theorem s_COVER_Q3_19_1588 : FcLB (evalCNF [[3], [7, 10], [8, 9], [8, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_190

theorem s_COVER_Q3_19_1589 : FcLB (evalCNF [[3, 7], [7, 10], [8, 9], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1590 : FcLB (evalCNF [[0, 3], [3, 7], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1588 s_COVER_Q3_19_1589

theorem s_COVER_Q3_19_1591 : FcLB (evalCNF [[0, 1], [0, 3], [3, 7], [7, 10], [8, 9], [8, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1590

theorem s_COVER_Q3_19_1592 : FcLB (evalCNF [[1], [6, 9], [8, 9], [8, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1557

theorem s_COVER_Q3_19_1593 : FcLB (evalCNF [[1, 6], [6, 9], [8, 9], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1594 : FcLB (evalCNF [[0, 1], [1, 6], [6, 9], [8, 9], [8, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1592 s_COVER_Q3_19_1593

theorem s_COVER_Q3_19_1595 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [6, 9], [8, 9], [8, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1594

theorem s_COVER_Q3_19_1596 : FcLB (evalCNF [[0, 3], [3, 7], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1597 : FcLB (evalCNF [[1], [0, 3], [3, 7], [7, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1596

theorem s_COVER_Q3_19_1598 : FcLB (evalCNF [[0, 1], [0, 3], [3, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1599 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [7, 10]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1597 s_COVER_Q3_19_1598

theorem s_COVER_Q3_19_1600 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1599

theorem s_COVER_Q3_19_1601 : FcLB (evalCNF [[3, 7], [7, 10], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1602 : FcLB (evalCNF [[0], [3, 7], [7, 10], [8, 10]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1601

theorem s_COVER_Q3_19_1603 : FcLB (evalCNF [[0, 1], [0, 3], [3, 7], [7, 10], [8, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1602 s_COVER_Q3_19_1027

theorem s_COVER_Q3_19_1604 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [7, 10], [8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1603

theorem s_COVER_Q3_19_1605 : FcLB (evalCNF [[1, 6], [6, 9], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1606 : FcLB (evalCNF [[0], [1, 6], [6, 9], [8, 9]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1605

theorem s_COVER_Q3_19_1607 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [6, 9], [8, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1606 s_COVER_Q3_19_1458

theorem s_COVER_Q3_19_1608 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [8, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1607

theorem s_COVER_Q3_19_1609 : FcLB (evalCNF [[6], [3, 7], [7, 10], [8, 9], [8, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1589

theorem s_COVER_Q3_19_1610 : FcLB (evalCNF [[0], [6], [3, 7], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1609

theorem s_COVER_Q3_19_1611 : FcLB (evalCNF [[7], [1, 6], [6, 9], [8, 9], [8, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1593

theorem s_COVER_Q3_19_1612 : FcLB (evalCNF [[0], [7], [1, 6], [6, 9], [8, 9], [8, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1611

theorem s_COVER_Q3_19_1613 : FcLB (evalCNF [[9], [0, 3], [3, 7], [7, 10], [8, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1027

theorem s_COVER_Q3_19_1614 : FcLB (evalCNF [[1], [9], [0, 3], [3, 7], [7, 10], [8, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1613

theorem s_COVER_Q3_19_1615 : FcLB (evalCNF [[10], [0, 1], [1, 6], [6, 9], [8, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1458

theorem s_COVER_Q3_19_1616 : FcLB (evalCNF [[3], [10], [0, 1], [1, 6], [6, 9], [8, 9]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1615

theorem s_COVER_Q3_19_1617 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1618 : FcLB (evalCNF [[10], [0, 1], [0, 3], [1, 6], [3, 7]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1617

theorem s_COVER_Q3_19_1619 : FcLB (evalCNF [[9], [10], [0, 1], [0, 3], [1, 6], [3, 7]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1618

theorem s_COVER_Q3_19_1620 : FcLB (evalCNF [[8], [0, 1], [0, 3], [3, 7], [7, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1598

theorem s_COVER_Q3_19_1621 : FcLB (evalCNF [[6], [8], [0, 1], [0, 3], [3, 7], [7, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1620

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1622 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 0 false = [[1], [3], [6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 0 true = [[1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 1 false = [[0], [6], [3, 7], [7, 10], [8, 9], [8, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [3, 7], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 1 true = [[0, 3], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 3 false = [[0], [7], [1, 6], [6, 9], [8, 9], [8, 10]] := rfl
  have hn0_3 : isNormCNF [[0], [7], [1, 6], [6, 9], [8, 9], [8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 3 true = [[0, 1], [1, 6], [6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 6], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 6 false = [[1], [9], [0, 3], [3, 7], [7, 10], [8, 10]] := rfl
  have hn0_6 : isNormCNF [[1], [9], [0, 3], [3, 7], [7, 10], [8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 6 true = [[0, 1], [0, 3], [3, 7], [7, 10], [8, 9], [8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 3], [3, 7], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 7 false = [[3], [10], [0, 1], [1, 6], [6, 9], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[3], [10], [0, 1], [1, 6], [6, 9], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 7 true = [[0, 1], [0, 3], [1, 6], [6, 9], [8, 9], [8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 3], [1, 6], [6, 9], [8, 9], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 8 false = [[9], [10], [0, 1], [0, 3], [1, 6], [3, 7]] := rfl
  have hn0_8 : isNormCNF [[9], [10], [0, 1], [0, 3], [1, 6], [3, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 8 true = [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 9 false = [[6], [8], [0, 1], [0, 3], [3, 7], [7, 10]] := rfl
  have hn0_9 : isNormCNF [[6], [8], [0, 1], [0, 3], [3, 7], [7, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 9 true = [[0, 1], [0, 3], [1, 6], [3, 7], [7, 10], [8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [7, 10], [8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 10 false = [[7], [8], [0, 1], [0, 3], [1, 6], [6, 9]] := rfl
  have hn0_10 : isNormCNF [[7], [8], [0, 1], [0, 3], [1, 6], [6, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 10 true = [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [8, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [8, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1581 rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1581 rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1581 rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1581 rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1595) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1581 rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1581 rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1604) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1581 rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1608) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1610 rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1610 rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1610 rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1595) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1610 rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1610 rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1604) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1610 rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1608) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1584)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1612 rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1612 rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1595) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1612 rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1612 rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1604) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1612 rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1608) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1587)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1614 rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1595) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1614 rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1614 rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1604) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1614 rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1608) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1591)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1616 rfl (le_of_ble rfl) s_COVER_Q3_19_1595) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1595) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1595)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1616 rfl (le_of_ble rfl) s_COVER_Q3_19_1595) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1604) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1595) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1595)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1616 rfl (le_of_ble rfl) s_COVER_Q3_19_1595) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1608) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1595) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1595)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1619 rfl (le_of_ble rfl) s_COVER_Q3_19_1600) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1604) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1619 rfl (le_of_ble rfl) s_COVER_Q3_19_1600) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1608) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1621 rfl (le_of_ble rfl) s_COVER_Q3_19_1604) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1608) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1604) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1604)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1623 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1622

theorem s_COVER_Q3_19_1624 : FcLB (evalCNF [[1], [3], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1571

theorem s_COVER_Q3_19_1625 : FcLB (evalCNF [[3, 7], [8, 9], [8, 10], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1626 : FcLB (evalCNF [[6], [3, 7], [8, 9], [8, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1625

theorem s_COVER_Q3_19_1627 : FcLB (evalCNF [[8, 9], [8, 10], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1628 : FcLB (evalCNF [[7], [8, 9], [8, 10], [9, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1627

theorem s_COVER_Q3_19_1629 : FcLB (evalCNF [[3, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1628 s_COVER_Q3_19_189

theorem s_COVER_Q3_19_1630 : FcLB (evalCNF [[1], [3, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1629

theorem s_COVER_Q3_19_1631 : FcLB (evalCNF [[1, 6], [8, 9], [8, 10], [6, 9, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1632 : FcLB (evalCNF [[7], [1, 6], [8, 9], [8, 10], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1631

theorem s_COVER_Q3_19_1633 : FcLB (evalCNF [[1, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_801 s_COVER_Q3_19_802

theorem s_COVER_Q3_19_1634 : FcLB (evalCNF [[3], [1, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1633

theorem s_COVER_Q3_19_1635 : FcLB (evalCNF [[1, 6], [3, 7], [6, 9, 11], [7, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1636 : FcLB (evalCNF [[1, 6], [3, 7], [6, 11], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1637 : FcLB (evalCNF [[8], [1, 6], [3, 7], [6, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1636

theorem s_COVER_Q3_19_1638 : FcLB (evalCNF [[3, 7], [8, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1639 : FcLB (evalCNF [[1], [3, 7], [8, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1638

theorem s_COVER_Q3_19_1640 : FcLB (evalCNF [[1, 6], [3, 7], [8, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1639

theorem s_COVER_Q3_19_1641 : FcLB (evalCNF [[1, 6], [3, 7], [7, 11], [6, 9, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1642 : FcLB (evalCNF [[8], [1, 6], [3, 7], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1641

theorem s_COVER_Q3_19_1643 : FcLB (evalCNF [[1, 6], [8, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1644 : FcLB (evalCNF [[3], [1, 6], [8, 9], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1643

theorem s_COVER_Q3_19_1645 : FcLB (evalCNF [[1, 6], [3, 7], [8, 9], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1644

theorem s_COVER_Q3_19_1646 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_COVER_Q3_19_1647 : FcLB (evalCNF [[3, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1646

theorem s_COVER_Q3_19_1648 : FcLB (evalCNF [[1], [3, 7]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1647

theorem s_COVER_Q3_19_1649 : FcLB (evalCNF [[1, 6], [3, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1648

theorem s_COVER_Q3_19_1650 : FcLB (evalCNF [[10], [1, 6], [3, 7]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1649

theorem s_COVER_Q3_19_1651 : FcLB (evalCNF [[9], [10], [1, 6], [3, 7]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1650

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1652 : FcLB (evalCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  have hn : isNormCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 1 false = [[6], [3, 7], [8, 9], [8, 10], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[6], [3, 7], [8, 9], [8, 10], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 1 true = [[3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_3 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 3 false = [[7], [1, 6], [8, 9], [8, 10], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[7], [1, 6], [8, 9], [8, 10], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 3 true = [[1, 6], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[1], [3, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[1], [3, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[3, 7], [8, 9], [8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 7], [8, 9], [8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[3], [1, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[3], [1, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[1, 6], [8, 9], [8, 10], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [8, 9], [8, 10], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[9], [10], [1, 6], [3, 7]] := rfl
  have hn0_8 : isNormCNF [[9], [10], [1, 6], [3, 7]] = true := rfl
  have hr1_8 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[1, 6], [3, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 6], [3, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[8], [1, 6], [3, 7], [6, 11], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[8], [1, 6], [3, 7], [6, 11], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[1, 6], [3, 7], [8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [3, 7], [8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[8], [1, 6], [3, 7], [7, 11], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[8], [1, 6], [3, 7], [7, 11], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[1, 6], [3, 7], [8, 9], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [3, 7], [8, 9], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[1, 6], [3, 7], [8, 9], [8, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [3, 7], [8, 9], [8, 10]] = true := rfl
  cnf_first_gate_ext (vs := [1, 3, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572)) (fg_ext_base (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_COVER_Q3_19_1572))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1626)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1572))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577)) (fg_ext_base (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_COVER_Q3_19_1577))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1632)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1577))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km3 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1635))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1637)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1640))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1642)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1645))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583)) (fg_ext_base (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1630))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1635))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1637)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1640))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1642)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1645))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583)) (fg_ext_base (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1634))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1637)) (fg_ext_base (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1640)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1635)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1635))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1642)) (fg_ext_base (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1645)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1635)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1635))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_COVER_Q3_19_1583)) (fg_km13 (U := [(1, false), (3, false), (6, true), (7, true), (11, true)]) (R := [(6, true), (7, true)]) hn hn1_11 hr0_8 hr1_8 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1583 rfl (le_of_ble rfl) s_COVER_Q3_19_1635 rfl (le_of_ble rfl) s_COVER_Q3_19_1651 rfl (forall_mem_cons (f1Mem_of_cnf (v := 1) (c := false) hn rfl hr1_1 rfl (le_of_ble rfl) s_COVER_Q3_19_1572) (forall_mem_cons (f1Mem_of_cnf (v := 3) (c := false) hn rfl hr1_3 rfl (le_of_ble rfl) s_COVER_Q3_19_1577) (forall_mem_cons (f1Mem_of_cnf (v := 6) (c := true) hn rfl hr0_6 rfl (le_of_ble rfl) s_COVER_Q3_19_1630) (forall_mem_cons (f1Mem_of_cnf (v := 7) (c := true) hn rfl hr0_7 rfl (le_of_ble rfl) s_COVER_Q3_19_1634) (forall_mem_cons (f1Mem_of_cnf (v := 11) (c := true) hn rfl hr0_11 rfl (le_of_ble rfl) s_COVER_Q3_19_1583) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_776) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1635)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1635))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1637)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1637)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1640)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1640))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1637)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1637)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1640)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1640))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1642)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1642)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1645)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1645))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1653 : FcLB (evalCNF [[5, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1628 s_COVER_Q3_19_189

theorem s_COVER_Q3_19_1654 : FcLB (evalCNF [[1, 5], [5, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1653

theorem s_COVER_Q3_19_1655 : FcLB (evalCNF [[0], [1, 5], [5, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1654

theorem s_COVER_Q3_19_1656 : FcLB (evalCNF [[0, 3], [3, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1629

theorem s_COVER_Q3_19_1657 : FcLB (evalCNF [[1], [0, 3], [3, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1656

theorem s_COVER_Q3_19_1658 : FcLB (evalCNF [[0, 1], [1, 5], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1659 : FcLB (evalCNF [[0, 1], [0, 3], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1660 : FcLB (evalCNF [[0], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_189

theorem s_COVER_Q3_19_1661 : FcLB (evalCNF [[0, 1], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1660

theorem s_COVER_Q3_19_1662 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [8, 9], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1655 s_COVER_Q3_19_1657 s_COVER_Q3_19_1658 s_COVER_Q3_19_1659 s_COVER_Q3_19_1661

theorem s_COVER_Q3_19_1663 : FcLB (evalCNF [[0, 3], [3, 7], [8, 9], [8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1590

theorem s_COVER_Q3_19_1664 : FcLB (evalCNF [[0, 3], [8, 9], [8, 10], [3, 5, 7], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1663

theorem s_COVER_Q3_19_1665 : FcLB (evalCNF [[0, 1], [0, 3], [8, 9], [8, 10], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1664

theorem s_COVER_Q3_19_1666 : FcLB (evalCNF [[3, 5], [5, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_803

theorem s_COVER_Q3_19_1667 : FcLB (evalCNF [[0], [3, 5], [5, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1666

theorem s_COVER_Q3_19_1668 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1633

theorem s_COVER_Q3_19_1669 : FcLB (evalCNF [[3], [0, 1], [1, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1668

theorem s_COVER_Q3_19_1670 : FcLB (evalCNF [[0, 3], [3, 5], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1671 : FcLB (evalCNF [[0, 1], [0, 3], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1672 : FcLB (evalCNF [[0], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_802

theorem s_COVER_Q3_19_1673 : FcLB (evalCNF [[0, 3], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1672

theorem s_COVER_Q3_19_1674 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [8, 9], [8, 10], [10, 11], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1667 s_COVER_Q3_19_1669 s_COVER_Q3_19_1670 s_COVER_Q3_19_1671 s_COVER_Q3_19_1673

theorem s_COVER_Q3_19_1675 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [8, 10], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1594

theorem s_COVER_Q3_19_1676 : FcLB (evalCNF [[0, 1], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1675

theorem s_COVER_Q3_19_1677 : FcLB (evalCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1676

theorem s_COVER_Q3_19_1678 : FcLB (evalCNF [[6, 11], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1679 : FcLB (evalCNF [[3], [6, 11], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1678

theorem s_COVER_Q3_19_1680 : FcLB (evalCNF [[1], [3], [6, 11], [7, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1679

theorem s_COVER_Q3_19_1681 : FcLB (evalCNF [[0, 3], [3, 7], [6, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1682 : FcLB (evalCNF [[0, 1], [1, 6], [6, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1683 : FcLB (evalCNF [[0, 1], [0, 3], [3, 7], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1684 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1685 : FcLB (evalCNF [[6], [3, 7], [7, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_59

theorem s_COVER_Q3_19_1686 : FcLB (evalCNF [[0], [6], [3, 7], [7, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1685

theorem s_COVER_Q3_19_1687 : FcLB (evalCNF [[7], [1, 6], [6, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_147

theorem s_COVER_Q3_19_1688 : FcLB (evalCNF [[0], [7], [1, 6], [6, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1687

theorem s_COVER_Q3_19_1689 : FcLB (evalCNF [[11], [0, 3], [3, 7]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1040

theorem s_COVER_Q3_19_1690 : FcLB (evalCNF [[1], [11], [0, 3], [3, 7]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1689

theorem s_COVER_Q3_19_1691 : FcLB (evalCNF [[11], [0, 1], [1, 6]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1470

theorem s_COVER_Q3_19_1692 : FcLB (evalCNF [[3], [11], [0, 1], [1, 6]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1691

theorem s_COVER_Q3_19_1693 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 0 false = [[1], [3], [6, 11], [7, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [6, 11], [7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 0 true = [[1, 6], [3, 7], [6, 11], [7, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 1 false = [[0], [6], [3, 7], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [3, 7], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 1 true = [[0, 3], [3, 7], [6, 11], [7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 3 false = [[0], [7], [1, 6], [6, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [7], [1, 6], [6, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 3 true = [[0, 1], [1, 6], [6, 11], [7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 6], [6, 11], [7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 6 false = [[1], [11], [0, 3], [3, 7]] := rfl
  have hn0_6 : isNormCNF [[1], [11], [0, 3], [3, 7]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 6 true = [[0, 1], [0, 3], [3, 7], [7, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 3], [3, 7], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 7 false = [[3], [11], [0, 1], [1, 6]] := rfl
  have hn0_7 : isNormCNF [[3], [11], [0, 1], [1, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 7 true = [[0, 1], [0, 3], [1, 6], [6, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 3], [1, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 11 false = [[6], [7], [0, 1], [0, 3]] := rfl
  have hn0_11 : isNormCNF [[6], [7], [0, 1], [0, 3]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 11 true = [[0, 1], [0, 3], [1, 6], [3, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 7, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1680 rfl (le_of_ble rfl) s_COVER_Q3_19_273) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1681) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1680 rfl (le_of_ble rfl) s_COVER_Q3_19_273) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1682) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1680 rfl (le_of_ble rfl) s_COVER_Q3_19_273) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1683) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1680 rfl (le_of_ble rfl) s_COVER_Q3_19_273) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1684) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1680 rfl (le_of_ble rfl) s_COVER_Q3_19_273) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1617) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1686 rfl (le_of_ble rfl) s_COVER_Q3_19_1681) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1682) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1681) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1681)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1686 rfl (le_of_ble rfl) s_COVER_Q3_19_1681) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1683) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1681) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1681)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1686 rfl (le_of_ble rfl) s_COVER_Q3_19_1681) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1684) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1681) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1681)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1686 rfl (le_of_ble rfl) s_COVER_Q3_19_1681) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1617) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1681) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1681)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1688 rfl (le_of_ble rfl) s_COVER_Q3_19_1682) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1683) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1682) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1682)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1688 rfl (le_of_ble rfl) s_COVER_Q3_19_1682) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1684) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1682) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1682)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1688 rfl (le_of_ble rfl) s_COVER_Q3_19_1682) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1617) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1682) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1682)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1690 rfl (le_of_ble rfl) s_COVER_Q3_19_1683) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1684) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1683) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1683)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1690 rfl (le_of_ble rfl) s_COVER_Q3_19_1683) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1617) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1683) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1683)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1692 rfl (le_of_ble rfl) s_COVER_Q3_19_1684) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1617) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1684) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1684)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1694 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1693

theorem s_COVER_Q3_19_1695 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1694

theorem s_COVER_Q3_19_1696 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1695

theorem s_COVER_Q3_19_1697 : FcLB (evalCNF [[0, 1], [0, 3], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1694

theorem s_COVER_Q3_19_1698 : FcLB (evalCNF [[8], [0, 1], [0, 3], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1697

theorem s_COVER_Q3_19_1699 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1700 : FcLB (evalCNF [[7], [0, 1], [0, 3], [1, 5]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1699

theorem s_COVER_Q3_19_1701 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1702 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [7, 10], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1700 s_COVER_Q3_19_1701

theorem s_COVER_Q3_19_1703 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [7, 10], [8, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1702

theorem s_COVER_Q3_19_1704 : FcLB (evalCNF [[0, 1], [0, 3], [7, 10], [8, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1603

theorem s_COVER_Q3_19_1705 : FcLB (evalCNF [[0, 1], [0, 3], [7, 10], [8, 10], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1703 s_COVER_Q3_19_1704

theorem s_COVER_Q3_19_1706 : FcLB (evalCNF [[0, 1], [0, 3], [8, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1705

theorem s_COVER_Q3_19_1707 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [7, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1693

theorem s_COVER_Q3_19_1708 : FcLB (evalCNF [[0, 1], [0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1707

theorem s_COVER_Q3_19_1709 : FcLB (evalCNF [[8], [0, 1], [0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1708

theorem s_COVER_Q3_19_1710 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1711 : FcLB (evalCNF [[6], [0, 1], [0, 3], [3, 5]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1710

theorem s_COVER_Q3_19_1712 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1713 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [6, 9], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1711 s_COVER_Q3_19_1712

theorem s_COVER_Q3_19_1714 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [6, 9], [8, 9], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1713

theorem s_COVER_Q3_19_1715 : FcLB (evalCNF [[0, 1], [0, 3], [6, 9], [8, 9], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1607

theorem s_COVER_Q3_19_1716 : FcLB (evalCNF [[0, 1], [0, 3], [6, 9], [8, 9], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1714 s_COVER_Q3_19_1715

theorem s_COVER_Q3_19_1717 : FcLB (evalCNF [[0, 1], [0, 3], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1716

theorem s_COVER_Q3_19_1718 : FcLB (evalCNF [[0, 1], [0, 3], [6, 9], [7, 10], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1622

theorem s_COVER_Q3_19_1719 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5, 7]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1710

theorem s_COVER_Q3_19_1720 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5, 6], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1701 s_COVER_Q3_19_1719

theorem s_COVER_Q3_19_1721 : FcLB (evalCNF [[10], [0, 1], [0, 3], [1, 5, 6], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1720

theorem s_COVER_Q3_19_1722 : FcLB (evalCNF [[9], [10], [0, 1], [0, 3], [1, 5, 6], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1721

theorem s_COVER_Q3_19_1723 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [3, 5, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1724 : FcLB (evalCNF [[0], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1723

theorem s_COVER_Q3_19_1725 : FcLB (evalCNF [[6], [0, 3], [7, 10], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1133

theorem s_COVER_Q3_19_1726 : FcLB (evalCNF [[0, 3], [6, 9], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1725

theorem s_COVER_Q3_19_1727 : FcLB (evalCNF [[6, 9], [7, 10], [1, 5, 6], [3, 5, 7]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1728 : FcLB (evalCNF [[5, 7], [6, 9], [7, 10], [1, 5, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1729 : FcLB (evalCNF [[0], [5, 7], [6, 9], [7, 10], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1728

theorem s_COVER_Q3_19_1730 : FcLB (evalCNF [[0, 1], [6, 9], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1731 : FcLB (evalCNF [[7], [0, 1], [6, 9], [1, 5, 6]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1730

theorem s_COVER_Q3_19_1732 : FcLB (evalCNF [[0, 1], [6, 9], [7, 10], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1731

theorem s_COVER_Q3_19_1733 : FcLB (evalCNF [[3], [6, 9], [7, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_989

theorem s_COVER_Q3_19_1734 : FcLB (evalCNF [[1], [3], [6, 9], [7, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1733

theorem s_COVER_Q3_19_1735 : FcLB (evalCNF [[9], [0, 1], [0, 3], [1, 5], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1702

theorem s_COVER_Q3_19_1736 : FcLB (evalCNF [[10], [0, 1], [0, 3], [3, 5], [6, 9], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1713

theorem s_COVER_Q3_19_1737 : FcLB (evalCNF [[0, 1], [0, 3], [7, 10], [1, 5, 6], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1599

theorem s_COVER_Q3_19_1738 : FcLB (evalCNF [[0, 1], [1, 6], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1739 : FcLB (evalCNF [[3], [0, 1], [1, 6], [6, 9]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1738

theorem s_COVER_Q3_19_1740 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1741 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1739 s_COVER_Q3_19_1740

theorem s_COVER_Q3_19_1742 : FcLB (evalCNF [[0, 1], [0, 3], [6, 9], [1, 5, 6], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1741

theorem s_COVER_Q3_19_1743 : FcLB (evalCNF [[0, 1], [0, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1744 : FcLB (evalCNF [[0, 1], [0, 3], [7, 10], [3, 5, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1745 : FcLB (evalCNF [[6], [0, 1], [0, 3], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1744

theorem s_COVER_Q3_19_1746 : FcLB (evalCNF [[0, 1], [0, 3], [6, 9], [1, 5, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1747 : FcLB (evalCNF [[7], [0, 1], [0, 3], [6, 9], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1746

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1748 : FcLB (evalCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]]) 10 :=
  have hn : isNormCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 0 false = [[1], [3], [6, 9], [7, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [6, 9], [7, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 0 true = [[6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 1 false = [[0], [5, 6], [6, 9], [7, 10], [3, 5, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [5, 6], [6, 9], [7, 10], [3, 5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 1 true = [[0, 3], [6, 9], [7, 10], [3, 5, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [6, 9], [7, 10], [3, 5, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 3 false = [[0], [5, 7], [6, 9], [7, 10], [1, 5, 6]] := rfl
  have hn0_3 : isNormCNF [[0], [5, 7], [6, 9], [7, 10], [1, 5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 3 true = [[0, 1], [6, 9], [7, 10], [1, 5, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [6, 9], [7, 10], [1, 5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 5 false = [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 5 true = [[0, 1], [0, 3], [6, 9], [7, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 3], [6, 9], [7, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 6 false = [[9], [0, 1], [0, 3], [1, 5], [7, 10], [3, 5, 7]] := rfl
  have hn0_6 : isNormCNF [[9], [0, 1], [0, 3], [1, 5], [7, 10], [3, 5, 7]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 6 true = [[0, 1], [0, 3], [7, 10], [3, 5, 7]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 3], [7, 10], [3, 5, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 7 false = [[10], [0, 1], [0, 3], [3, 5], [6, 9], [1, 5, 6]] := rfl
  have hn0_7 : isNormCNF [[10], [0, 1], [0, 3], [3, 5], [6, 9], [1, 5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 7 true = [[0, 1], [0, 3], [6, 9], [1, 5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 3], [6, 9], [1, 5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 9 false = [[6], [0, 1], [0, 3], [7, 10], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[6], [0, 1], [0, 3], [7, 10], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 9 true = [[0, 1], [0, 3], [7, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 3], [7, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 10 false = [[7], [0, 1], [0, 3], [6, 9], [1, 5, 6]] := rfl
  have hn0_10 : isNormCNF [[7], [0, 1], [0, 3], [6, 9], [1, 5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 3], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] 10 true = [[0, 1], [0, 3], [6, 9], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 3], [6, 9], [1, 5, 6], [3, 5, 7]] = true := rfl
  cnf_first_gate_ext (vs := [0, 1, 3, 5, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726)) (fg_ext_base (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727)) (fg_ext_base (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_5 rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) (fg_km13 (U := [(5, true), (6, true), (7, true), (9, false), (10, false)]) (R := [(6, true), (7, true)]) hn hn1_5 hr0_0 hr1_0 hr1_5 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600 rfl (le_of_ble rfl) s_COVER_Q3_19_1727 rfl (le_of_ble rfl) s_COVER_Q3_19_1734 rfl (forall_mem_cons (f1Mem_of_cnf (v := 5) (c := true) hn rfl hr0_5 rfl (le_of_ble rfl) s_COVER_Q3_19_1600) (forall_mem_cons (f1Mem_of_cnf (v := 6) (c := true) hn rfl hr0_6 rfl (le_of_ble rfl) s_COVER_Q3_19_1735) (forall_mem_cons (f1Mem_of_cnf (v := 7) (c := true) hn rfl hr0_7 rfl (le_of_ble rfl) s_COVER_Q3_19_1736) (forall_mem_cons (f1Mem_of_cnf (v := 9) (c := false) hn rfl hr1_9 rfl (le_of_ble rfl) s_COVER_Q3_19_1737) (forall_mem_cons (f1Mem_of_cnf (v := 10) (c := false) hn rfl hr1_10 rfl (le_of_ble rfl) s_COVER_Q3_19_1742) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1743) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735)) (fg_ext_base (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1736)) (fg_ext_base (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1736)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1745)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1737)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1747)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1742)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1727))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1724)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1726))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1729)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1732))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735)) (fg_ext_base (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1736)) (fg_ext_base (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1745)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1737))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1600)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1747)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1742))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1736)) (fg_ext_base (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735)) (fg_ext_base (fg_km3 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735)) (fg_ext_base (fg_km2_d1 hn hr1_9 rfl (le_of_ble rfl) s_COVER_Q3_19_1737))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1735)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1747)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1742))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1736)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1736)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1745)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1737))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1736)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1736)) (fg_ext_base (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1736)) (fg_ext_base (fg_km2_d1 hn hr1_10 rfl (le_of_ble rfl) s_COVER_Q3_19_1742))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1745)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1745)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1737)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1737))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1749 : FcLB (evalCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 false = [[1], [3], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 true = [[8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 1 false = [[0], [5, 6], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [5, 6], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 1 true = [[0, 3], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 false = [[0], [5, 7], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [5, 7], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 true = [[0, 1], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 false = [[0, 1], [0, 3], [1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 1], [0, 3], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 3], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 false = [[0, 1], [0, 3], [1, 5], [8, 9], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [0, 3], [1, 5], [8, 9], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 1], [0, 3], [8, 9], [8, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 3], [8, 9], [8, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 false = [[0, 1], [0, 3], [3, 5], [8, 9], [8, 10], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [0, 3], [3, 5], [8, 9], [8, 10], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 8 false = [[9], [10], [0, 1], [0, 3], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[9], [10], [0, 1], [0, 3], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 1], [0, 3], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 3], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 false = [[8], [0, 1], [0, 3], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [0, 3], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 1], [0, 3], [8, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 3], [8, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 false = [[8], [0, 1], [0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[8], [0, 1], [0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 1], [0, 3], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 3], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 1], [0, 3], [6, 9], [7, 10], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[0, 1], [0, 3], [6, 9], [7, 10], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  cnf_first_gate_ext (vs := [0, 1, 3, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574)) (fg_ext_base (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575)) (fg_ext_base (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_5 rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_km11 hn hn1_5 hn1_0 hr0_0 hr1_0 hr1_5 hr0_5 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623 rfl (le_of_ble rfl) s_COVER_Q3_19_1575 rfl (le_of_ble rfl) s_COVER_Q3_19_1624 rfl (le_of_ble rfl) s_COVER_Q3_19_1652) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km6 hn hn0_0 hr0_0 hr1_6 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1665 rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km6 hn hn0_0 hr0_0 hr1_7 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1677 rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575))) (forall_mem_cons (forall_bool2 (fg_km10_s0 hn hn0_0 hn0_8 hn1_0 hr0_0 hr1_0 hr0_8 hr1_8 rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575 rfl (le_of_ble rfl) s_COVER_Q3_19_1696 rfl (le_of_ble rfl) s_COVER_Q3_19_596 rfl (le_of_ble rfl) s_COVER_Q3_19_1624) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1696)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1698)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1706)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1717)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718)) (fg_ext_base (fg_km4 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1575))) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1574))) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1444)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1579))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km3 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1696))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1698)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1706))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1717))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718)) (fg_ext_base (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km5 hn hn1_7 hr1_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1665 rfl (le_of_ble rfl) s_COVER_Q3_19_1662))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km5 hn hn0_8 hr1_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1665 rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1696))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1698)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1706))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1717))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718)) (fg_ext_base (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km5 hn hn0_8 hr1_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1677 rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1696))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1698)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1706))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1717))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718)) (fg_ext_base (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1698)) (fg_ext_base (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1706)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1696)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1696))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709)) (fg_ext_base (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1717)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1696)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1696))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_COVER_Q3_19_1718)) (fg_km11 hn hn1_11 hn1_8 hr0_8 hr1_8 hr1_11 hr0_11 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718 rfl (le_of_ble rfl) s_COVER_Q3_19_1696 rfl (le_of_ble rfl) s_COVER_Q3_19_1722 rfl (le_of_ble rfl) s_COVER_Q3_19_1748) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1696)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1696))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1698)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1698)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1706)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1706))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1698)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1698)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1706)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1706))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1717)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1717))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end FcKernel.Certs
