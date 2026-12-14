import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c5

namespace FcKernel.Certs

theorem s_K5_p_1500 : FcLB (evalCNF [[0, 8], [9, 13], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1501 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_K5_p_1502 : FcLB (evalCNF [[3, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1501

theorem s_K5_p_1503 : FcLB (evalCNF [[9], [3, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1502

theorem s_K5_p_1504 : FcLB (evalCNF [[3, 14], [9, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1503

theorem s_K5_p_1505 : FcLB (evalCNF [[8], [3, 14], [9, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1504

theorem s_K5_p_1506 : FcLB (evalCNF [[0], [9, 13]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7

theorem s_K5_p_1507 : FcLB (evalCNF [[0, 8], [9, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1506

theorem s_K5_p_1508 : FcLB (evalCNF [[14], [0, 8], [9, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1507

theorem s_K5_p_1509 : FcLB (evalCNF [[8], [14], [9, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_359

theorem s_K5_p_1510 : FcLB (evalCNF [[0, 8], [3, 14], [9, 13], [8, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1499 s_K5_p_1500 s_K5_p_1505 s_K5_p_1508 s_K5_p_1509

theorem s_K5_p_1511 : FcLB (evalCNF [[0, 8], [1, 9], [3, 14], [9, 13], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1510

theorem s_K5_p_1512 : FcLB (evalCNF [[3, 12], [8, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1513 : FcLB (evalCNF [[1, 9], [8, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1514 : FcLB (evalCNF [[3], [8, 13]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_54

theorem s_K5_p_1515 : FcLB (evalCNF [[3, 12], [8, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1514

theorem s_K5_p_1516 : FcLB (evalCNF [[9], [3, 12], [8, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1515

theorem s_K5_p_1517 : FcLB (evalCNF [[1], [8, 13]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_54

theorem s_K5_p_1518 : FcLB (evalCNF [[1, 9], [8, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1517

theorem s_K5_p_1519 : FcLB (evalCNF [[12], [1, 9], [8, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1518

theorem s_K5_p_1520 : FcLB (evalCNF [[9], [12], [8, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_492

theorem s_K5_p_1521 : FcLB (evalCNF [[1, 9], [3, 12], [8, 13], [9, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1512 s_K5_p_1513 s_K5_p_1516 s_K5_p_1519 s_K5_p_1520

theorem s_K5_p_1522 : FcLB (evalCNF [[0, 8], [1, 9], [3, 12], [8, 13], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1521

theorem s_K5_p_1523 : FcLB (evalCNF [[1, 9], [9, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1524 : FcLB (evalCNF [[8], [1, 9], [9, 12], [12, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1523

theorem s_K5_p_1525 : FcLB (evalCNF [[1, 9], [8, 14], [9, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1526 : FcLB (evalCNF [[0, 8], [1, 9], [8, 14], [9, 12], [12, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1524 s_K5_p_1525

theorem s_K5_p_1527 : FcLB (evalCNF [[0, 8], [1, 9], [8, 14], [9, 12], [3, 12, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1526

theorem s_K5_p_1528 : FcLB (evalCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]]) 10 :=
  have hn : isNormCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 0 false = [[8], [1, 9], [3, 12, 14], [9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [3, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 0 true = [[1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 1 false = [[9], [0, 8], [3, 12, 14], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9], [0, 8], [3, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 1 true = [[0, 8], [3, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 3 false = [[0, 8], [1, 9], [12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 8], [1, 9], [12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 3 true = [[0, 8], [1, 9], [8, 13, 14], [9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 9], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 8 false = [[0], [1, 9], [13, 14], [3, 12, 14], [9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 9], [13, 14], [3, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 8 true = [[1, 9], [3, 12, 14], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [3, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 9 false = [[1], [0, 8], [12, 13], [3, 12, 14], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1], [0, 8], [12, 13], [3, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 9 true = [[0, 8], [3, 12, 14], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 12, 14], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 12 false = [[0, 8], [1, 9], [3, 14], [9, 13], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 8], [1, 9], [3, 14], [9, 13], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 12 true = [[0, 8], [1, 9], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [1, 9], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 13 false = [[0, 8], [1, 9], [8, 14], [9, 12], [3, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [1, 9], [8, 14], [9, 12], [3, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 13 true = [[0, 8], [1, 9], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [1, 9], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 14 false = [[0, 8], [1, 9], [3, 12], [8, 13], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 8], [1, 9], [3, 12], [8, 13], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 14 true = [[0, 8], [1, 9], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [1, 9], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 8, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1485) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1485) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1488) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1485) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1485) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1485) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1485) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1484) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1485) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1485)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1492) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1492) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1495) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1492) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_1492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1492) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1492) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1491) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1492) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1492)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1497) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1497) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1498) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1497) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1497) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1498) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1497) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1497) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1498) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1497) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1497) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1498) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1497) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1497) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1498) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1522)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1488) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1488) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1495) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1488)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1488) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1488) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1488)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1488) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1488) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1527) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1488)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1488) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1488) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1522) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1488)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1495) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1495) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1495) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1495) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1527) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1495) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1495) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1522) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1495)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1527) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1522) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1511)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1527) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1527) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1522) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1527)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1529 : FcLB (evalCNF [[3, 14], [9, 11], [9, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_31

theorem s_K5_p_1530 : FcLB (evalCNF [[0, 8], [9, 11], [9, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_31

theorem s_K5_p_1531 : FcLB (evalCNF [[3, 14], [9, 11], [9, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9

theorem s_K5_p_1532 : FcLB (evalCNF [[0], [3, 14], [9, 11], [9, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1531

theorem s_K5_p_1533 : FcLB (evalCNF [[0, 8], [3, 14], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1534 : FcLB (evalCNF [[0, 8], [3, 14], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1533

theorem s_K5_p_1535 : FcLB (evalCNF [[9], [0, 8], [3, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1489

theorem s_K5_p_1536 : FcLB (evalCNF [[9], [0, 8], [3, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1533

theorem s_K5_p_1537 : FcLB (evalCNF [[0, 8], [9, 11], [9, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_30

theorem s_K5_p_1538 : FcLB (evalCNF [[3], [0, 8], [9, 11], [9, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1537

theorem s_K5_p_1539 : FcLB (evalCNF [[0], [3, 14]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1502

theorem s_K5_p_1540 : FcLB (evalCNF [[0, 8], [3, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1539

theorem s_K5_p_1541 : FcLB (evalCNF [[13], [0, 8], [3, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1540

theorem s_K5_p_1542 : FcLB (evalCNF [[11], [13], [0, 8], [3, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1541

theorem s_K5_p_1543 : FcLB (evalCNF [[0], [3, 14], [9, 13]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1504

theorem s_K5_p_1544 : FcLB (evalCNF [[0, 8], [3, 14], [9, 13]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1543

theorem s_K5_p_1545 : FcLB (evalCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 0 false = [[8], [3, 14], [9, 11], [9, 13]] := rfl
  have hn0_0 : isNormCNF [[8], [3, 14], [9, 11], [9, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 0 true = [[3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] := rfl
  have hr0_3 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 3 false = [[14], [0, 8], [9, 11], [9, 13]] := rfl
  have hn0_3 : isNormCNF [[14], [0, 8], [9, 11], [9, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 3 true = [[0, 8], [9, 11], [9, 13], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [9, 11], [9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 8 false = [[0], [3, 14], [9, 11], [9, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [3, 14], [9, 11], [9, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 8 true = [[3, 14], [9, 11], [9, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 14], [9, 11], [9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 9 false = [[11], [13], [0, 8], [3, 14]] := rfl
  have hn0_9 : isNormCNF [[11], [13], [0, 8], [3, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 9 true = [[0, 8], [3, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 11 false = [[9], [0, 8], [3, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[9], [0, 8], [3, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 11 true = [[0, 8], [3, 14], [9, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [3, 14], [9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 13 false = [[9], [0, 8], [3, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[9], [0, 8], [3, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 13 true = [[0, 8], [3, 14], [9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [3, 14], [9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 14 false = [[3], [0, 8], [9, 11], [9, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [0, 8], [9, 11], [9, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [3, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 14 true = [[0, 8], [9, 11], [9, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [9, 11], [9, 13]] = true := rfl
  cnf_first_gate (vs := [0, 3, 8, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1530) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1529)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1529)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1534) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1529)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1535) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1529)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1536) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1529)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1538) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1529) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1529)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km3 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1530) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1530) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1530)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1530) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1534) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1530) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1530)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1535) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1530) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1530) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1530)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1536) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1530) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1530) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1530)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1538) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1538) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1530) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_1530)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1534)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1535) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1532)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1536) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1532)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1532) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1538) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1532)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1535) (fg_km5 hn hn1_11 hr0_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1542 rfl (le_of_ble rfl) s_K5_p_1534) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1534) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1534)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1536) (fg_km5 hn hn1_13 hr0_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1542 rfl (le_of_ble rfl) s_K5_p_1534) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1534) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1534)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1538) (fg_km4 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1538) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1534) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1534)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1535) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1535) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1536) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1544 rfl (le_of_ble rfl) s_K5_p_1535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1535) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1535) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1538) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1538)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1536) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1536) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1538) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1538)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1546 : FcLB (evalCNF [[0, 8], [3, 14], [9, 13], [1, 9, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1545

theorem s_K5_p_1547 : FcLB (evalCNF [[9, 11], [9, 12], [12, 14], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1548 : FcLB (evalCNF [[9, 11], [9, 12], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_250

theorem s_K5_p_1549 : FcLB (evalCNF [[9, 11], [9, 12], [3, 12, 14], [8, 11, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1547 s_K5_p_1548

theorem s_K5_p_1550 : FcLB (evalCNF [[9, 12], [1, 9, 11], [3, 12, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1549

theorem s_K5_p_1551 : FcLB (evalCNF [[0, 8], [9, 12], [1, 9, 11], [3, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1550

theorem s_K5_p_1552 : FcLB (evalCNF [[3, 12], [1, 9, 11], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1482

theorem s_K5_p_1553 : FcLB (evalCNF [[8], [3, 12], [1, 9, 11], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1552

theorem s_K5_p_1554 : FcLB (evalCNF [[3, 12], [9, 11], [8, 11, 13], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_241

theorem s_K5_p_1555 : FcLB (evalCNF [[3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1554

theorem s_K5_p_1556 : FcLB (evalCNF [[3, 12], [9, 11], [11, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_240

theorem s_K5_p_1557 : FcLB (evalCNF [[3, 12], [11, 13], [1, 9, 11], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1556

theorem s_K5_p_1558 : FcLB (evalCNF [[0], [3, 12], [11, 13], [1, 9, 11], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1557

theorem s_K5_p_1559 : FcLB (evalCNF [[0, 8], [3, 12], [9, 11], [8, 11, 13], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1554

theorem s_K5_p_1560 : FcLB (evalCNF [[0, 8], [3, 12], [8, 11, 13], [9, 12, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1561 : FcLB (evalCNF [[1, 11], [12, 13], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1562 : FcLB (evalCNF [[0, 8], [12, 13], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1563 : FcLB (evalCNF [[1], [12, 13]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_336

theorem s_K5_p_1564 : FcLB (evalCNF [[1, 11], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1563

theorem s_K5_p_1565 : FcLB (evalCNF [[8], [1, 11], [12, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1564

theorem s_K5_p_1566 : FcLB (evalCNF [[0], [12, 13]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_336

theorem s_K5_p_1567 : FcLB (evalCNF [[0, 8], [12, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1566

theorem s_K5_p_1568 : FcLB (evalCNF [[11], [0, 8], [12, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1567

theorem s_K5_p_1569 : FcLB (evalCNF [[8], [11], [12, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_337

theorem s_K5_p_1570 : FcLB (evalCNF [[0, 8], [1, 11], [12, 13], [8, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1561 s_K5_p_1562 s_K5_p_1565 s_K5_p_1568 s_K5_p_1569

theorem s_K5_p_1571 : FcLB (evalCNF [[0, 8], [1, 11], [3, 12], [12, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1570

theorem s_K5_p_1572 : FcLB (evalCNF [[0, 8], [1, 9, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1349

theorem s_K5_p_1573 : FcLB (evalCNF [[12], [0, 8], [1, 9, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1572

theorem s_K5_p_1574 : FcLB (evalCNF [[0, 8], [1, 9, 11], [8, 11, 13], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1476

theorem s_K5_p_1575 : FcLB (evalCNF [[9, 13], [1, 9, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_30

theorem s_K5_p_1576 : FcLB (evalCNF [[0, 8], [9, 13], [1, 9, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1575

theorem s_K5_p_1577 : FcLB (evalCNF [[3], [0, 8], [9, 13], [1, 9, 11], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1576

theorem s_K5_p_1578 : FcLB (evalCNF [[3, 12], [9, 11], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1579 : FcLB (evalCNF [[8], [3, 12], [9, 11], [9, 12]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1578

theorem s_K5_p_1580 : FcLB (evalCNF [[3, 12], [8, 11], [9, 11], [9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1581 : FcLB (evalCNF [[0, 8], [3, 12], [8, 11], [9, 11], [9, 12]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1579 s_K5_p_1580

theorem s_K5_p_1582 : FcLB (evalCNF [[0, 8], [3, 12], [8, 11], [9, 12], [1, 9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1581

theorem s_K5_p_1583 : FcLB (evalCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]]) 10 :=
  have hn : isNormCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 0 false = [[8], [3, 12], [1, 9, 11], [9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[8], [3, 12], [1, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 0 true = [[3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 1 false = [[0, 8], [3, 12], [9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [3, 12], [9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 1 true = [[0, 8], [3, 12], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 12], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 3 false = [[12], [0, 8], [1, 9, 11], [8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[12], [0, 8], [1, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 3 true = [[0, 8], [1, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 8 false = [[0], [3, 12], [11, 13], [1, 9, 11], [9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0], [3, 12], [11, 13], [1, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 8 true = [[3, 12], [1, 9, 11], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 12], [1, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 9 false = [[0, 8], [1, 11], [3, 12], [12, 13], [8, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [1, 11], [3, 12], [12, 13], [8, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 9 true = [[0, 8], [3, 12], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 12], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 11 false = [[0, 8], [1, 9], [3, 12], [8, 13], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [1, 9], [3, 12], [8, 13], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 11 true = [[0, 8], [3, 12], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [3, 12], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 12 false = [[3], [0, 8], [9, 13], [1, 9, 11], [8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [0, 8], [9, 13], [1, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 12 true = [[0, 8], [1, 9, 11], [8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [1, 9, 11], [8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 13 false = [[0, 8], [3, 12], [8, 11], [9, 12], [1, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [3, 12], [8, 11], [9, 12], [1, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] 13 true = [[0, 8], [3, 12], [1, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [3, 12], [1, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1555) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1555) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1558) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1555) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1555) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1555) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1555) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1553) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1555) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1555)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1560) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1560) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1560) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1560) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1560) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1559) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1560) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1560)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1573) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1573) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1574) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1573) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1573) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1574) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1573) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1573) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1574) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1573) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1577) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1574) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_1574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1573) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1573) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1574) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1574)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1558) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1558) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1558) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1558) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1522) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1558) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1558) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1577) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1558) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1558) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1582) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1558)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1522) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1577) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1582) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1571)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1522) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1522) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1577) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1522) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1522) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1582) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1522)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1577) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1577) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1582) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1577)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_1584 : FcLB (evalCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 0 false = [[8], [1, 9, 11], [3, 12, 14], [9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9, 11], [3, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 0 true = [[1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 1 false = [[0, 8], [9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 1 true = [[0, 8], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 3 false = [[0, 8], [12, 14], [1, 9, 11], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 8], [12, 14], [1, 9, 11], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 3 true = [[0, 8], [1, 9, 11], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 9, 11], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 8 false = [[0], [1, 9, 11], [3, 12, 14], [9, 12, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 9, 11], [3, 12, 14], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 8 true = [[1, 9, 11], [3, 12, 14], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 11], [3, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 9 false = [[0, 8], [1, 11], [12, 13], [3, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [1, 11], [12, 13], [3, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 9 true = [[0, 8], [3, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 11 false = [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 11 true = [[0, 8], [3, 12, 14], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [3, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 12 false = [[0, 8], [3, 14], [9, 13], [1, 9, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 8], [3, 14], [9, 13], [1, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 12 true = [[0, 8], [1, 9, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [1, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 13 false = [[0, 8], [9, 12], [1, 9, 11], [3, 12, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [9, 12], [1, 9, 11], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 13 true = [[0, 8], [1, 9, 11], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [1, 9, 11], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 14 false = [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 14 true = [[0, 8], [1, 9, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [1, 9, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 8, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1471) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1478) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1551) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1472) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1472)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1471) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1471) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1471) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1471) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1471) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1471) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1468) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1471) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1471)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1478) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1478) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1478) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1478) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1478) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1475) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1478) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1583)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1551) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1480)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1551) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1481)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1551) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1528)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1551) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1546)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1551) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1551) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1583)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1585 : FcLB (evalCNF [[0, 8], [1, 9, 11], [3, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1584

theorem s_K5_p_1586 : FcLB (evalCNF [[9, 10], [9, 12], [3, 10, 12]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_732

theorem s_K5_p_1587 : FcLB (evalCNF [[9, 10], [2, 9, 12], [3, 10, 12]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1586

theorem s_K5_p_1588 : FcLB (evalCNF [[1, 9, 10], [2, 9, 12], [3, 10, 12]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1587

theorem s_K5_p_1589 : FcLB (evalCNF [[1, 9, 10], [2, 9, 12], [3, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1588

theorem s_K5_p_1590 : FcLB (evalCNF [[1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1589

theorem s_K5_p_1591 : FcLB (evalCNF [[8], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1590

theorem s_K5_p_1592 : FcLB (evalCNF [[9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1291

theorem s_K5_p_1593 : FcLB (evalCNF [[1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1592

theorem s_K5_p_1594 : FcLB (evalCNF [[13, 14], [1, 9, 10], [9, 12, 13], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1045 s_K5_p_757

theorem s_K5_p_1595 : FcLB (evalCNF [[13, 14], [1, 9, 10], [9, 12, 13], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1594

theorem s_K5_p_1596 : FcLB (evalCNF [[13, 14], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1595

theorem s_K5_p_1597 : FcLB (evalCNF [[0], [13, 14], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1596

theorem s_K5_p_1598 : FcLB (evalCNF [[0, 8], [9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1592

theorem s_K5_p_1599 : FcLB (evalCNF [[2, 12, 13], [3, 12, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1493

theorem s_K5_p_1600 : FcLB (evalCNF [[0, 8], [2, 12, 13], [3, 12, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1599

theorem s_K5_p_1601 : FcLB (evalCNF [[0, 8], [2, 12, 13], [8, 13, 14], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1600

theorem s_K5_p_1602 : FcLB (evalCNF [[0, 8], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1601

theorem s_K5_p_1603 : FcLB (evalCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1410

theorem s_K5_p_1604 : FcLB (evalCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1528

theorem s_K5_p_1605 : FcLB (evalCNF [[1, 9, 10], [8, 13, 14], [9, 12, 13], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1291

theorem s_K5_p_1606 : FcLB (evalCNF [[0, 8], [1, 9, 10], [8, 13, 14], [9, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1605

theorem s_K5_p_1607 : FcLB (evalCNF [[1, 9, 10], [8, 13, 14], [10, 12, 14], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1308

theorem s_K5_p_1608 : FcLB (evalCNF [[0, 8], [1, 9, 10], [8, 13, 14], [10, 12, 14], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1607

theorem s_K5_p_1609 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1610 : FcLB (evalCNF [[0, 8], [9, 10], [9, 13], [10, 14], [8, 13, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_762 s_K5_p_1609

theorem s_K5_p_1611 : FcLB (evalCNF [[8], [9, 13], [10, 14]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1050

theorem s_K5_p_1612 : FcLB (evalCNF [[0, 8], [9, 13], [10, 14], [8, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_763 s_K5_p_1384 s_K5_p_1611 s_K5_p_1390 s_K5_p_1391

theorem s_K5_p_1613 : FcLB (evalCNF [[0, 8], [9, 13], [10, 14], [1, 9, 10], [8, 13, 14]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1610 s_K5_p_1612

theorem s_K5_p_1614 : FcLB (evalCNF [[0, 8], [9, 13], [1, 9, 10], [3, 10, 14], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1613

theorem s_K5_p_1615 : FcLB (evalCNF [[0, 8], [1, 9, 10], [2, 9, 13], [3, 10, 14], [8, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1614

theorem s_K5_p_1616 : FcLB (evalCNF [[8, 14], [9, 10], [9, 12], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_733

theorem s_K5_p_1617 : FcLB (evalCNF [[0, 8], [8, 14], [9, 10], [9, 12], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_742 s_K5_p_1616

theorem s_K5_p_1618 : FcLB (evalCNF [[0, 8], [8, 14], [9, 10], [9, 12], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1617

theorem s_K5_p_1619 : FcLB (evalCNF [[0, 8], [8, 14], [9, 10], [2, 9, 12], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1618

theorem s_K5_p_1620 : FcLB (evalCNF [[0, 8], [8, 14], [1, 9, 10], [2, 9, 12], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1619

theorem s_K5_p_1621 : FcLB (evalCNF [[8, 13], [9, 10], [10, 12], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_738

theorem s_K5_p_1622 : FcLB (evalCNF [[0, 8], [8, 13], [9, 10], [10, 12], [9, 12, 13]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_931 s_K5_p_1621

theorem s_K5_p_1623 : FcLB (evalCNF [[0, 8], [8, 13], [9, 10], [3, 10, 12], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1622

theorem s_K5_p_1624 : FcLB (evalCNF [[0, 8], [8, 13], [9, 10], [3, 10, 12], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1623

theorem s_K5_p_1625 : FcLB (evalCNF [[0, 8], [8, 13], [1, 9, 10], [3, 10, 12], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1624

set_option maxHeartbeats 4000000 in
theorem s_K5_p_1626 : FcLB (evalCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 13 :=
  have hn : isNormCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 0 false = [[8], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 0 true = [[1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 1 false = [[0, 8], [9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 1 true = [[0, 8], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 2 false = [[0, 8], [1, 9, 10], [8, 13, 14], [9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [1, 9, 10], [8, 13, 14], [9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 2 true = [[0, 8], [1, 9, 10], [8, 13, 14], [3, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [1, 9, 10], [8, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 3 false = [[0, 8], [1, 9, 10], [8, 13, 14], [10, 12, 14], [2, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 8], [1, 9, 10], [8, 13, 14], [10, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 3 true = [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 8 false = [[0], [13, 14], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [13, 14], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 8 true = [[1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 9 false = [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 9 true = [[0, 8], [8, 13, 14], [3, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [8, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 10 false = [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 10 true = [[0, 8], [8, 13, 14], [2, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [8, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 12 false = [[0, 8], [1, 9, 10], [2, 9, 13], [3, 10, 14], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 8], [1, 9, 10], [2, 9, 13], [3, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 12 true = [[0, 8], [1, 9, 10], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [1, 9, 10], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 13 false = [[0, 8], [8, 14], [1, 9, 10], [2, 9, 12], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [8, 14], [1, 9, 10], [2, 9, 12], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 13 true = [[0, 8], [1, 9, 10], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [1, 9, 10], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 14 false = [[0, 8], [8, 13], [1, 9, 10], [3, 10, 12], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 8], [8, 13], [1, 9, 10], [3, 10, 12], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 14 true = [[0, 8], [1, 9, 10], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [1, 9, 10], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1593) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1593) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1593) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1593) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1593) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1593) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1593) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1593) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1591) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1593) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1593)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1602) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1602) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1602) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1602) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1602) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1602) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1602) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1598) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1602) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1602)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1608) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1604) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1615) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1615)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1606)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1608) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1608) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1608) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1608) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1608) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1608) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1604) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1608) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1608) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1615) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1615)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1608) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1608) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1608) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1608) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1625)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1604) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1615) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1597) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1597)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1604) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1615) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1603) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1603)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1604) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1604) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1615) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1604) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1604) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1604) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1604) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1604)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1615) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1615) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1615)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1615) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1615) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1615)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1620)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1627 : FcLB (evalCNF [[0, 8], [9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1289

theorem s_K5_p_1628 : FcLB (evalCNF [[3, 10, 14], [8, 11, 14], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_79

theorem s_K5_p_1629 : FcLB (evalCNF [[3, 10, 14], [9, 10, 11], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1628

theorem s_K5_p_1630 : FcLB (evalCNF [[0, 8], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1629

theorem s_K5_p_1631 : FcLB (evalCNF [[2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1289

theorem s_K5_p_1632 : FcLB (evalCNF [[0, 8], [10, 14], [2, 9, 13], [9, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1303

theorem s_K5_p_1633 : FcLB (evalCNF [[2, 9, 13], [8, 11, 13], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_15

theorem s_K5_p_1634 : FcLB (evalCNF [[2, 9, 13], [9, 10, 11], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1633

theorem s_K5_p_1635 : FcLB (evalCNF [[0, 8], [2, 9, 13], [9, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1634

theorem s_K5_p_1636 : FcLB (evalCNF [[0], [2, 9, 13], [3, 10, 14], [9, 10, 11], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1317

theorem s_K5_p_1637 : FcLB (evalCNF [[0, 8], [2, 13], [10, 11], [3, 10, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1429

theorem s_K5_p_1638 : FcLB (evalCNF [[0, 8], [3, 14], [9, 11], [2, 9, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1545

theorem s_K5_p_1639 : FcLB (evalCNF [[9, 10], [9, 13], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_40

theorem s_K5_p_1640 : FcLB (evalCNF [[9, 10], [9, 13], [3, 10, 14], [8, 13, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1609 s_K5_p_1639

theorem s_K5_p_1641 : FcLB (evalCNF [[9, 10], [2, 9, 13], [3, 10, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1640

theorem s_K5_p_1642 : FcLB (evalCNF [[0, 8], [9, 10], [2, 9, 13], [3, 10, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1641

theorem s_K5_p_1643 : FcLB (evalCNF [[2, 9], [3, 10], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1644 : FcLB (evalCNF [[2, 9], [3, 10, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1643

theorem s_K5_p_1645 : FcLB (evalCNF [[8], [2, 9], [3, 10, 14], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1644

theorem s_K5_p_1646 : FcLB (evalCNF [[2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1628

theorem s_K5_p_1647 : FcLB (evalCNF [[11, 14], [3, 10, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_78

theorem s_K5_p_1648 : FcLB (evalCNF [[2, 9], [11, 14], [3, 10, 14], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1647

theorem s_K5_p_1649 : FcLB (evalCNF [[0], [2, 9], [11, 14], [3, 10, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1648

theorem s_K5_p_1650 : FcLB (evalCNF [[0, 8], [3, 10, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1533

theorem s_K5_p_1651 : FcLB (evalCNF [[9], [0, 8], [3, 10, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1650

theorem s_K5_p_1652 : FcLB (evalCNF [[0, 8], [3, 10, 14], [8, 11, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1628

theorem s_K5_p_1653 : FcLB (evalCNF [[10, 11], [3, 10, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_82

theorem s_K5_p_1654 : FcLB (evalCNF [[0, 8], [10, 11], [3, 10, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1653

theorem s_K5_p_1655 : FcLB (evalCNF [[2], [0, 8], [10, 11], [3, 10, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1654

theorem s_K5_p_1656 : FcLB (evalCNF [[2, 9], [10, 14], [8, 11, 14], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_79

theorem s_K5_p_1657 : FcLB (evalCNF [[0, 8], [2, 9], [10, 14], [8, 11, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1656

theorem s_K5_p_1658 : FcLB (evalCNF [[0, 8], [2, 9], [8, 11, 14], [9, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1659 : FcLB (evalCNF [[3, 14], [9, 11], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1660 : FcLB (evalCNF [[0, 8], [9, 11], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1661 : FcLB (evalCNF [[3, 14], [9, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1503

theorem s_K5_p_1662 : FcLB (evalCNF [[8], [3, 14], [9, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1661

theorem s_K5_p_1663 : FcLB (evalCNF [[0], [9, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_153

theorem s_K5_p_1664 : FcLB (evalCNF [[0, 8], [9, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1663

theorem s_K5_p_1665 : FcLB (evalCNF [[14], [0, 8], [9, 11]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1664

theorem s_K5_p_1666 : FcLB (evalCNF [[8], [14], [9, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_154

theorem s_K5_p_1667 : FcLB (evalCNF [[0, 8], [3, 14], [9, 11], [8, 11, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1659 s_K5_p_1660 s_K5_p_1662 s_K5_p_1665 s_K5_p_1666

theorem s_K5_p_1668 : FcLB (evalCNF [[0, 8], [2, 9], [3, 14], [9, 11], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1667

theorem s_K5_p_1669 : FcLB (evalCNF [[3, 10], [8, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1670 : FcLB (evalCNF [[2, 9], [8, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1671 : FcLB (evalCNF [[3], [8, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_295

theorem s_K5_p_1672 : FcLB (evalCNF [[3, 10], [8, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1671

theorem s_K5_p_1673 : FcLB (evalCNF [[9], [3, 10], [8, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1672

theorem s_K5_p_1674 : FcLB (evalCNF [[2], [8, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_295

theorem s_K5_p_1675 : FcLB (evalCNF [[2, 9], [8, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1674

theorem s_K5_p_1676 : FcLB (evalCNF [[10], [2, 9], [8, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1675

theorem s_K5_p_1677 : FcLB (evalCNF [[10], [8, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_295

theorem s_K5_p_1678 : FcLB (evalCNF [[9], [10], [8, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1677

theorem s_K5_p_1679 : FcLB (evalCNF [[2, 9], [3, 10], [8, 11], [9, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1669 s_K5_p_1670 s_K5_p_1673 s_K5_p_1676 s_K5_p_1678

theorem s_K5_p_1680 : FcLB (evalCNF [[0, 8], [2, 9], [3, 10], [8, 11], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1679

theorem s_K5_p_1681 : FcLB (evalCNF [[2, 9], [9, 10], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1682 : FcLB (evalCNF [[8], [2, 9], [9, 10], [10, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1681

theorem s_K5_p_1683 : FcLB (evalCNF [[2, 9], [8, 14], [9, 10], [10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1684 : FcLB (evalCNF [[0, 8], [2, 9], [8, 14], [9, 10], [10, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1682 s_K5_p_1683

theorem s_K5_p_1685 : FcLB (evalCNF [[0, 8], [2, 9], [8, 14], [9, 10], [3, 10, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1684

theorem s_K5_p_1686 : FcLB (evalCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]]) 10 :=
  have hn : isNormCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 0 false = [[8], [2, 9], [3, 10, 14], [9, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[8], [2, 9], [3, 10, 14], [9, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 0 true = [[2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 2 false = [[9], [0, 8], [3, 10, 14], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[9], [0, 8], [3, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 2 true = [[0, 8], [3, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [3, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 3 false = [[0, 8], [2, 9], [10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 8], [2, 9], [10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 3 true = [[0, 8], [2, 9], [8, 11, 14], [9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [2, 9], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 8 false = [[0], [2, 9], [11, 14], [3, 10, 14], [9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [2, 9], [11, 14], [3, 10, 14], [9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 8 true = [[2, 9], [3, 10, 14], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 9], [3, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 9 false = [[2], [0, 8], [10, 11], [3, 10, 14], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[2], [0, 8], [10, 11], [3, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 9 true = [[0, 8], [3, 10, 14], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 10, 14], [8, 11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 10 false = [[0, 8], [2, 9], [3, 14], [9, 11], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [2, 9], [3, 14], [9, 11], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 10 true = [[0, 8], [2, 9], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [2, 9], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 11 false = [[0, 8], [2, 9], [8, 14], [9, 10], [3, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [2, 9], [8, 14], [9, 10], [3, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 11 true = [[0, 8], [2, 9], [3, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [2, 9], [3, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 14 false = [[0, 8], [2, 9], [3, 10], [8, 11], [9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 8], [2, 9], [3, 10], [8, 11], [9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 14 true = [[0, 8], [2, 9], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [2, 9], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 8, 9, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1646) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1646) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1649) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1646) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1646) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1646) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1646) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1645) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1646) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1646)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1652) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1652)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1652) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1652)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1655) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1652) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_1652)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1652) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1652)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1652) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1652)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1651) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1652) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1652)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1657) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1657) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1658) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1657) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1657) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1658) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1657) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1657) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1658) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1657) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1657) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1658) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1657) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1657) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1658) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1680)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1649) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1655) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1649) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1649) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1685) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1649) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1680) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1649)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1655) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1655) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1655) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1655) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1685) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1655) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1655) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1680) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1655)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1685) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1680) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1668)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1685) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1685) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1680) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1685)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1687 : FcLB (evalCNF [[3, 10], [2, 9, 13], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1643

theorem s_K5_p_1688 : FcLB (evalCNF [[8], [3, 10], [2, 9, 13], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1687

theorem s_K5_p_1689 : FcLB (evalCNF [[3, 10], [9, 13], [8, 11, 13], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_15

theorem s_K5_p_1690 : FcLB (evalCNF [[3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1689

theorem s_K5_p_1691 : FcLB (evalCNF [[3, 10], [9, 13], [11, 13], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_14

theorem s_K5_p_1692 : FcLB (evalCNF [[3, 10], [11, 13], [2, 9, 13], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1691

theorem s_K5_p_1693 : FcLB (evalCNF [[0], [3, 10], [11, 13], [2, 9, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1692

theorem s_K5_p_1694 : FcLB (evalCNF [[0, 8], [3, 10], [9, 13], [8, 11, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1689

theorem s_K5_p_1695 : FcLB (evalCNF [[0, 8], [3, 10], [8, 11, 13], [9, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1696 : FcLB (evalCNF [[2, 13], [10, 11], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1697 : FcLB (evalCNF [[0, 8], [10, 11], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1698 : FcLB (evalCNF [[10], [2, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1422

theorem s_K5_p_1699 : FcLB (evalCNF [[2, 13], [10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1698

theorem s_K5_p_1700 : FcLB (evalCNF [[8], [2, 13], [10, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1699

theorem s_K5_p_1701 : FcLB (evalCNF [[0], [10, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_127

theorem s_K5_p_1702 : FcLB (evalCNF [[0, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1701

theorem s_K5_p_1703 : FcLB (evalCNF [[13], [0, 8], [10, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1702

theorem s_K5_p_1704 : FcLB (evalCNF [[8], [13], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_128

theorem s_K5_p_1705 : FcLB (evalCNF [[0, 8], [2, 13], [10, 11], [8, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1696 s_K5_p_1697 s_K5_p_1700 s_K5_p_1703 s_K5_p_1704

theorem s_K5_p_1706 : FcLB (evalCNF [[0, 8], [2, 13], [3, 10], [10, 11], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1705

theorem s_K5_p_1707 : FcLB (evalCNF [[0, 8], [2, 9, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1415

theorem s_K5_p_1708 : FcLB (evalCNF [[10], [0, 8], [2, 9, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1707

theorem s_K5_p_1709 : FcLB (evalCNF [[0, 8], [2, 9, 13], [8, 11, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1633

theorem s_K5_p_1710 : FcLB (evalCNF [[9, 11], [2, 9, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_30

theorem s_K5_p_1711 : FcLB (evalCNF [[0, 8], [9, 11], [2, 9, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1710

theorem s_K5_p_1712 : FcLB (evalCNF [[3], [0, 8], [9, 11], [2, 9, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1711

theorem s_K5_p_1713 : FcLB (evalCNF [[3, 10], [9, 10], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1714 : FcLB (evalCNF [[8], [3, 10], [9, 10], [9, 13]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1713

theorem s_K5_p_1715 : FcLB (evalCNF [[3, 10], [8, 13], [9, 10], [9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1716 : FcLB (evalCNF [[0, 8], [3, 10], [8, 13], [9, 10], [9, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1714 s_K5_p_1715

theorem s_K5_p_1717 : FcLB (evalCNF [[0, 8], [3, 10], [8, 13], [9, 10], [2, 9, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1716

theorem s_K5_p_1718 : FcLB (evalCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]]) 10 :=
  have hn : isNormCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 0 false = [[8], [3, 10], [2, 9, 13], [9, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[8], [3, 10], [2, 9, 13], [9, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 0 true = [[3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 2 false = [[0, 8], [3, 10], [9, 13], [8, 11, 13], [9, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [3, 10], [9, 13], [8, 11, 13], [9, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 2 true = [[0, 8], [3, 10], [8, 11, 13], [9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [3, 10], [8, 11, 13], [9, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 3 false = [[10], [0, 8], [2, 9, 13], [8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[10], [0, 8], [2, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 3 true = [[0, 8], [2, 9, 13], [8, 11, 13], [9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [2, 9, 13], [8, 11, 13], [9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 8 false = [[0], [3, 10], [11, 13], [2, 9, 13], [9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [3, 10], [11, 13], [2, 9, 13], [9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 8 true = [[3, 10], [2, 9, 13], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 10], [2, 9, 13], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 9 false = [[0, 8], [2, 13], [3, 10], [10, 11], [8, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [2, 13], [3, 10], [10, 11], [8, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 9 true = [[0, 8], [3, 10], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 10], [8, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 10 false = [[3], [0, 8], [9, 11], [2, 9, 13], [8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[3], [0, 8], [9, 11], [2, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 10 true = [[0, 8], [2, 9, 13], [8, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [2, 9, 13], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 11 false = [[0, 8], [3, 10], [8, 13], [9, 10], [2, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [3, 10], [8, 13], [9, 10], [2, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 11 true = [[0, 8], [3, 10], [2, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [3, 10], [2, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 13 false = [[0, 8], [2, 9], [3, 10], [8, 11], [9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [2, 9], [3, 10], [8, 11], [9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] 13 true = [[0, 8], [3, 10], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [3, 10], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 8, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1690) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1690)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1690) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1690)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1693) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1690) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1690)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1690) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1690)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1690) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1690)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1690) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1690)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1688) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1690) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1690)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1695) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1695) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1695) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1695) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1695) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1694) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1695) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1680)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1708) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1708) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1709) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1708) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1708) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1709) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1708) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1712) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1709) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_1709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1708) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1708) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1709) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1708) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1708) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1709) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1709)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1693) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1693) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1693)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1693) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1693) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1712) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1693)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1693) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1693) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1717) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1693)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1693) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1693) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1680) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1693)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1712) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1717) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1680) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1706)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1712) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1712) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1717) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1712) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1712) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1680) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1712)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1717) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1717) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1680) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1717)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_1719 : FcLB (evalCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 0 false = [[8], [2, 9, 13], [3, 10, 14], [9, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[8], [2, 9, 13], [3, 10, 14], [9, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 0 true = [[2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 2 false = [[0, 8], [9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 2 true = [[0, 8], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 3 false = [[0, 8], [10, 14], [2, 9, 13], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 8], [10, 14], [2, 9, 13], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 3 true = [[0, 8], [2, 9, 13], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [2, 9, 13], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 8 false = [[0], [2, 9, 13], [3, 10, 14], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [2, 9, 13], [3, 10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 8 true = [[2, 9, 13], [3, 10, 14], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 9, 13], [3, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 9 false = [[0, 8], [2, 13], [10, 11], [3, 10, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [2, 13], [10, 11], [3, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 9 true = [[0, 8], [3, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 10 false = [[0, 8], [3, 14], [9, 11], [2, 9, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [3, 14], [9, 11], [2, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 10 true = [[0, 8], [2, 9, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [2, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 11 false = [[0, 8], [9, 10], [2, 9, 13], [3, 10, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [9, 10], [2, 9, 13], [3, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 11 true = [[0, 8], [2, 9, 13], [3, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [2, 9, 13], [3, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 13 false = [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 13 true = [[0, 8], [3, 10, 14], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [3, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 14 false = [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 14 true = [[0, 8], [2, 9, 13], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [2, 9, 13], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 8, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1630) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1635) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1642) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1718) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1631) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1631)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1630) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1630) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1630) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1630) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1630) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1630) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1627) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1630) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1630)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1635) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1635) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1635) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1635) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1635) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1632) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1635) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1718)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1642) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1636) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1718) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1636)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1642) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1718) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1637)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1642) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1718) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1638)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1642) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1642) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1642) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1642) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1718) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1718)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1718) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1686)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1720 : FcLB (evalCNF [[0, 8], [2, 9, 13], [3, 10, 14], [1, 9, 10, 11], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1719

theorem s_K5_p_1721 : FcLB (evalCNF [[2, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1589

theorem s_K5_p_1722 : FcLB (evalCNF [[8], [2, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1721

theorem s_K5_p_1723 : FcLB (evalCNF [[2, 9, 12], [8, 11, 14], [9, 10, 11], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1292

theorem s_K5_p_1724 : FcLB (evalCNF [[2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1723

theorem s_K5_p_1725 : FcLB (evalCNF [[11, 14], [2, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1319

theorem s_K5_p_1726 : FcLB (evalCNF [[0], [11, 14], [2, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1725

theorem s_K5_p_1727 : FcLB (evalCNF [[0, 8], [2, 9, 12], [8, 11, 14], [9, 10, 11], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1723

theorem s_K5_p_1728 : FcLB (evalCNF [[9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1292

theorem s_K5_p_1729 : FcLB (evalCNF [[0, 8], [9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1728

theorem s_K5_p_1730 : FcLB (evalCNF [[1, 10, 11], [3, 10, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1653

theorem s_K5_p_1731 : FcLB (evalCNF [[0, 8], [1, 10, 11], [3, 10, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1730

theorem s_K5_p_1732 : FcLB (evalCNF [[0, 8], [1, 10, 11], [8, 11, 14], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1731

theorem s_K5_p_1733 : FcLB (evalCNF [[0, 8], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1732

theorem s_K5_p_1734 : FcLB (evalCNF [[2, 9, 12], [8, 11, 14], [10, 12, 14], [1, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1304

theorem s_K5_p_1735 : FcLB (evalCNF [[0, 8], [2, 9, 12], [8, 11, 14], [10, 12, 14], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1734

theorem s_K5_p_1736 : FcLB (evalCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1460

theorem s_K5_p_1737 : FcLB (evalCNF [[0, 8], [9, 11], [9, 12], [12, 14], [8, 11, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_843 s_K5_p_1547

theorem s_K5_p_1738 : FcLB (evalCNF [[8], [9, 11], [12, 14]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1033

theorem s_K5_p_1739 : FcLB (evalCNF [[0, 8], [9, 11], [12, 14], [8, 11, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_844 s_K5_p_1441 s_K5_p_1738 s_K5_p_1445 s_K5_p_1446

theorem s_K5_p_1740 : FcLB (evalCNF [[0, 8], [9, 11], [12, 14], [2, 9, 12], [8, 11, 14]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1737 s_K5_p_1739

theorem s_K5_p_1741 : FcLB (evalCNF [[0, 8], [9, 11], [2, 9, 12], [3, 12, 14], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1740

theorem s_K5_p_1742 : FcLB (evalCNF [[0, 8], [1, 9, 11], [2, 9, 12], [3, 12, 14], [8, 11, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1741

theorem s_K5_p_1743 : FcLB (evalCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1686

theorem s_K5_p_1744 : FcLB (evalCNF [[8], [9, 12], [10, 12], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_828

theorem s_K5_p_1745 : FcLB (evalCNF [[8, 11], [9, 12], [10, 12], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_828

theorem s_K5_p_1746 : FcLB (evalCNF [[0, 8], [8, 11], [9, 12], [10, 12], [9, 10, 11]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1744 s_K5_p_1745

theorem s_K5_p_1747 : FcLB (evalCNF [[0, 8], [8, 11], [9, 12], [3, 10, 12], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1746

theorem s_K5_p_1748 : FcLB (evalCNF [[0, 8], [8, 11], [2, 9, 12], [3, 10, 12], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1747

theorem s_K5_p_1749 : FcLB (evalCNF [[0, 8], [8, 11], [2, 9, 12], [3, 10, 12], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1748

end FcKernel.Certs
