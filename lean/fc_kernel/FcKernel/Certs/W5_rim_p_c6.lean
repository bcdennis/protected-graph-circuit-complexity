import FcKernel.CertHelpers
import FcKernel.Certs.W5_rim_p_c0
import FcKernel.Certs.W5_rim_p_c1
import FcKernel.Certs.W5_rim_p_c2
import FcKernel.Certs.W5_rim_p_c3
import FcKernel.Certs.W5_rim_p_c4
import FcKernel.Certs.W5_rim_p_c5

namespace FcKernel.Certs

theorem s_W5_rim_p_1500 : FcLB (evalCNF [[1], [2, 7], [3, 9], [11, 12], [7, 9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1499

theorem s_W5_rim_p_1501 : FcLB (evalCNF [[7], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1139

theorem s_W5_rim_p_1502 : FcLB (evalCNF [[9], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1049

theorem s_W5_rim_p_1503 : FcLB (evalCNF [[7], [9], [1, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1169

theorem s_W5_rim_p_1504 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1237 s_W5_rim_p_1236 s_W5_rim_p_1501 s_W5_rim_p_1502 s_W5_rim_p_1503

theorem s_W5_rim_p_1505 : FcLB (evalCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1504

theorem s_W5_rim_p_1506 : FcLB (evalCNF [[2, 7], [3, 9], [6, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1507 : FcLB (evalCNF [[6], [2, 7], [3, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1454

theorem s_W5_rim_p_1508 : FcLB (evalCNF [[9], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1004

theorem s_W5_rim_p_1509 : FcLB (evalCNF [[6], [9], [2, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1178

theorem s_W5_rim_p_1510 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1506 s_W5_rim_p_985 s_W5_rim_p_1507 s_W5_rim_p_1508 s_W5_rim_p_1509

theorem s_W5_rim_p_1511 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1510

theorem s_W5_rim_p_1512 : FcLB (evalCNF [[3, 9], [11, 12], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1513 : FcLB (evalCNF [[3, 9], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1104

theorem s_W5_rim_p_1514 : FcLB (evalCNF [[6], [3, 9], [11, 12]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1513

theorem s_W5_rim_p_1515 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1512 s_W5_rim_p_907 s_W5_rim_p_1514 s_W5_rim_p_912 s_W5_rim_p_913

theorem s_W5_rim_p_1516 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12], [6, 7, 9, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1515

theorem s_W5_rim_p_1517 : FcLB (evalCNF [[2, 7], [11, 12], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1518 : FcLB (evalCNF [[6], [2, 7], [11, 12]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1493

theorem s_W5_rim_p_1519 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1517 s_W5_rim_p_976 s_W5_rim_p_1518 s_W5_rim_p_1322 s_W5_rim_p_1323

theorem s_W5_rim_p_1520 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12], [6, 7, 9, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1519

theorem s_W5_rim_p_1521 : FcLB (evalCNF [[3, 9], [11, 12], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1522 : FcLB (evalCNF [[2, 7], [11, 12], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1523 : FcLB (evalCNF [[7], [3, 9], [11, 12]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1513

theorem s_W5_rim_p_1524 : FcLB (evalCNF [[2, 7], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1329

theorem s_W5_rim_p_1525 : FcLB (evalCNF [[9], [2, 7], [11, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1524

theorem s_W5_rim_p_1526 : FcLB (evalCNF [[7], [9], [11, 12]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_691

theorem s_W5_rim_p_1527 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12], [7, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1521 s_W5_rim_p_1522 s_W5_rim_p_1523 s_W5_rim_p_1525 s_W5_rim_p_1526

theorem s_W5_rim_p_1528 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12], [6, 7, 9, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1527

theorem s_W5_rim_p_1529 : FcLB (evalCNF [[1, 6], [11, 12], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1530 : FcLB (evalCNF [[7], [1, 6], [11, 12]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1485

theorem s_W5_rim_p_1531 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1529 s_W5_rim_p_1196 s_W5_rim_p_1530 s_W5_rim_p_1336 s_W5_rim_p_1337

theorem s_W5_rim_p_1532 : FcLB (evalCNF [[3], [1, 6], [2, 7], [11, 12], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1531

theorem s_W5_rim_p_1533 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]]) 10 :=
  have hn : isNormCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 1 false = [[6], [2, 7], [3, 9], [11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [3, 9], [11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 1 true = [[2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 2 false = [[7], [1, 6], [3, 9], [11, 12]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [3, 9], [11, 12]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 2 true = [[1, 6], [3, 9], [11, 12], [6, 7, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [3, 9], [11, 12], [6, 7, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 3 false = [[9], [1, 6], [2, 7], [11, 12]] := rfl
  have hn0_3 : isNormCNF [[9], [1, 6], [2, 7], [11, 12]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 3 true = [[1, 6], [2, 7], [11, 12], [6, 7, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [2, 7], [11, 12], [6, 7, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 6 false = [[1], [2, 7], [3, 9], [11, 12], [7, 9, 11]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [3, 9], [11, 12], [7, 9, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 6 true = [[2, 7], [3, 9], [11, 12]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [3, 9], [11, 12]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 7 false = [[2], [1, 6], [3, 9], [11, 12], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [3, 9], [11, 12], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 7 true = [[1, 6], [3, 9], [11, 12]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [3, 9], [11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 9 false = [[3], [1, 6], [2, 7], [11, 12], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[3], [1, 6], [2, 7], [11, 12], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 9 true = [[1, 6], [2, 7], [11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [11, 12]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 11 false = [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 11 true = [[1, 6], [2, 7], [3, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [3, 9]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 12 false = [[11], [1, 6], [2, 7], [3, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [1, 6], [2, 7], [3, 9]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [6, 7, 9, 11]] 12 true = [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 6, 7, 9, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1520) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1528)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1532) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1511) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1528)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1520) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km3 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1516)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1532) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1511) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1516)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km4 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1520)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1520)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1532) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1532) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1520) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_1520)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km4 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1520)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1520) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1511) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1520) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1520)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1532) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1500) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1511)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1532) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1490) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1511)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1532) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1532) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1532) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1532) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1511)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1505) (fg_km2_d1 hn hr1_12 rfl (le_of_ble rfl) s_W5_rim_p_1511)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1534 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [5, 12], [11, 12], [6, 7, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1533

theorem s_W5_rim_p_1535 : FcLB (evalCNF [[2, 7], [9, 10], [6, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1536 : FcLB (evalCNF [[7], [9, 10]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_388

theorem s_W5_rim_p_1537 : FcLB (evalCNF [[2, 7], [9, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1536

theorem s_W5_rim_p_1538 : FcLB (evalCNF [[6], [2, 7], [9, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1537

theorem s_W5_rim_p_1539 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [6, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1535 s_W5_rim_p_985 s_W5_rim_p_1538 s_W5_rim_p_1508 s_W5_rim_p_1509

theorem s_W5_rim_p_1540 : FcLB (evalCNF [[12], [1, 6], [2, 7], [9, 10], [6, 7, 9]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1539

theorem s_W5_rim_p_1541 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 12], [6, 7, 9]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1539

theorem s_W5_rim_p_1542 : FcLB (evalCNF [[1, 6], [2, 7], [5, 12], [9, 10], [10, 12], [6, 7, 9]]) 10 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1540 s_W5_rim_p_1541

theorem s_W5_rim_p_1543 : FcLB (evalCNF [[1, 6], [2, 7], [5, 12], [10, 12], [3, 9, 10], [6, 7, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1542

theorem s_W5_rim_p_1544 : FcLB (evalCNF [[3, 10], [5, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1359

theorem s_W5_rim_p_1545 : FcLB (evalCNF [[11], [3, 10], [5, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1544

theorem s_W5_rim_p_1546 : FcLB (evalCNF [[12], [7, 11]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1355

theorem s_W5_rim_p_1547 : FcLB (evalCNF [[5, 12], [7, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1546

theorem s_W5_rim_p_1548 : FcLB (evalCNF [[10], [5, 12], [7, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1547

theorem s_W5_rim_p_1549 : FcLB (evalCNF [[10], [11], [5, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1352

theorem s_W5_rim_p_1550 : FcLB (evalCNF [[3, 10], [5, 12], [7, 11], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1058 s_W5_rim_p_1250 s_W5_rim_p_1545 s_W5_rim_p_1548 s_W5_rim_p_1549

theorem s_W5_rim_p_1551 : FcLB (evalCNF [[3, 10], [5, 12], [6, 7, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1550

theorem s_W5_rim_p_1552 : FcLB (evalCNF [[1, 6], [3, 10], [5, 12], [6, 7, 11], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1551

theorem s_W5_rim_p_1553 : FcLB (evalCNF [[5, 12], [6, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_676

theorem s_W5_rim_p_1554 : FcLB (evalCNF [[10], [5, 12], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1553

theorem s_W5_rim_p_1555 : FcLB (evalCNF [[3, 10], [5, 12], [6, 11], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1058 s_W5_rim_p_762 s_W5_rim_p_1545 s_W5_rim_p_1554 s_W5_rim_p_1549

theorem s_W5_rim_p_1556 : FcLB (evalCNF [[3, 10], [5, 12], [6, 7, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1555

theorem s_W5_rim_p_1557 : FcLB (evalCNF [[2, 7], [3, 10], [5, 12], [6, 7, 11], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1556

theorem s_W5_rim_p_1558 : FcLB (evalCNF [[6], [3, 10], [5, 12], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1058

theorem s_W5_rim_p_1559 : FcLB (evalCNF [[1, 6], [3, 10], [5, 12], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1558

theorem s_W5_rim_p_1560 : FcLB (evalCNF [[7], [1, 6], [3, 10], [5, 12], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1559

theorem s_W5_rim_p_1561 : FcLB (evalCNF [[2], [3, 10], [5, 12], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1058

theorem s_W5_rim_p_1562 : FcLB (evalCNF [[2, 7], [3, 10], [5, 12], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1561

theorem s_W5_rim_p_1563 : FcLB (evalCNF [[6], [2, 7], [3, 10], [5, 12], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1562

theorem s_W5_rim_p_1564 : FcLB (evalCNF [[7], [3, 10], [5, 12], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1084

theorem s_W5_rim_p_1565 : FcLB (evalCNF [[6], [7], [3, 10], [5, 12], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1564

theorem s_W5_rim_p_1566 : FcLB (evalCNF [[1, 6], [2, 7], [3, 10], [5, 12], [6, 7, 11], [10, 11, 12]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1552 s_W5_rim_p_1557 s_W5_rim_p_1560 s_W5_rim_p_1563 s_W5_rim_p_1565

theorem s_W5_rim_p_1567 : FcLB (evalCNF [[1, 6], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1124

theorem s_W5_rim_p_1568 : FcLB (evalCNF [[1, 6], [2, 7], [10, 11, 12], [6, 7, 9, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1520

theorem s_W5_rim_p_1569 : FcLB (evalCNF [[1, 6], [2, 7], [5, 12], [10, 11, 12], [6, 7, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1568

theorem s_W5_rim_p_1570 : FcLB (evalCNF [[1, 6], [9, 10], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_582

theorem s_W5_rim_p_1571 : FcLB (evalCNF [[2], [1, 6], [9, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1570

theorem s_W5_rim_p_1572 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 9, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_985

theorem s_W5_rim_p_1573 : FcLB (evalCNF [[2, 7], [9, 10], [10, 11], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_989

theorem s_W5_rim_p_1574 : FcLB (evalCNF [[1], [2, 7], [9, 10], [10, 11], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1573

theorem s_W5_rim_p_1575 : FcLB (evalCNF [[1, 6], [2, 7], [10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_983

theorem s_W5_rim_p_1576 : FcLB (evalCNF [[9, 10], [10, 11], [6, 7, 9, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_569

theorem s_W5_rim_p_1577 : FcLB (evalCNF [[2, 7], [9, 10], [10, 11], [6, 7, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1576

theorem s_W5_rim_p_1578 : FcLB (evalCNF [[9, 10], [10, 11], [6, 7, 9, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_978

theorem s_W5_rim_p_1579 : FcLB (evalCNF [[1, 6], [9, 10], [10, 11], [6, 7, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1578

theorem s_W5_rim_p_1580 : FcLB (evalCNF [[9], [11], [1, 6], [2, 7]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1390

theorem s_W5_rim_p_1581 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]]) 9 :=
  have hn : isNormCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 1 false = [[6], [2, 7], [9, 10], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [9, 10], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 1 true = [[2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 2 false = [[7], [1, 6], [9, 10], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [9, 10], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 2 true = [[1, 6], [9, 10], [10, 11], [6, 7, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 6 false = [[1], [2, 7], [9, 10], [10, 11], [7, 9, 11]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [9, 10], [10, 11], [7, 9, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 6 true = [[2, 7], [9, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [9, 10], [10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 7 false = [[2], [1, 6], [9, 10], [10, 11], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [9, 10], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 7 true = [[1, 6], [9, 10], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 9 false = [[10], [1, 6], [2, 7], [6, 7, 11]] := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 9 true = [[1, 6], [2, 7], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 10 false = [[9], [11], [1, 6], [2, 7]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [1, 6], [2, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 10 true = [[1, 6], [2, 7], [6, 7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 7], [6, 7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 11 false = [[10], [1, 6], [2, 7], [6, 7, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [1, 6], [2, 7], [6, 7, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 11 true = [[1, 6], [2, 7], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [9, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1572) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1572) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1572) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1575 rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km5 hn hn1_11 hr1_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1575 rfl (le_of_ble rfl) s_W5_rim_p_995)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km5 hn hn1_11 hr0_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1580 rfl (le_of_ble rfl) s_W5_rim_p_1572) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1572) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1572)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1582 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 11, 12], [6, 7, 9, 11]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1581

theorem s_W5_rim_p_1583 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1582

theorem s_W5_rim_p_1584 : FcLB (evalCNF [[2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1445

theorem s_W5_rim_p_1585 : FcLB (evalCNF [[1, 6], [5, 12], [6, 9], [10, 12], [3, 9, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_721

theorem s_W5_rim_p_1586 : FcLB (evalCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 1 false = [[6], [5, 12], [3, 9, 10], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [5, 12], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 1 true = [[5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn1_1 : isNormCNF [[5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 3 false = [[1, 6], [5, 12], [9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn0_3 : isNormCNF [[1, 6], [5, 12], [9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 3 true = [[1, 6], [5, 12], [6, 9, 11], [10, 11, 12]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [5, 12], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 5 false = [[12], [1, 6], [3, 9, 10], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[12], [1, 6], [3, 9, 10], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 5 true = [[1, 6], [3, 9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [3, 9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 6 false = [[1], [5, 12], [9, 11], [3, 9, 10], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [5, 12], [9, 11], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 6 true = [[5, 12], [3, 9, 10], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[5, 12], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 9 false = [[1, 6], [3, 10], [5, 12], [6, 11], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[1, 6], [3, 10], [5, 12], [6, 11], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 9 true = [[1, 6], [5, 12], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [5, 12], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 10 false = [[1, 6], [3, 9], [5, 12], [11, 12], [6, 9, 11]] := rfl
  have hr1_10 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 10 true = [[1, 6], [5, 12], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 12], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 11 false = [[1, 6], [5, 12], [6, 9], [10, 12], [3, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [5, 12], [6, 9], [10, 12], [3, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 11 true = [[1, 6], [5, 12], [3, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [5, 12], [3, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 12 false = [[5], [1, 6], [10, 11], [3, 9, 10], [6, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[5], [1, 6], [10, 11], [3, 9, 10], [6, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 12 true = [[1, 6], [3, 9, 10], [6, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [3, 9, 10], [6, 9, 11]] = true := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_729)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_1112)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1585)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1587 : FcLB (evalCNF [[2], [1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1586

theorem s_W5_rim_p_1588 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1504

theorem s_W5_rim_p_1589 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9, 10], [6, 7, 9, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1588

theorem s_W5_rim_p_1590 : FcLB (evalCNF [[12], [1, 6], [2, 7], [3, 9, 10], [6, 7, 9, 11]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1589

theorem s_W5_rim_p_1591 : FcLB (evalCNF [[1, 6], [2, 7], [5, 12], [9, 10], [10, 11, 12], [6, 7, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1582

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_1592 : FcLB (evalCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]]) 13 :=
  have hn : isNormCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 1 false = [[6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 1 true = [[2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 2 false = [[7], [1, 6], [5, 12], [3, 9, 10], [10, 11, 12]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [5, 12], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 2 true = [[1, 6], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 3 false = [[1, 6], [2, 7], [5, 12], [9, 10], [10, 11, 12], [6, 7, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[1, 6], [2, 7], [5, 12], [9, 10], [10, 11, 12], [6, 7, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 3 true = [[1, 6], [2, 7], [5, 12], [10, 11, 12], [6, 7, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [2, 7], [5, 12], [10, 11, 12], [6, 7, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 5 false = [[12], [1, 6], [2, 7], [3, 9, 10], [6, 7, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[12], [1, 6], [2, 7], [3, 9, 10], [6, 7, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 5 true = [[1, 6], [2, 7], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [2, 7], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 6 false = [[1], [2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 6 true = [[2, 7], [5, 12], [3, 9, 10], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [5, 12], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 7 false = [[2], [1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 7 true = [[1, 6], [5, 12], [3, 9, 10], [10, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [5, 12], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 9 false = [[1, 6], [2, 7], [3, 10], [5, 12], [6, 7, 11], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[1, 6], [2, 7], [3, 10], [5, 12], [6, 7, 11], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 9 true = [[1, 6], [2, 7], [5, 12], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [5, 12], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 10 false = [[1, 6], [2, 7], [3, 9], [5, 12], [11, 12], [6, 7, 9, 11]] := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 10 true = [[1, 6], [2, 7], [5, 12], [6, 7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 7], [5, 12], [6, 7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 11 false = [[1, 6], [2, 7], [5, 12], [10, 12], [3, 9, 10], [6, 7, 9]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [2, 7], [5, 12], [10, 12], [3, 9, 10], [6, 7, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 11 true = [[1, 6], [2, 7], [5, 12], [3, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 12 false = [[5], [1, 6], [2, 7], [10, 11], [3, 9, 10], [6, 7, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[5], [1, 6], [2, 7], [10, 11], [3, 9, 10], [6, 7, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] 12 true = [[1, 6], [2, 7], [3, 9, 10], [6, 7, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [2, 7], [3, 9, 10], [6, 7, 9, 11]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1584) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1587) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1587) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1587) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km4 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1584)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1587) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1587) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km4 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1567)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1591) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1569)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1590) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1583)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_1583)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1587) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1474) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1587) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1587) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1587) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1587) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1566) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1534)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1543) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1483)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1593 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1045

theorem s_W5_rim_p_1594 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1201

theorem s_W5_rim_p_1595 : FcLB (evalCNF [[11], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1208

theorem s_W5_rim_p_1596 : FcLB (evalCNF [[11], [13], [1, 6], [2, 7]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1595

theorem s_W5_rim_p_1597 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]]) 9 :=
  have hn : isNormCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 1 false = [[6], [2, 7], [11, 12], [12, 13]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [11, 12], [12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 1 true = [[2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 2 false = [[7], [1, 6], [11, 12], [12, 13]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [11, 12], [12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 2 true = [[1, 6], [11, 12], [12, 13], [6, 7, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 6 false = [[1], [2, 7], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 6 true = [[2, 7], [11, 12], [12, 13]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [11, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 7 false = [[2], [1, 6], [11, 12], [12, 13], [6, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [11, 12], [12, 13], [6, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 7 true = [[1, 6], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 11 false = [[12], [1, 6], [2, 7], [6, 7, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 6], [2, 7], [6, 7, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 11 true = [[1, 6], [2, 7], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 12 false = [[11], [13], [1, 6], [2, 7]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [1, 6], [2, 7]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 12 true = [[1, 6], [2, 7], [6, 7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [2, 7], [6, 7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 13 false = [[12], [1, 6], [2, 7], [6, 7, 11]] := rfl
  have hr1_13 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 13 true = [[1, 6], [2, 7], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [2, 7], [11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 7, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1593) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km2_d2 hn hn1_1 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1593) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn1_2 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1593) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1593) (fg_km6 hn hn1_11 hr1_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1596 rfl (le_of_ble rfl) s_W5_rim_p_1593) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km6 hn hn1_11 hr1_11 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1594 rfl (le_of_ble rfl) s_W5_rim_p_1211)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km6 hn hn0_12 hr0_12 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1594 rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1593)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1598 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1597

theorem s_W5_rim_p_1599 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12], [5, 12, 13], [6, 7, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1598

theorem s_W5_rim_p_1600 : FcLB (evalCNF [[1, 6], [2, 7], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1599

theorem s_W5_rim_p_1601 : FcLB (evalCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1160

theorem s_W5_rim_p_1602 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1481

theorem s_W5_rim_p_1603 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 11, 12], [6, 7, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1602

theorem s_W5_rim_p_1604 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1603

theorem s_W5_rim_p_1605 : FcLB (evalCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1472

theorem s_W5_rim_p_1606 : FcLB (evalCNF [[9, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1607 : FcLB (evalCNF [[7], [9, 10], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1606

theorem s_W5_rim_p_1608 : FcLB (evalCNF [[9, 10], [10, 12], [12, 13], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1609 : FcLB (evalCNF [[2, 7], [9, 10], [10, 12], [12, 13], [7, 9, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1607 s_W5_rim_p_1608

theorem s_W5_rim_p_1610 : FcLB (evalCNF [[2, 7], [9, 10], [10, 12], [12, 13], [6, 7, 9, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1609

theorem s_W5_rim_p_1611 : FcLB (evalCNF [[6], [9, 10], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1606

theorem s_W5_rim_p_1612 : FcLB (evalCNF [[9, 10], [10, 12], [12, 13], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1613 : FcLB (evalCNF [[1, 6], [9, 10], [10, 12], [12, 13], [6, 9, 13]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1611 s_W5_rim_p_1612

theorem s_W5_rim_p_1614 : FcLB (evalCNF [[1, 6], [9, 10], [10, 12], [12, 13], [6, 7, 9, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1613

theorem s_W5_rim_p_1615 : FcLB (evalCNF [[2, 7], [9, 10], [10, 12], [12, 13]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1607

theorem s_W5_rim_p_1616 : FcLB (evalCNF [[6], [2, 7], [9, 10], [10, 12], [12, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1615

theorem s_W5_rim_p_1617 : FcLB (evalCNF [[1, 6], [9, 10], [10, 12], [12, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1611

theorem s_W5_rim_p_1618 : FcLB (evalCNF [[7], [1, 6], [9, 10], [10, 12], [12, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1617

theorem s_W5_rim_p_1619 : FcLB (evalCNF [[9, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1620 : FcLB (evalCNF [[6], [9, 10], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1619

theorem s_W5_rim_p_1621 : FcLB (evalCNF [[6], [7], [9, 10], [10, 12], [12, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1620

theorem s_W5_rim_p_1622 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 12], [12, 13], [6, 7, 9, 13]]) 10 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1610 s_W5_rim_p_1614 s_W5_rim_p_1616 s_W5_rim_p_1618 s_W5_rim_p_1621

theorem s_W5_rim_p_1623 : FcLB (evalCNF [[1, 6], [2, 7], [10, 12], [12, 13], [3, 9, 10], [6, 7, 9, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1622

theorem s_W5_rim_p_1624 : FcLB (evalCNF [[1, 6], [2, 7], [10, 12], [3, 9, 10], [5, 12, 13], [6, 7, 9, 13]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1623

theorem s_W5_rim_p_1625 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 9, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1236

theorem s_W5_rim_p_1626 : FcLB (evalCNF [[1, 6], [2, 7], [10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1476

theorem s_W5_rim_p_1627 : FcLB (evalCNF [[9], [11], [1, 6], [2, 7]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1595

theorem s_W5_rim_p_1628 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]]) 9 :=
  have hn : isNormCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 1 false = [[6], [2, 7], [9, 10], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [9, 10], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 1 true = [[2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 2 false = [[7], [1, 6], [9, 10], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [9, 10], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 2 true = [[1, 6], [9, 10], [10, 11], [6, 7, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 6 false = [[1], [2, 7], [9, 10], [10, 11], [7, 9, 11]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [9, 10], [10, 11], [7, 9, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 6 true = [[2, 7], [9, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [9, 10], [10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 7 false = [[2], [1, 6], [9, 10], [10, 11], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [9, 10], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 7 true = [[1, 6], [9, 10], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 9 false = [[10], [1, 6], [2, 7], [6, 7, 11]] := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 9 true = [[1, 6], [2, 7], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 10 false = [[9], [11], [1, 6], [2, 7]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [1, 6], [2, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 10 true = [[1, 6], [2, 7], [6, 7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 7], [6, 7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 11 false = [[10], [1, 6], [2, 7], [6, 7, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [1, 6], [2, 7], [6, 7, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 11 true = [[1, 6], [2, 7], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [9, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1625) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1625)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1577)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1579)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1625) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1625)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1579)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1574)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1625) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1571)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1626 rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km5 hn hn1_11 hr1_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1626 rfl (le_of_ble rfl) s_W5_rim_p_1480)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km5 hn hn1_11 hr0_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1627 rfl (le_of_ble rfl) s_W5_rim_p_1625) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1625) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1625)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1629 : FcLB (evalCNF [[5], [1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1628

theorem s_W5_rim_p_1630 : FcLB (evalCNF [[7], [1, 6], [5, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1295

theorem s_W5_rim_p_1631 : FcLB (evalCNF [[7], [13], [1, 6]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_322

theorem s_W5_rim_p_1632 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1045 s_W5_rim_p_1044 s_W5_rim_p_1209 s_W5_rim_p_1630 s_W5_rim_p_1631

theorem s_W5_rim_p_1633 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1632

theorem s_W5_rim_p_1634 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1633

theorem s_W5_rim_p_1635 : FcLB (evalCNF [[5, 13], [9, 10], [10, 11], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_434

theorem s_W5_rim_p_1636 : FcLB (evalCNF [[2], [5, 13], [9, 10], [10, 11], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1635

theorem s_W5_rim_p_1637 : FcLB (evalCNF [[2, 7], [5, 13], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1030

theorem s_W5_rim_p_1638 : FcLB (evalCNF [[5], [2, 7], [9, 10], [10, 11], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1573

theorem s_W5_rim_p_1639 : FcLB (evalCNF [[2, 7], [5, 13], [10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1028

theorem s_W5_rim_p_1640 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_560

theorem s_W5_rim_p_1641 : FcLB (evalCNF [[2, 7], [9, 10], [10, 11], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1640

theorem s_W5_rim_p_1642 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_978

theorem s_W5_rim_p_1643 : FcLB (evalCNF [[5, 13], [9, 10], [10, 11], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1642

theorem s_W5_rim_p_1644 : FcLB (evalCNF [[11], [2, 7], [5, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1001

theorem s_W5_rim_p_1645 : FcLB (evalCNF [[9], [11], [2, 7], [5, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1644

theorem s_W5_rim_p_1646 : FcLB (evalCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 2 false = [[7], [5, 13], [9, 10], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[7], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 2 true = [[5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 5 false = [[13], [2, 7], [9, 10], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[13], [2, 7], [9, 10], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 5 true = [[2, 7], [9, 10], [10, 11], [7, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[2, 7], [9, 10], [10, 11], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 7 false = [[2], [5, 13], [9, 10], [10, 11], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [5, 13], [9, 10], [10, 11], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 7 true = [[5, 13], [9, 10], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[5, 13], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 9 false = [[10], [2, 7], [5, 13], [7, 11, 13]] := rfl
  have hr1_9 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 9 true = [[2, 7], [5, 13], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 7], [5, 13], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 10 false = [[9], [11], [2, 7], [5, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [2, 7], [5, 13]] = true := rfl
  have hr1_10 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 10 true = [[2, 7], [5, 13], [7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[2, 7], [5, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 11 false = [[10], [2, 7], [5, 13], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [2, 7], [5, 13], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 11 true = [[2, 7], [5, 13], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[2, 7], [5, 13], [9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 13 false = [[5], [2, 7], [9, 10], [10, 11], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[5], [2, 7], [9, 10], [10, 11], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 13 true = [[2, 7], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[2, 7], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [2, 5, 7, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1641) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1637) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1637)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1643)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1641)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km3 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1641) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1641)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1641) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1637) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1641) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1637)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km3 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1641) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1641) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1641)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_1641)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1636)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1639 rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km5 hn hn1_11 hr1_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1639 rfl (le_of_ble rfl) s_W5_rim_p_1038)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km5 hn hn1_11 hr0_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1645 rfl (le_of_ble rfl) s_W5_rim_p_1637) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1637) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1637)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1637) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1637)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1638)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1647 : FcLB (evalCNF [[1], [2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1646

theorem s_W5_rim_p_1648 : FcLB (evalCNF [[1], [5, 13], [9, 10], [10, 11], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1635

theorem s_W5_rim_p_1649 : FcLB (evalCNF [[1, 6], [5, 13], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_578

theorem s_W5_rim_p_1650 : FcLB (evalCNF [[5], [1, 6], [9, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1570

theorem s_W5_rim_p_1651 : FcLB (evalCNF [[1, 6], [5, 13], [10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_576

theorem s_W5_rim_p_1652 : FcLB (evalCNF [[1, 6], [9, 10], [10, 11], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_604

theorem s_W5_rim_p_1653 : FcLB (evalCNF [[11], [1, 6], [5, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_587

theorem s_W5_rim_p_1654 : FcLB (evalCNF [[9], [11], [1, 6], [5, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1653

theorem s_W5_rim_p_1655 : FcLB (evalCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]]) 9 :=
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
  have hr1_9 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 9 true = [[1, 6], [5, 13], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [5, 13], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 10 false = [[9], [11], [1, 6], [5, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [1, 6], [5, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 10 true = [[1, 6], [5, 13], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 11 false = [[10], [1, 6], [5, 13], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [1, 6], [5, 13], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 11 true = [[1, 6], [5, 13], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [5, 13], [9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 13 false = [[5], [1, 6], [9, 10], [10, 11], [6, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[5], [1, 6], [9, 10], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] 13 true = [[1, 6], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [1, 5, 6, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_602) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1652) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_602) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_602)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_602)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_602) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_602)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_602) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1649) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_602) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1649)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_602) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_602) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_602)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km4 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_602)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1652)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km3 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1652) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1652)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1652) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1649) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1652) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1649)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km3 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1652) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1652) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1652)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_1652)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1648)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1651 rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km5 hn hn1_11 hr1_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1651 rfl (le_of_ble rfl) s_W5_rim_p_590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_590) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km5 hn hn1_11 hr0_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1654 rfl (le_of_ble rfl) s_W5_rim_p_1649) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1649) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1649)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1649) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1649)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_579) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1650)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1656 : FcLB (evalCNF [[2], [1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1655

theorem s_W5_rim_p_1657 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1628

theorem s_W5_rim_p_1658 : FcLB (evalCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1655

theorem s_W5_rim_p_1659 : FcLB (evalCNF [[2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1646

theorem s_W5_rim_p_1660 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 9, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1010

theorem s_W5_rim_p_1661 : FcLB (evalCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 9, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1660

theorem s_W5_rim_p_1662 : FcLB (evalCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 11, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1310

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_1663 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]]) 12 :=
  have hn : isNormCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 1 false = [[6], [2, 7], [5, 13], [9, 10], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 1 true = [[2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 2 false = [[7], [1, 6], [5, 13], [9, 10], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 2 true = [[1, 6], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 5 false = [[13], [1, 6], [2, 7], [9, 10], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[13], [1, 6], [2, 7], [9, 10], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 5 true = [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 6 false = [[1], [2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 6 true = [[2, 7], [5, 13], [9, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 7 false = [[2], [1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 7 true = [[1, 6], [5, 13], [9, 10], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 9 false = [[10], [1, 6], [2, 7], [5, 13], [6, 7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 9 true = [[1, 6], [2, 7], [5, 13], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [5, 13], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 10 false = [[9], [11], [1, 6], [2, 7], [5, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [1, 6], [2, 7], [5, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 10 true = [[1, 6], [2, 7], [5, 13], [6, 7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 7], [5, 13], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 11 false = [[10], [1, 6], [2, 7], [5, 13], [6, 7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 11 true = [[1, 6], [2, 7], [5, 13], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [5, 13], [9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 13 false = [[5], [1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[5], [1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 13 true = [[1, 6], [2, 7], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [2, 7], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 7, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1634) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1661) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1659)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1634) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1661) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1658)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km3 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1634) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1634)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1661) (fg_km3 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1657)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_1657)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1661) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1647)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1661) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1656)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_9 hr1_9 hr0_10 hr0_9 rfl (Or.inr ⟨rfl, hn0_10, rfl⟩) (Or.inr ⟨rfl, hn1_9, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1310) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1661) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_9 hr1_9 hr1_11 hr0_9 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn1_9, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1662) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1661) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_10 hr0_10 hr1_11 hr1_10 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn0_10, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1660) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1634) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1634)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1634)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1661) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1629)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1664 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1663

theorem s_W5_rim_p_1665 : FcLB (evalCNF [[3], [1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1597

theorem s_W5_rim_p_1666 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1244

theorem s_W5_rim_p_1667 : FcLB (evalCNF [[3, 9], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_398

theorem s_W5_rim_p_1668 : FcLB (evalCNF [[2], [3, 9], [11, 12], [12, 13], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1667

theorem s_W5_rim_p_1669 : FcLB (evalCNF [[2, 7], [3, 9], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1452

theorem s_W5_rim_p_1670 : FcLB (evalCNF [[3], [2, 7], [11, 12], [12, 13], [7, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1384

theorem s_W5_rim_p_1671 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1450

theorem s_W5_rim_p_1672 : FcLB (evalCNF [[11, 12], [12, 13], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_828

theorem s_W5_rim_p_1673 : FcLB (evalCNF [[2, 7], [11, 12], [12, 13], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1672

theorem s_W5_rim_p_1674 : FcLB (evalCNF [[11, 12], [12, 13], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_160

theorem s_W5_rim_p_1675 : FcLB (evalCNF [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1674

theorem s_W5_rim_p_1676 : FcLB (evalCNF [[11], [2, 7], [3, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1454

theorem s_W5_rim_p_1677 : FcLB (evalCNF [[11], [13], [2, 7], [3, 9]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1676

theorem s_W5_rim_p_1678 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 2 false = [[7], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_2 : isNormCNF [[7], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 2 true = [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 3 false = [[9], [2, 7], [11, 12], [12, 13]] := rfl
  have hn0_3 : isNormCNF [[9], [2, 7], [11, 12], [12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 3 true = [[2, 7], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[2, 7], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 false = [[2], [3, 9], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [3, 9], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 true = [[3, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 false = [[3], [2, 7], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3], [2, 7], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 true = [[2, 7], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[2, 7], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 false = [[12], [2, 7], [3, 9], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [2, 7], [3, 9], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 true = [[2, 7], [3, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[2, 7], [3, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 false = [[11], [13], [2, 7], [3, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [2, 7], [3, 9]] = true := rfl
  have hr1_12 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 true = [[2, 7], [3, 9], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[2, 7], [3, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 false = [[12], [2, 7], [3, 9], [7, 9, 11]] := rfl
  have hr1_13 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 true = [[2, 7], [3, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[2, 7], [3, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [2, 3, 7, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1673) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1675)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1669) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675) (fg_km2_d2 hn hn1_2 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1675)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1673)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_1673)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1673) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1673) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1673)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1673) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1669) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1673) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1673) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1673)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1668)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1669) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1670)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1669) (fg_km6 hn hn1_11 hr1_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1677 rfl (le_of_ble rfl) s_W5_rim_p_1669) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km6 hn hn1_11 hr1_11 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1671 rfl (le_of_ble rfl) s_W5_rim_p_1457)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km6 hn hn0_12 hr0_12 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1671 rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1669)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1679 : FcLB (evalCNF [[1], [2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1678

theorem s_W5_rim_p_1680 : FcLB (evalCNF [[1], [3, 9], [11, 12], [12, 13], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1667

theorem s_W5_rim_p_1681 : FcLB (evalCNF [[1, 6], [3, 9], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1135

theorem s_W5_rim_p_1682 : FcLB (evalCNF [[3], [1, 6], [11, 12], [12, 13], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_304

theorem s_W5_rim_p_1683 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1133

theorem s_W5_rim_p_1684 : FcLB (evalCNF [[11, 12], [12, 13], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_828

theorem s_W5_rim_p_1685 : FcLB (evalCNF [[1, 6], [11, 12], [12, 13], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1684

theorem s_W5_rim_p_1686 : FcLB (evalCNF [[11, 12], [12, 13], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_317

theorem s_W5_rim_p_1687 : FcLB (evalCNF [[3, 9], [11, 12], [12, 13], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1686

theorem s_W5_rim_p_1688 : FcLB (evalCNF [[11], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1139

theorem s_W5_rim_p_1689 : FcLB (evalCNF [[11], [13], [1, 6], [3, 9]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1688

theorem s_W5_rim_p_1690 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 1 false = [[6], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_1 : isNormCNF [[6], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 1 true = [[3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 3 false = [[9], [1, 6], [11, 12], [12, 13]] := rfl
  have hn0_3 : isNormCNF [[9], [1, 6], [11, 12], [12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 3 true = [[1, 6], [11, 12], [12, 13], [6, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 6 false = [[1], [3, 9], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [3, 9], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 6 true = [[3, 9], [11, 12], [12, 13]] := rfl
  have hn1_6 : isNormCNF [[3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 9 false = [[3], [1, 6], [11, 12], [12, 13], [6, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3], [1, 6], [11, 12], [12, 13], [6, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 9 true = [[1, 6], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 11 false = [[12], [1, 6], [3, 9], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 6], [3, 9], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 11 true = [[1, 6], [3, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [3, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 12 false = [[11], [13], [1, 6], [3, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [1, 6], [3, 9]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 12 true = [[1, 6], [3, 9], [6, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [3, 9], [6, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 13 false = [[12], [1, 6], [3, 9], [6, 9, 11]] := rfl
  have hr1_13 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 13 true = [[1, 6], [3, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [3, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 3, 6, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1685) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1681) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687) (fg_km2_d2 hn hn1_1 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1687)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km4 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1685)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_1685)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1685) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1685) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1685)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1685) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1681) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1685) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1685) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1685)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1680)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1681) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1682)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1681) (fg_km6 hn hn1_11 hr1_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1689 rfl (le_of_ble rfl) s_W5_rim_p_1681) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km6 hn hn1_11 hr1_11 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1683 rfl (le_of_ble rfl) s_W5_rim_p_1142)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km6 hn hn0_12 hr0_12 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1683 rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1681)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1691 : FcLB (evalCNF [[2], [1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1690

theorem s_W5_rim_p_1692 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1690

theorem s_W5_rim_p_1693 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1678

theorem s_W5_rim_p_1694 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1510

theorem s_W5_rim_p_1695 : FcLB (evalCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1694

theorem s_W5_rim_p_1696 : FcLB (evalCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 11]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1511

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_1697 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]]) 12 :=
  have hn : isNormCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 1 false = [[6], [2, 7], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 1 true = [[2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 2 false = [[7], [1, 6], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 2 true = [[1, 6], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 3 false = [[9], [1, 6], [2, 7], [11, 12], [12, 13]] := rfl
  have hn0_3 : isNormCNF [[9], [1, 6], [2, 7], [11, 12], [12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 3 true = [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 6 false = [[1], [2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 6 true = [[2, 7], [3, 9], [11, 12], [12, 13]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 7 false = [[2], [1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 7 true = [[1, 6], [3, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 9 false = [[3], [1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3], [1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 9 true = [[1, 6], [2, 7], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 11 false = [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 11 true = [[1, 6], [2, 7], [3, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [3, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 12 false = [[11], [13], [1, 6], [2, 7], [3, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [1, 6], [2, 7], [3, 9]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 12 true = [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 13 false = [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 13 true = [[1, 6], [2, 7], [3, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [2, 7], [3, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 6, 7, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1693)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1695) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1666) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1693)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1692)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1695) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1666) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1692)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km4 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_1598)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1695) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1666) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1666)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1598)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1695) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1679)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1695) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1691)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1695) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1666)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1665)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1695) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1666) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_11 hr1_11 hr0_12 hr0_11 rfl (Or.inr ⟨rfl, hn0_12, rfl⟩) (Or.inr ⟨rfl, hn1_11, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1694) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1666)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1695) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_11 hr1_11 hr1_13 hr0_11 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn1_11, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1505)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_12 hr0_12 hr1_13 hr1_12 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn0_12, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1511) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1696) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1666)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1698 : FcLB (evalCNF [[1, 6], [2, 7], [12, 13], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1697

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_1699 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]]) 15 :=
  have hn : isNormCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 1 false = [[6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 1 true = [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 2 false = [[7], [1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 2 true = [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 3 false = [[1, 6], [2, 7], [9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[1, 6], [2, 7], [9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 3 true = [[1, 6], [2, 7], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [2, 7], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 5 false = [[1, 6], [2, 7], [12, 13], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[1, 6], [2, 7], [12, 13], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 5 true = [[1, 6], [2, 7], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [2, 7], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 6 false = [[1], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 6 true = [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 7 false = [[2], [1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 7 true = [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 9 false = [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 9 true = [[1, 6], [2, 7], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 10 false = [[1, 6], [2, 7], [3, 9], [11, 12], [5, 12, 13], [6, 7, 9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 6], [2, 7], [3, 9], [11, 12], [5, 12, 13], [6, 7, 9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 10 true = [[1, 6], [2, 7], [5, 12, 13], [6, 7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 7], [5, 12, 13], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 11 false = [[1, 6], [2, 7], [10, 12], [3, 9, 10], [5, 12, 13], [6, 7, 9, 13]] := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 11 true = [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 12 false = [[1, 6], [2, 7], [5, 13], [10, 11], [3, 9, 10], [6, 7, 9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[1, 6], [2, 7], [5, 13], [10, 11], [3, 9, 10], [6, 7, 9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 12 true = [[1, 6], [2, 7], [3, 9, 10], [6, 7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [2, 7], [3, 9, 10], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 13 false = [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[1, 6], [2, 7], [5, 12], [3, 9, 10], [10, 11, 12], [6, 7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 7, 9, 11, 13]] 13 true = [[1, 6], [2, 7], [3, 9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [2, 7], [3, 9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1664) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1600) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1605)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249) (fg_km3 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km4 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1605)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1664) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1600) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1601)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1664) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1664) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_1664) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_1664) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1664) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1664) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1664) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1600)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1698) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1604) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1473)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1161)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1411) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1249) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1624) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1592) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1057)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1700 : FcLB (evalCNF [[2, 7], [1, 6, 14], [3, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 7, 9, 11, 13]]) 16 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1699

theorem s_W5_rim_p_1701 : FcLB (evalCNF [[10], [7, 8]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_170

theorem s_W5_rim_p_1702 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1701

theorem s_W5_rim_p_1703 : FcLB (evalCNF [[7, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1704 : FcLB (evalCNF [[7, 8], [8, 9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1703

theorem s_W5_rim_p_1705 : FcLB (evalCNF [[7, 8], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1706 : FcLB (evalCNF [[7, 8], [7, 9, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1705

theorem s_W5_rim_p_1707 : FcLB (evalCNF [[8, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1708 : FcLB (evalCNF [[10, 11], [8, 9, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1707

theorem s_W5_rim_p_1709 : FcLB (evalCNF [[7, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1710 : FcLB (evalCNF [[11], [7, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1709

theorem s_W5_rim_p_1711 : FcLB (evalCNF [[10], [7, 8], [7, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1705

theorem s_W5_rim_p_1712 : FcLB (evalCNF [[9, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1713 : FcLB (evalCNF [[8], [9, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1712

theorem s_W5_rim_p_1714 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1715 : FcLB (evalCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  have hn : isNormCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 false = [[8], [9, 11], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [9, 11], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 true = [[10, 11], [8, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[10, 11], [8, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 false = [[7], [9, 10], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 10], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 true = [[10, 11], [7, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [7, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 false = [[7, 8], [7, 11], [8, 10], [10, 11]] := rfl
  have hn0_9 : isNormCNF [[7, 8], [7, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 true = [[7, 8], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 false = [[11], [7, 8], [8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [7, 8], [8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 true = [[7, 8], [7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 false = [[10], [7, 8], [7, 9]] := rfl
  have hr1_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 true = [[7, 8], [8, 9, 10]] := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1713) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1713) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1708) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1713) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1713) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1708) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1708)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1710) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1710) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1711) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1711) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1714) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1702) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1714) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1702)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1710) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1710) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1711) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1711) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1710) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1710) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1711) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1711) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1711) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1711) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1716 : FcLB (evalCNF [[7, 8], [10, 11], [8, 9, 10], [6, 7, 9, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1715

theorem s_W5_rim_p_1717 : FcLB (evalCNF [[7, 8], [10, 11], [8, 9, 10], [6, 7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1716

theorem s_W5_rim_p_1718 : FcLB (evalCNF [[6, 14], [7, 8], [13, 14], [6, 7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_72

theorem s_W5_rim_p_1719 : FcLB (evalCNF [[8], [10], [6, 14], [13, 14], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_619

theorem s_W5_rim_p_1720 : FcLB (evalCNF [[7, 8], [10, 11], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1721 : FcLB (evalCNF [[6], [7, 8], [10, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1720

theorem s_W5_rim_p_1722 : FcLB (evalCNF [[6, 14], [7, 8], [10, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1721

theorem s_W5_rim_p_1723 : FcLB (evalCNF [[10, 11], [8, 9, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_418

theorem s_W5_rim_p_1724 : FcLB (evalCNF [[9, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1725 : FcLB (evalCNF [[10, 11], [7, 9, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1724

theorem s_W5_rim_p_1726 : FcLB (evalCNF [[7, 8], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1727 : FcLB (evalCNF [[7, 8], [8, 9, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1726

theorem s_W5_rim_p_1728 : FcLB (evalCNF [[7], [9, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_412

theorem s_W5_rim_p_1729 : FcLB (evalCNF [[8], [9, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1724

theorem s_W5_rim_p_1730 : FcLB (evalCNF [[7, 8], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1731 : FcLB (evalCNF [[10], [7, 8], [7, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1730

theorem s_W5_rim_p_1732 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1733 : FcLB (evalCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  have hn : isNormCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 false = [[8], [9, 11], [10, 11]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 true = [[10, 11], [8, 9, 10]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 false = [[7], [9, 10], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 10], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 true = [[10, 11], [7, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [7, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 false = [[7, 8], [7, 11], [8, 10], [10, 11]] := rfl
  have hn0_9 : isNormCNF [[7, 8], [7, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 true = [[7, 8], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 false = [[11], [7, 8], [8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [7, 8], [8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 true = [[7, 8], [7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 false = [[10], [7, 8], [7, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [7, 8], [7, 9]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 true = [[7, 8], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1729) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1729) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1729) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1729) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1729) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1729) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1729) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1729) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1728) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1728) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1728) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1728) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1728) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1728) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1732) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1732) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_227) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_227)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1731) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1727) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1731) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1727)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1731) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1727) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1731) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1727)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1734 : FcLB (evalCNF [[7, 8], [10, 11], [8, 9, 10], [6, 7, 9, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1733

theorem s_W5_rim_p_1735 : FcLB (evalCNF [[14], [7, 8], [10, 11], [8, 9, 10], [6, 7, 9, 11]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1734

theorem s_W5_rim_p_1736 : FcLB (evalCNF [[6, 14], [10, 11], [13, 14], [6, 7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_78

theorem s_W5_rim_p_1737 : FcLB (evalCNF [[13], [7, 8], [10, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1720

theorem s_W5_rim_p_1738 : FcLB (evalCNF [[7, 8], [10, 11], [13, 14], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1737

theorem s_W5_rim_p_1739 : FcLB (evalCNF [[7, 8], [10, 11], [8, 9, 10], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1733

theorem s_W5_rim_p_1740 : FcLB (evalCNF [[14], [7, 8], [10, 11], [8, 9, 10], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1739

theorem s_W5_rim_p_1741 : FcLB (evalCNF [[6, 14], [13, 14], [6, 7, 9, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_526

theorem s_W5_rim_p_1742 : FcLB (evalCNF [[6, 14], [7, 8], [13, 14], [6, 7, 9, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1741

theorem s_W5_rim_p_1743 : FcLB (evalCNF [[10], [6, 14], [7, 8], [13, 14], [6, 7, 9, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1742

theorem s_W5_rim_p_1744 : FcLB (evalCNF [[6, 14], [10, 11], [13, 14], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_617

theorem s_W5_rim_p_1745 : FcLB (evalCNF [[8], [6, 14], [10, 11], [13, 14], [6, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1744

theorem s_W5_rim_p_1746 : FcLB (evalCNF [[10], [6, 14], [13, 14], [6, 7, 9, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1741

theorem s_W5_rim_p_1747 : FcLB (evalCNF [[6, 14], [10, 11], [13, 14], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_623

theorem s_W5_rim_p_1748 : FcLB (evalCNF [[6], [13], [7, 8], [10, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1737

theorem s_W5_rim_p_1749 : FcLB (evalCNF [[6, 14], [13, 14], [6, 7, 9, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_612

end FcKernel.Certs
