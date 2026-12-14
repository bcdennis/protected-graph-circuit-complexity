import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c3
import FcKernel.Certs.COVER_M8_c4
import FcKernel.Certs.COVER_M8_c5

namespace FcKernel.Certs

theorem s_COVER_M8_1500 : FcLB (evalCNF [[0, 9], [5, 6], [6, 7], [0, 7, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1501 : FcLB (evalCNF [[4, 8], [5, 6], [6, 7], [4, 5, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1502 : FcLB (evalCNF [[4, 8], [6, 7], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1503 : FcLB (evalCNF [[0, 9], [6, 7], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1504 : FcLB (evalCNF [[4, 8], [6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1456

theorem s_COVER_M8_1505 : FcLB (evalCNF [[0], [4, 8], [6, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1504

theorem s_COVER_M8_1506 : FcLB (evalCNF [[7], [0, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_271

theorem s_COVER_M8_1507 : FcLB (evalCNF [[0, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1506

theorem s_COVER_M8_1508 : FcLB (evalCNF [[8], [0, 9], [6, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1507

theorem s_COVER_M8_1509 : FcLB (evalCNF [[8], [6, 7]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_264

theorem s_COVER_M8_1510 : FcLB (evalCNF [[0], [8], [6, 7]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1509

theorem s_COVER_M8_1511 : FcLB (evalCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1502 s_COVER_M8_1503 s_COVER_M8_1505 s_COVER_M8_1508 s_COVER_M8_1510

theorem s_COVER_M8_1512 : FcLB (evalCNF [[0, 9], [5, 6], [6, 7], [4, 5, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1513 : FcLB (evalCNF [[0, 9], [5, 6], [5, 9], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1514 : FcLB (evalCNF [[8], [0, 9], [5, 6], [5, 9], [6, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1513

theorem s_COVER_M8_1515 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1516 : FcLB (evalCNF [[0], [4, 5], [4, 8], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1515

theorem s_COVER_M8_1517 : FcLB (evalCNF [[0, 9], [4, 8], [4, 9], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1518 : FcLB (evalCNF [[6], [0, 9], [4, 8], [4, 9], [0, 7, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1517

theorem s_COVER_M8_1519 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1520 : FcLB (evalCNF [[4], [0, 7], [0, 9], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1519

theorem s_COVER_M8_1521 : FcLB (evalCNF [[4, 8], [5, 6], [6, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1522 : FcLB (evalCNF [[9], [4, 8], [5, 6], [6, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1521

theorem s_COVER_M8_1523 : FcLB (evalCNF [[0, 9], [5, 6], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1524 : FcLB (evalCNF [[0, 9], [4, 8], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1525 : FcLB (evalCNF [[0, 9], [5, 6]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_992

theorem s_COVER_M8_1526 : FcLB (evalCNF [[4], [0, 9], [5, 6]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1525

theorem s_COVER_M8_1527 : FcLB (evalCNF [[9], [4, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1455

theorem s_COVER_M8_1528 : FcLB (evalCNF [[0, 9], [4, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1527

theorem s_COVER_M8_1529 : FcLB (evalCNF [[5], [0, 9], [4, 8]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1528

theorem s_COVER_M8_1530 : FcLB (evalCNF [[4], [5], [0, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_272

theorem s_COVER_M8_1531 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1523 s_COVER_M8_1524 s_COVER_M8_1526 s_COVER_M8_1529 s_COVER_M8_1530

theorem s_COVER_M8_1532 : FcLB (evalCNF [[0, 8], [0, 9], [4, 8], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1533 : FcLB (evalCNF [[6], [0, 8], [0, 9], [4, 8], [4, 5, 9]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1532

theorem s_COVER_M8_1534 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]]) 9 :=
  have hn : isNormCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 0 false = [[9], [4, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 0 true = [[4, 8], [5, 6], [6, 7], [4, 5, 9]] := rfl
  have hr0_4 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 4 false = [[8], [0, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 4 true = [[0, 9], [5, 6], [6, 7], [0, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [5, 6], [6, 7], [0, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 5 false = [[6], [0, 9], [4, 8], [4, 9], [0, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 9], [4, 8], [4, 9], [0, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 5 true = [[0, 9], [4, 8], [6, 7], [0, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 6 false = [[5], [7], [0, 9], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 6 true = [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 7 false = [[6], [0, 8], [0, 9], [4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 8], [0, 9], [4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 7 true = [[0, 9], [4, 8], [5, 6], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [4, 8], [5, 6], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 8 false = [[4], [0, 7], [0, 9], [5, 6], [6, 7]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 7], [0, 9], [5, 6], [6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 8 true = [[0, 9], [5, 6], [6, 7], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [5, 6], [6, 7], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 9 false = [[0], [4, 5], [4, 8], [5, 6], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [4, 5], [4, 8], [5, 6], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 9 true = [[4, 8], [5, 6], [6, 7], [0, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[4, 8], [5, 6], [6, 7], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1499) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1518) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1499) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1511) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1518) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1518) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1511) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1511)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1520) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1520) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1533) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1531) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1499) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1520) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1499) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1499) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1499)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1520) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1520) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1535 : FcLB (evalCNF [[0, 9], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1534 s_COVER_M8_1424

theorem s_COVER_M8_1536 : FcLB (evalCNF [[5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1535

theorem s_COVER_M8_1537 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1538 : FcLB (evalCNF [[0], [1, 2], [2, 3], [3, 4]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1537

theorem s_COVER_M8_1539 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1540 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1538 s_COVER_M8_1539

theorem s_COVER_M8_1541 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1540

theorem s_COVER_M8_1542 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1543 : FcLB (evalCNF [[6], [2, 3], [3, 4], [4, 5]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1542

theorem s_COVER_M8_1544 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1545 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1543 s_COVER_M8_1544

theorem s_COVER_M8_1546 : FcLB (evalCNF [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1545

theorem s_COVER_M8_1547 : FcLB (evalCNF [[4], [0, 1], [1, 2], [2, 3]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_404

theorem s_COVER_M8_1548 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1549 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1547 s_COVER_M8_1548

theorem s_COVER_M8_1550 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1549

theorem s_COVER_M8_1551 : FcLB (evalCNF [[7], [0, 1], [1, 2], [2, 3]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_378

theorem s_COVER_M8_1552 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1553 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [6, 7]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1551 s_COVER_M8_1552

theorem s_COVER_M8_1554 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1553

theorem s_COVER_M8_1555 : FcLB (evalCNF [[6], [0, 1], [0, 7], [1, 2]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1348

theorem s_COVER_M8_1556 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1557 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [5, 6], [6, 7]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1555 s_COVER_M8_1556

theorem s_COVER_M8_1558 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1557

theorem s_COVER_M8_1559 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1560 : FcLB (evalCNF [[3], [0, 1], [0, 7], [1, 2]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1559

theorem s_COVER_M8_1561 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1562 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1560 s_COVER_M8_1561

theorem s_COVER_M8_1563 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1562

theorem s_COVER_M8_1564 : FcLB (evalCNF [[0, 1], [0, 7], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1565 : FcLB (evalCNF [[5], [0, 1], [0, 7], [6, 7]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1564

theorem s_COVER_M8_1566 : FcLB (evalCNF [[0, 1], [0, 7], [5, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1567 : FcLB (evalCNF [[0, 1], [0, 7], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1565 s_COVER_M8_1566

theorem s_COVER_M8_1568 : FcLB (evalCNF [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1567

theorem s_COVER_M8_1569 : FcLB (evalCNF [[5], [1, 2], [2, 3], [3, 4]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1405

theorem s_COVER_M8_1570 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1571 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1569 s_COVER_M8_1570

theorem s_COVER_M8_1572 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1571

theorem s_COVER_M8_1573 : FcLB (evalCNF [[4], [0, 1], [0, 7], [1, 2], [2, 3]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1561

theorem s_COVER_M8_1574 : FcLB (evalCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1573

theorem s_COVER_M8_1575 : FcLB (evalCNF [[5], [0, 1], [1, 2], [2, 3], [3, 4]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1539

theorem s_COVER_M8_1576 : FcLB (evalCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1575

theorem s_COVER_M8_1577 : FcLB (evalCNF [[0, 7], [4, 5], [5, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1578 : FcLB (evalCNF [[1], [0, 7], [4, 5], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1577

theorem s_COVER_M8_1579 : FcLB (evalCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1578

theorem s_COVER_M8_1580 : FcLB (evalCNF [[4], [0, 1], [0, 7], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1566

theorem s_COVER_M8_1581 : FcLB (evalCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1580

theorem s_COVER_M8_1582 : FcLB (evalCNF [[5], [0, 1], [0, 7], [1, 2], [6, 7]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1556

theorem s_COVER_M8_1583 : FcLB (evalCNF [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1582

theorem s_COVER_M8_1584 : FcLB (evalCNF [[3, 4], [4, 5], [5, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1585 : FcLB (evalCNF [[2], [3, 4], [4, 5], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1584

theorem s_COVER_M8_1586 : FcLB (evalCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1585

theorem s_COVER_M8_1587 : FcLB (evalCNF [[6], [1, 2], [2, 3], [3, 4], [4, 5]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1570

theorem s_COVER_M8_1588 : FcLB (evalCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1587

theorem s_COVER_M8_1589 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 false = [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 true = [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 false = [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 true = [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 false = [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 true = [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 false = [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 true = [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 false = [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 true = [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 false = [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 false = [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 false = [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 true = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1579 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1576 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1588 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1588 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1576 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1588 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1588 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1588 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1588 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1590 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1589

theorem s_COVER_M8_1591 : FcLB (evalCNF [[0, 9], [4, 8], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1592 : FcLB (evalCNF [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1517 s_COVER_M8_1591

theorem s_COVER_M8_1593 : FcLB (evalCNF [[0, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_147

theorem s_COVER_M8_1594 : FcLB (evalCNF [[8], [0, 9], [6, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1593

theorem s_COVER_M8_1595 : FcLB (evalCNF [[4, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1409

theorem s_COVER_M8_1596 : FcLB (evalCNF [[7], [4, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1595

theorem s_COVER_M8_1597 : FcLB (evalCNF [[4, 8], [6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1596

theorem s_COVER_M8_1598 : FcLB (evalCNF [[0], [4, 8], [6, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1597

theorem s_COVER_M8_1599 : FcLB (evalCNF [[0], [8], [6, 7]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_265

theorem s_COVER_M8_1600 : FcLB (evalCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1503 s_COVER_M8_1502 s_COVER_M8_1594 s_COVER_M8_1598 s_COVER_M8_1599

theorem s_COVER_M8_1601 : FcLB (evalCNF [[6], [0, 9], [4, 8], [4, 9], [0, 7, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1497

theorem s_COVER_M8_1602 : FcLB (evalCNF [[4, 8], [5, 6], [6, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1603 : FcLB (evalCNF [[9], [4, 8], [5, 6], [6, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1602

theorem s_COVER_M8_1604 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1605 : FcLB (evalCNF [[4], [0, 7], [0, 9], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1604

theorem s_COVER_M8_1606 : FcLB (evalCNF [[4, 8], [5, 6], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1607 : FcLB (evalCNF [[0, 9], [4, 8], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1608 : FcLB (evalCNF [[4], [5, 6]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_991

theorem s_COVER_M8_1609 : FcLB (evalCNF [[4, 8], [5, 6]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1608

theorem s_COVER_M8_1610 : FcLB (evalCNF [[9], [4, 8], [5, 6]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1609

theorem s_COVER_M8_1611 : FcLB (evalCNF [[4], [0, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_59

theorem s_COVER_M8_1612 : FcLB (evalCNF [[0, 9], [4, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1611

theorem s_COVER_M8_1613 : FcLB (evalCNF [[5], [0, 9], [4, 8]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1612

theorem s_COVER_M8_1614 : FcLB (evalCNF [[5], [4, 8]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1595

theorem s_COVER_M8_1615 : FcLB (evalCNF [[5], [9], [4, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1614

theorem s_COVER_M8_1616 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1606 s_COVER_M8_1607 s_COVER_M8_1610 s_COVER_M8_1613 s_COVER_M8_1615

theorem s_COVER_M8_1617 : FcLB (evalCNF [[0, 8], [0, 9], [4, 8], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1618 : FcLB (evalCNF [[6], [0, 8], [0, 9], [4, 8], [4, 5, 9]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1617

theorem s_COVER_M8_1619 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]]) 9 :=
  have hn : isNormCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 0 false = [[9], [4, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_0 : isNormCNF [[9], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 0 true = [[4, 8], [5, 6], [6, 7], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[4, 8], [5, 6], [6, 7], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 4 false = [[8], [0, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 4 true = [[0, 9], [5, 6], [6, 7], [0, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [5, 6], [6, 7], [0, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 5 false = [[6], [0, 9], [4, 8], [4, 9], [0, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 9], [4, 8], [4, 9], [0, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 5 true = [[0, 9], [4, 8], [6, 7], [0, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 6 false = [[5], [7], [0, 9], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 6 true = [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 7 false = [[6], [0, 8], [0, 9], [4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 8], [0, 9], [4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 7 true = [[0, 9], [4, 8], [5, 6], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [4, 8], [5, 6], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 8 false = [[4], [0, 7], [0, 9], [5, 6], [6, 7]] := rfl
  have hr1_8 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 8 true = [[0, 9], [5, 6], [6, 7], [4, 5, 9]] := rfl
  have hr0_9 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 9 false = [[0], [4, 5], [4, 8], [5, 6], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [4, 5], [4, 8], [5, 6], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 9 true = [[4, 8], [5, 6], [6, 7], [0, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[4, 8], [5, 6], [6, 7], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1603) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1603) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1603) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1592) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1603) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1603) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1592) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1601) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1592) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1600) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1601) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1601) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1600) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1618) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1616) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1592) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1592)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1592) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1592)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1620 : FcLB (evalCNF [[4, 8], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1619 s_COVER_M8_1462

theorem s_COVER_M8_1621 : FcLB (evalCNF [[2], [4, 8], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1620

theorem s_COVER_M8_1622 : FcLB (evalCNF [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1385 s_COVER_M8_1483

theorem s_COVER_M8_1623 : FcLB (evalCNF [[2, 3], [4, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1414

theorem s_COVER_M8_1624 : FcLB (evalCNF [[8], [2, 3], [4, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1623

theorem s_COVER_M8_1625 : FcLB (evalCNF [[3], [0, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_379

theorem s_COVER_M8_1626 : FcLB (evalCNF [[0, 8], [2, 3]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1625

theorem s_COVER_M8_1627 : FcLB (evalCNF [[4], [0, 8], [2, 3]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1626

theorem s_COVER_M8_1628 : FcLB (evalCNF [[4], [8], [2, 3]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1484

theorem s_COVER_M8_1629 : FcLB (evalCNF [[0, 8], [2, 3], [4, 9], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1371 s_COVER_M8_1370 s_COVER_M8_1624 s_COVER_M8_1627 s_COVER_M8_1628

theorem s_COVER_M8_1630 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [3, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1631 : FcLB (evalCNF [[9], [0, 8], [1, 2], [2, 3], [3, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1630

theorem s_COVER_M8_1632 : FcLB (evalCNF [[0, 8], [1, 2]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_408

theorem s_COVER_M8_1633 : FcLB (evalCNF [[9], [0, 8], [1, 2]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1632

theorem s_COVER_M8_1634 : FcLB (evalCNF [[0], [4, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1413

theorem s_COVER_M8_1635 : FcLB (evalCNF [[0, 8], [4, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1634

theorem s_COVER_M8_1636 : FcLB (evalCNF [[1], [0, 8], [4, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1635

theorem s_COVER_M8_1637 : FcLB (evalCNF [[1], [9], [0, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_380

theorem s_COVER_M8_1638 : FcLB (evalCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1019 s_COVER_M8_1465 s_COVER_M8_1633 s_COVER_M8_1636 s_COVER_M8_1637

theorem s_COVER_M8_1639 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  have hn : isNormCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 0 false = [[8], [1, 2], [1, 9], [2, 3], [4, 9]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 2], [1, 9], [2, 3], [4, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 0 true = [[1, 2], [2, 3], [4, 9], [3, 4, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [4, 9], [3, 4, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 1 false = [[2], [0, 8], [0, 9], [4, 9], [3, 4, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 8], [0, 9], [4, 9], [3, 4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 1 true = [[0, 8], [2, 3], [4, 9], [3, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 3], [4, 9], [3, 4, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 2 false = [[1], [3], [0, 8], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 2 true = [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 3 false = [[2], [0, 8], [4, 8], [4, 9], [0, 1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 8], [4, 8], [4, 9], [0, 1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 3 true = [[0, 8], [1, 2], [4, 9], [0, 1, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 4 false = [[9], [0, 8], [1, 2], [2, 3], [3, 8]] := rfl
  have hn0_4 : isNormCNF [[9], [0, 8], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 4 true = [[0, 8], [1, 2], [2, 3], [0, 1, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [1, 2], [2, 3], [0, 1, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 8 false = [[0], [1, 2], [2, 3], [3, 4], [4, 9]] := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 8 true = [[1, 2], [2, 3], [4, 9], [0, 1, 9]] := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 9 false = [[4], [0, 1], [0, 8], [1, 2], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[4], [0, 1], [0, 8], [1, 2], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 9 true = [[0, 8], [1, 2], [2, 3], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [1, 2], [2, 3], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1622) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1492) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1622) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1629) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1492) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1492) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1629) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1629)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1631) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1631) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1479) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1638) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1622) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1622) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1622) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1622)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1631) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1631) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1640 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 false = [[1], [8], [2, 3]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 3]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 true = [[1, 2], [2, 3], [3, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 false = [[0], [2], [3, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 true = [[0, 8], [2, 3], [3, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 3], [3, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 false = [[1], [3], [0, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 true = [[0, 1], [0, 8], [3, 8]] := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 false = [[2], [8], [0, 1]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [0, 1]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 true = [[0, 1], [0, 8], [1, 2]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 8], [1, 2]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 false = [[0], [3], [1, 2]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [1, 2]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 true = [[0, 1], [1, 2], [2, 3]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_936 rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_935)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_939 rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_491 rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_444)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_492 rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_939 rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_936 rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_935)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_492 rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_939 rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_405)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_939 rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_405)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_492 rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1641 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1640

theorem s_COVER_M8_1642 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1641

theorem s_COVER_M8_1643 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1639 s_COVER_M8_1642

theorem s_COVER_M8_1644 : FcLB (evalCNF [[6], [0, 8], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1643

theorem s_COVER_M8_1645 : FcLB (evalCNF [[2], [0, 9], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1535

theorem s_COVER_M8_1646 : FcLB (evalCNF [[4, 5], [5, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1647 : FcLB (evalCNF [[0], [4, 5], [5, 6], [6, 7]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1646

theorem s_COVER_M8_1648 : FcLB (evalCNF [[0, 7], [4, 5], [5, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1649 : FcLB (evalCNF [[0, 1], [0, 7], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1647 s_COVER_M8_1648

theorem s_COVER_M8_1650 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1649

theorem s_COVER_M8_1651 : FcLB (evalCNF [[3, 4], [4, 5], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1652 : FcLB (evalCNF [[2], [3, 4], [4, 5], [5, 6]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1651

theorem s_COVER_M8_1653 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1654 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1652 s_COVER_M8_1653

theorem s_COVER_M8_1655 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1654

theorem s_COVER_M8_1656 : FcLB (evalCNF [[4], [0, 7], [5, 6], [6, 7]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_257

theorem s_COVER_M8_1657 : FcLB (evalCNF [[0, 7], [3, 4], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1656 s_COVER_M8_1577

theorem s_COVER_M8_1658 : FcLB (evalCNF [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1657

theorem s_COVER_M8_1659 : FcLB (evalCNF [[1], [0, 7], [5, 6], [6, 7]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_988

theorem s_COVER_M8_1660 : FcLB (evalCNF [[0, 1], [0, 7], [5, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1661 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [5, 6], [6, 7]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1659 s_COVER_M8_1660

theorem s_COVER_M8_1662 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1661

theorem s_COVER_M8_1663 : FcLB (evalCNF [[0, 1], [0, 7], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1664 : FcLB (evalCNF [[2], [0, 1], [0, 7], [6, 7]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1663

theorem s_COVER_M8_1665 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1666 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [6, 7]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1664 s_COVER_M8_1665

theorem s_COVER_M8_1667 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1666

theorem s_COVER_M8_1668 : FcLB (evalCNF [[3], [4, 5], [5, 6], [6, 7]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1449

theorem s_COVER_M8_1669 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1668 s_COVER_M8_1584

theorem s_COVER_M8_1670 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1669

theorem s_COVER_M8_1671 : FcLB (evalCNF [[3], [0, 7], [4, 5], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1648

theorem s_COVER_M8_1672 : FcLB (evalCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1671

theorem s_COVER_M8_1673 : FcLB (evalCNF [[7], [0, 1], [1, 2], [2, 3], [3, 4]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1548

theorem s_COVER_M8_1674 : FcLB (evalCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1673

theorem s_COVER_M8_1675 : FcLB (evalCNF [[3], [0, 1], [0, 7], [1, 2], [6, 7]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1665

theorem s_COVER_M8_1676 : FcLB (evalCNF [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1675

theorem s_COVER_M8_1677 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 false = [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 true = [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 false = [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 true = [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 false = [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 true = [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 false = [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 true = [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 false = [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 true = [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 false = [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 false = [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 false = [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 true = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1672 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1674 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1588 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1672 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1588 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1588 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1588 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1678 : FcLB (evalCNF [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1677

theorem s_COVER_M8_1679 : FcLB (evalCNF [[6], [1, 2], [2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1494

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_1680 : FcLB (evalCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 14 :=
  have hn : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 0 false = [[1, 2], [1, 9], [2, 3], [5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 0 true = [[1, 2], [2, 3], [5, 6], [6, 7], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 1 false = [[2], [0, 9], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 9], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 1 true = [[2, 3], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 2 false = [[1], [3], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 2 true = [[5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 3 false = [[2], [4, 8], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4, 8], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 3 true = [[1, 2], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 4 false = [[1, 2], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_4 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 4 true = [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 5 false = [[6], [1, 2], [2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hr1_5 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 5 true = [[1, 2], [2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hr0_6 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 6 false = [[5], [7], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 6 true = [[1, 2], [2, 3], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 3], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 7 false = [[6], [0, 8], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 8], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 7 true = [[1, 2], [2, 3], [5, 6], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [2, 3], [5, 6], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 8 false = [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 8 true = [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 9 false = [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 9 true = [[1, 2], [2, 3], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1645) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km3 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1536)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1426) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1426)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1429) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1429)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km3 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1645) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1645) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1464) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1464)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1426) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1426)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1645) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1464)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1429) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1429)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1645) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1495) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1464) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1495)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1441) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1645) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1645) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1464) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1464)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1645) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1464)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1426) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1426)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km4 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1536)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1429) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1429)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1495) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1495) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1536) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1495)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1441) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1441)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km3 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1536) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1536) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1536)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1536)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1426)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1429) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1429)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1426) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1426)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1426) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1426)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1426) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1426)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1426)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1429) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1429)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km3 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_486)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_486)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1429) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1429)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1429) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1429)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1429) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1429)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1429) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1429)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1441) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1441)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km3 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1495) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1495) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1495)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km4 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1495)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1441) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1441)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1441)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1590)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1681 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1186

theorem s_COVER_M8_1682 : FcLB (evalCNF [[0, 8], [1, 2], [0, 1, 9], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1681

theorem s_COVER_M8_1683 : FcLB (evalCNF [[0, 8], [1, 2], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1682

theorem s_COVER_M8_1684 : FcLB (evalCNF [[1, 2], [5, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1685 : FcLB (evalCNF [[1], [5, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_268

theorem s_COVER_M8_1686 : FcLB (evalCNF [[1, 2], [5, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1685

theorem s_COVER_M8_1687 : FcLB (evalCNF [[0], [1, 2], [5, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1686

theorem s_COVER_M8_1688 : FcLB (evalCNF [[1], [0, 8]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_937

theorem s_COVER_M8_1689 : FcLB (evalCNF [[0, 8], [1, 2]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1688

theorem s_COVER_M8_1690 : FcLB (evalCNF [[9], [0, 8], [1, 2]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1689

theorem s_COVER_M8_1691 : FcLB (evalCNF [[0], [9], [1, 2]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1393

theorem s_COVER_M8_1692 : FcLB (evalCNF [[0, 8], [1, 2], [5, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1684 s_COVER_M8_1467 s_COVER_M8_1687 s_COVER_M8_1690 s_COVER_M8_1691

theorem s_COVER_M8_1693 : FcLB (evalCNF [[6], [0, 8], [1, 2], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1692

theorem s_COVER_M8_1694 : FcLB (evalCNF [[0, 8], [1, 2], [5, 6], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1692

theorem s_COVER_M8_1695 : FcLB (evalCNF [[0, 8], [1, 2], [5, 6], [5, 9], [6, 11], [0, 1, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1693 s_COVER_M8_1694

theorem s_COVER_M8_1696 : FcLB (evalCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1695

theorem s_COVER_M8_1697 : FcLB (evalCNF [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1478 s_COVER_M8_1392

theorem s_COVER_M8_1698 : FcLB (evalCNF [[1, 2], [4, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1399

theorem s_COVER_M8_1699 : FcLB (evalCNF [[0], [1, 2], [4, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1698

theorem s_COVER_M8_1700 : FcLB (evalCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1468 s_COVER_M8_1467 s_COVER_M8_1699 s_COVER_M8_1690 s_COVER_M8_1691

theorem s_COVER_M8_1701 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1702 : FcLB (evalCNF [[4], [0, 1], [0, 8], [1, 2], [2, 3]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1701

theorem s_COVER_M8_1703 : FcLB (evalCNF [[0, 8], [2, 3], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1704 : FcLB (evalCNF [[0, 8], [2, 3]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_385

theorem s_COVER_M8_1705 : FcLB (evalCNF [[4], [0, 8], [2, 3]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1704

theorem s_COVER_M8_1706 : FcLB (evalCNF [[8], [4, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1374

theorem s_COVER_M8_1707 : FcLB (evalCNF [[0, 8], [4, 9]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1706

theorem s_COVER_M8_1708 : FcLB (evalCNF [[3], [0, 8], [4, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1707

theorem s_COVER_M8_1709 : FcLB (evalCNF [[3], [4], [0, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_938

theorem s_COVER_M8_1710 : FcLB (evalCNF [[0, 8], [2, 3], [4, 9], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1703 s_COVER_M8_1366 s_COVER_M8_1705 s_COVER_M8_1708 s_COVER_M8_1709

theorem s_COVER_M8_1711 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  have hn : isNormCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 0 false = [[8], [1, 2], [1, 9], [2, 3], [4, 9]] := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 0 true = [[1, 2], [2, 3], [4, 9], [3, 4, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 1 false = [[2], [0, 8], [0, 9], [4, 9], [3, 4, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 8], [0, 9], [4, 9], [3, 4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 1 true = [[0, 8], [2, 3], [4, 9], [3, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 3], [4, 9], [3, 4, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 2 false = [[1], [3], [0, 8], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 2 true = [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 3 false = [[2], [0, 8], [4, 8], [4, 9], [0, 1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 8], [4, 8], [4, 9], [0, 1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 3 true = [[0, 8], [1, 2], [4, 9], [0, 1, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 4 false = [[9], [0, 8], [1, 2], [2, 3], [3, 8]] := rfl
  have hn0_4 : isNormCNF [[9], [0, 8], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 4 true = [[0, 8], [1, 2], [2, 3], [0, 1, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [1, 2], [2, 3], [0, 1, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 8 false = [[0], [1, 2], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 2], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 8 true = [[1, 2], [2, 3], [4, 9], [0, 1, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [2, 3], [4, 9], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 9 false = [[4], [0, 1], [0, 8], [1, 2], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[4], [0, 1], [0, 8], [1, 2], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 9 true = [[0, 8], [1, 2], [2, 3], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [1, 2], [2, 3], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1386) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1697) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1710) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1697)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1403) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1700) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1403) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1702) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1702) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1403) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1700) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1697) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1697)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1697) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1697)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1697) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1697)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1702) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1697) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1697)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1702) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1702) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1712 : FcLB (evalCNF [[0, 8], [4, 8], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1713 : FcLB (evalCNF [[1], [0, 8], [4, 8], [4, 9]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1712

theorem s_COVER_M8_1714 : FcLB (evalCNF [[0, 8], [1, 2], [4, 8], [4, 9], [0, 1, 9]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1713 s_COVER_M8_1402

theorem s_COVER_M8_1715 : FcLB (evalCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1714 s_COVER_M8_1401

theorem s_COVER_M8_1716 : FcLB (evalCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1711 s_COVER_M8_1715

theorem s_COVER_M8_1717 : FcLB (evalCNF [[0, 8], [1, 2], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1716

theorem s_COVER_M8_1718 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 false = [[2], [9], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 true = [[2, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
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
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 false = [[1], [5], [2, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 true = [[1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 false = [[2], [6], [1, 9], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [1, 9], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 true = [[1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_643 rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_643 rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_630)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1719 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [5, 9], [6, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1718

theorem s_COVER_M8_1720 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1719

theorem s_COVER_M8_1721 : FcLB (evalCNF [[1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1720

theorem s_COVER_M8_1722 : FcLB (evalCNF [[3, 11], [5, 6], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1723 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1724 : FcLB (evalCNF [[4, 5], [5, 6], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1725 : FcLB (evalCNF [[3, 4], [3, 11], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1726 : FcLB (evalCNF [[3, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_48

theorem s_COVER_M8_1727 : FcLB (evalCNF [[4], [3, 11]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1726

theorem s_COVER_M8_1728 : FcLB (evalCNF [[4], [6], [3, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1727

theorem s_COVER_M8_1729 : FcLB (evalCNF [[3, 4]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_48

theorem s_COVER_M8_1730 : FcLB (evalCNF [[11], [3, 4]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1729

theorem s_COVER_M8_1731 : FcLB (evalCNF [[5], [11], [3, 4]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1730

theorem s_COVER_M8_1732 : FcLB (evalCNF [[11], [5, 6]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1067

theorem s_COVER_M8_1733 : FcLB (evalCNF [[4], [11], [5, 6]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1732

theorem s_COVER_M8_1734 : FcLB (evalCNF [[3], [5], [6, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_717

theorem s_COVER_M8_1735 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  have hn : isNormCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 false = [[4], [11], [5, 6]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 true = [[4, 5], [5, 6], [6, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 false = [[3], [5], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 true = [[3, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 false = [[4], [6], [3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 true = [[3, 4], [3, 11], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 4], [3, 11], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 false = [[5], [11], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 true = [[3, 4], [3, 11], [4, 5]] := rfl
  have hr0_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 false = [[3], [6], [4, 5]] := rfl
  have hn0_11 : isNormCNF [[3], [6], [4, 5]] = true := rfl
  have hr1_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 true = [[3, 4], [4, 5], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1733 rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1724)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1733 rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1724)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1731 rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1733 rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1724)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1728 rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1731 rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1734 rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1722)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1731 rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1728 rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1725)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1731 rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1723)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1736 : FcLB (evalCNF [[3, 4], [4, 5], [5, 6], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1735

theorem s_COVER_M8_1737 : FcLB (evalCNF [[3, 4], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1736

theorem s_COVER_M8_1738 : FcLB (evalCNF [[5, 6], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1737

theorem s_COVER_M8_1739 : FcLB (evalCNF [[1, 2], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1738

theorem s_COVER_M8_1740 : FcLB (evalCNF [[0, 8], [4, 8], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1741 : FcLB (evalCNF [[0, 8], [4, 8], [4, 5, 9]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1740

theorem s_COVER_M8_1742 : FcLB (evalCNF [[0, 8], [4, 8], [0, 1, 9], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1532 s_COVER_M8_1741

theorem s_COVER_M8_1743 : FcLB (evalCNF [[6], [0, 8], [4, 8], [0, 1, 9], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1742

theorem s_COVER_M8_1744 : FcLB (evalCNF [[0, 8], [0, 9], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1745 : FcLB (evalCNF [[0, 8], [4, 8], [0, 1, 9]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1744

theorem s_COVER_M8_1746 : FcLB (evalCNF [[0, 8], [4, 8], [0, 1, 9], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1402 s_COVER_M8_1745

theorem s_COVER_M8_1747 : FcLB (evalCNF [[0, 8], [4, 8], [5, 6], [0, 1, 9], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1746

theorem s_COVER_M8_1748 : FcLB (evalCNF [[0, 8], [4, 8], [5, 6], [6, 11], [0, 1, 9], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1743 s_COVER_M8_1747

theorem s_COVER_M8_1749 : FcLB (evalCNF [[0, 8], [5, 6], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1748

end FcKernel.Certs
