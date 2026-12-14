import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_rim_p_c0
import FcKernel.Certs.Grid3x3_rim_p_c1
import FcKernel.Certs.Grid3x3_rim_p_c2
import FcKernel.Certs.Grid3x3_rim_p_c3
import FcKernel.Certs.Grid3x3_rim_p_c4
import FcKernel.Certs.Grid3x3_rim_p_c5

namespace FcKernel.Certs

theorem s_Grid3x3_rim_p_1500 : FcLB (evalCNF [[0], [13, 14], [17, 19], [6, 14, 18], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1499

theorem s_Grid3x3_rim_p_1501 : FcLB (evalCNF [[17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_238

theorem s_Grid3x3_rim_p_1502 : FcLB (evalCNF [[0, 9], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_646

theorem s_Grid3x3_rim_p_1503 : FcLB (evalCNF [[0, 9], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_215

theorem s_Grid3x3_rim_p_1504 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18], [11, 13, 16]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_528 s_Grid3x3_rim_p_903

theorem s_Grid3x3_rim_p_1505 : FcLB (evalCNF [[16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1504

theorem s_Grid3x3_rim_p_1506 : FcLB (evalCNF [[0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 16]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1505

theorem s_Grid3x3_rim_p_1507 : FcLB (evalCNF [[17], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1506

theorem s_Grid3x3_rim_p_1508 : FcLB (evalCNF [[19], [0, 9], [6, 14, 18], [9, 13, 14], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1485

theorem s_Grid3x3_rim_p_1509 : FcLB (evalCNF [[14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_654

theorem s_Grid3x3_rim_p_1510 : FcLB (evalCNF [[17, 19], [6, 14, 18], [11, 13, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1509

theorem s_Grid3x3_rim_p_1511 : FcLB (evalCNF [[9], [17, 19], [6, 14, 18], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1510

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_1512 : FcLB (evalCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 0 false = [[9], [17, 19], [6, 14, 18], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_0 : isNormCNF [[9], [17, 19], [6, 14, 18], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 0 true = [[17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hr0_6 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 6 false = [[0, 9], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[0, 9], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 6 true = [[0, 9], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 9 false = [[0], [13, 14], [17, 19], [6, 14, 18], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[0], [13, 14], [17, 19], [6, 14, 18], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 9 true = [[17, 19], [6, 14, 18], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[17, 19], [6, 14, 18], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 11 false = [[0, 9], [13, 16], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[0, 9], [13, 16], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 11 true = [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 13 false = [[0, 9], [9, 14], [11, 16], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[0, 9], [9, 14], [11, 16], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 13 true = [[0, 9], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 14 false = [[0, 9], [6, 18], [9, 13], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[0, 9], [6, 18], [9, 13], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 14 true = [[0, 9], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[0, 9], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 16 false = [[0, 9], [11, 13], [17, 19], [18, 19], [6, 14, 18], [9, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[0, 9], [11, 13], [17, 19], [18, 19], [6, 14, 18], [9, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 16 true = [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 17 false = [[19], [0, 9], [6, 14, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [0, 9], [6, 14, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr1_17 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 17 true = [[0, 9], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[0, 9], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 18 false = [[0, 9], [6, 14], [16, 19], [17, 19], [9, 13, 14], [11, 13, 16]] := rfl
  have hn0_18 : isNormCNF [[0, 9], [6, 14], [16, 19], [17, 19], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 18 true = [[0, 9], [17, 19], [9, 13, 14], [11, 13, 16]] := rfl
  have hn1_18 : isNormCNF [[0, 9], [17, 19], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr0_19 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 19 false = [[17], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr1_19 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 19 true = [[0, 9], [6, 14, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn1_19 : isNormCNF [[0, 9], [6, 14, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  cnf_first_gate (vs := [0, 6, 9, 11, 13, 14, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km6 hn hn0_0 hr0_0 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1495 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1500) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn1_19 hr0_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1511) (fg_km1_d2 hn hn0_19 hr1_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501) (fg_km1_d2 hn hn1_19 hr1_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1501)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_377) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_377) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1502) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1502)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_377) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_377) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_377) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1502) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_377) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1502)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1508) (fg_km2_d2 hn hn0_6 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503) (fg_km2_d2 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1508) (fg_km2_d2 hn hn1_6 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_377) (fg_km2_d2 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_377) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_377) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1502) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1502)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1500) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1500) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1500) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1450) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1500) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1508) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1508) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1500) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1500) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1500) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1507) (fg_km5 hn hn1_19 hr1_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1495 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1500)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1450) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1508) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1507) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1459)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1450) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1508) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1508) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1450) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1507) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1450) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1507) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1450)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1508) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1507) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1489)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1508) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1508) (fg_km6 hn hn0_17 hr0_17 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1475 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1507) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503) (fg_km1_d1 hn hr1_17 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1503)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1507) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1488)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_1513 : FcLB (evalCNF [[0, 9], [12, 17], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1512

theorem s_Grid3x3_rim_p_1514 : FcLB (evalCNF [[0, 9], [10, 12], [12, 17], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 16 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1487 s_Grid3x3_rim_p_1513

theorem s_Grid3x3_rim_p_1515 : FcLB (evalCNF [[0, 9], [10, 12], [12, 17], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [7, 16, 18, 19]]) 17 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1514

theorem s_Grid3x3_rim_p_1516 : FcLB (evalCNF [[0, 9], [10, 12], [12, 17], [6, 14, 18], [8, 17, 19], [9, 13, 14], [11, 13, 16], [7, 16, 18, 19]]) 18 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1515

theorem s_Grid3x3_rim_p_1517 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1518 : FcLB (evalCNF [[15], [13, 14], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1517

theorem s_Grid3x3_rim_p_1519 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [16, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1518 s_Grid3x3_rim_p_90

theorem s_Grid3x3_rim_p_1520 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1519

theorem s_Grid3x3_rim_p_1521 : FcLB (evalCNF [[10, 12], [13, 14], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1520

theorem s_Grid3x3_rim_p_1522 : FcLB (evalCNF [[12, 15], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1518 s_Grid3x3_rim_p_90

theorem s_Grid3x3_rim_p_1523 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1522

theorem s_Grid3x3_rim_p_1524 : FcLB (evalCNF [[8, 17], [13, 14], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1523

theorem s_Grid3x3_rim_p_1525 : FcLB (evalCNF [[12], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_90

theorem s_Grid3x3_rim_p_1526 : FcLB (evalCNF [[10, 12], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1525

theorem s_Grid3x3_rim_p_1527 : FcLB (evalCNF [[17], [10, 12], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1526

theorem s_Grid3x3_rim_p_1528 : FcLB (evalCNF [[17], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_90

theorem s_Grid3x3_rim_p_1529 : FcLB (evalCNF [[8, 17], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1528

theorem s_Grid3x3_rim_p_1530 : FcLB (evalCNF [[12], [8, 17], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1529

theorem s_Grid3x3_rim_p_1531 : FcLB (evalCNF [[12], [17], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1525

theorem s_Grid3x3_rim_p_1532 : FcLB (evalCNF [[8, 17], [10, 12], [13, 14], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1521 s_Grid3x3_rim_p_1524 s_Grid3x3_rim_p_1527 s_Grid3x3_rim_p_1530 s_Grid3x3_rim_p_1531

theorem s_Grid3x3_rim_p_1533 : FcLB (evalCNF [[8, 17], [10, 12], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1303

theorem s_Grid3x3_rim_p_1534 : FcLB (evalCNF [[8, 17], [10, 12], [14, 18], [16, 18], [9, 13, 14], [12, 15, 17], [13, 15, 16]]) 13 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1532 s_Grid3x3_rim_p_1533

theorem s_Grid3x3_rim_p_1535 : FcLB (evalCNF [[0, 9], [8, 17], [10, 12], [14, 18], [16, 18], [9, 13, 14], [12, 15, 17], [13, 15, 16]]) 14 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1534

theorem s_Grid3x3_rim_p_1536 : FcLB (evalCNF [[12], [13, 15]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_167

theorem s_Grid3x3_rim_p_1537 : FcLB (evalCNF [[10, 12], [13, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1536

theorem s_Grid3x3_rim_p_1538 : FcLB (evalCNF [[17], [10, 12], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1537

theorem s_Grid3x3_rim_p_1539 : FcLB (evalCNF [[8, 17], [10, 12], [13, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1073 s_Grid3x3_rim_p_1159 s_Grid3x3_rim_p_1538 s_Grid3x3_rim_p_1166 s_Grid3x3_rim_p_1168

theorem s_Grid3x3_rim_p_1540 : FcLB (evalCNF [[9], [8, 17], [10, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1539

theorem s_Grid3x3_rim_p_1541 : FcLB (evalCNF [[8, 17], [9, 13], [10, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1539

theorem s_Grid3x3_rim_p_1542 : FcLB (evalCNF [[0, 9], [8, 17], [9, 13], [10, 12], [13, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1540 s_Grid3x3_rim_p_1541

theorem s_Grid3x3_rim_p_1543 : FcLB (evalCNF [[0, 9], [8, 17], [10, 12], [13, 15], [9, 13, 14], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1542

theorem s_Grid3x3_rim_p_1544 : FcLB (evalCNF [[14], [8, 17], [10, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1539

theorem s_Grid3x3_rim_p_1545 : FcLB (evalCNF [[8, 17], [10, 12], [13, 14], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1539

theorem s_Grid3x3_rim_p_1546 : FcLB (evalCNF [[8, 17], [10, 12], [13, 14], [13, 15], [14, 18], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1544 s_Grid3x3_rim_p_1545

theorem s_Grid3x3_rim_p_1547 : FcLB (evalCNF [[8, 17], [10, 12], [13, 15], [14, 18], [9, 13, 14], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1546

theorem s_Grid3x3_rim_p_1548 : FcLB (evalCNF [[8, 17], [13, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1549 : FcLB (evalCNF [[8, 17], [10, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1082

theorem s_Grid3x3_rim_p_1550 : FcLB (evalCNF [[15], [8, 17], [10, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1549

theorem s_Grid3x3_rim_p_1551 : FcLB (evalCNF [[17], [13, 15]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_192

theorem s_Grid3x3_rim_p_1552 : FcLB (evalCNF [[8, 17], [13, 15]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1551

theorem s_Grid3x3_rim_p_1553 : FcLB (evalCNF [[12], [8, 17], [13, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1552

theorem s_Grid3x3_rim_p_1554 : FcLB (evalCNF [[12], [15], [8, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1200

theorem s_Grid3x3_rim_p_1555 : FcLB (evalCNF [[8, 17], [10, 12], [13, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1055 s_Grid3x3_rim_p_1548 s_Grid3x3_rim_p_1550 s_Grid3x3_rim_p_1553 s_Grid3x3_rim_p_1554

theorem s_Grid3x3_rim_p_1556 : FcLB (evalCNF [[9], [8, 17], [10, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1555

theorem s_Grid3x3_rim_p_1557 : FcLB (evalCNF [[0, 9], [8, 17], [10, 12], [13, 15], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1556

theorem s_Grid3x3_rim_p_1558 : FcLB (evalCNF [[14], [0, 9], [8, 17], [10, 12], [13, 15], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1557

theorem s_Grid3x3_rim_p_1559 : FcLB (evalCNF [[18], [8, 17], [10, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1555

theorem s_Grid3x3_rim_p_1560 : FcLB (evalCNF [[8, 17], [10, 12], [13, 15], [14, 18], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1559

theorem s_Grid3x3_rim_p_1561 : FcLB (evalCNF [[9], [8, 17], [10, 12], [13, 15], [14, 18], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1560

theorem s_Grid3x3_rim_p_1562 : FcLB (evalCNF [[8, 17], [13, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1563 : FcLB (evalCNF [[10, 12], [13, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1564 : FcLB (evalCNF [[8, 17], [13, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1065

theorem s_Grid3x3_rim_p_1565 : FcLB (evalCNF [[12], [8, 17], [13, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1564

theorem s_Grid3x3_rim_p_1566 : FcLB (evalCNF [[10, 12], [13, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1388

theorem s_Grid3x3_rim_p_1567 : FcLB (evalCNF [[17], [10, 12], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1566

theorem s_Grid3x3_rim_p_1568 : FcLB (evalCNF [[17], [13, 15]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_167

theorem s_Grid3x3_rim_p_1569 : FcLB (evalCNF [[12], [17], [13, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1568

theorem s_Grid3x3_rim_p_1570 : FcLB (evalCNF [[8, 17], [10, 12], [13, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1562 s_Grid3x3_rim_p_1563 s_Grid3x3_rim_p_1565 s_Grid3x3_rim_p_1567 s_Grid3x3_rim_p_1569

theorem s_Grid3x3_rim_p_1571 : FcLB (evalCNF [[9], [8, 17], [10, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1570

theorem s_Grid3x3_rim_p_1572 : FcLB (evalCNF [[9], [14], [8, 17], [10, 12], [13, 15], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1571

theorem s_Grid3x3_rim_p_1573 : FcLB (evalCNF [[0, 9], [8, 17], [10, 12], [13, 15], [14, 18], [9, 13, 14], [12, 15, 17]]) 13 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1543 s_Grid3x3_rim_p_1547 s_Grid3x3_rim_p_1558 s_Grid3x3_rim_p_1561 s_Grid3x3_rim_p_1572

theorem s_Grid3x3_rim_p_1574 : FcLB (evalCNF [[0, 9], [8, 17], [10, 12], [14, 18], [9, 13, 14], [12, 15, 17], [13, 15, 16]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1573

theorem s_Grid3x3_rim_p_1575 : FcLB (evalCNF [[0, 9], [8, 17], [10, 12], [14, 18], [7, 16, 18], [9, 13, 14], [12, 15, 17], [13, 15, 16]]) 16 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1535 s_Grid3x3_rim_p_1574

theorem s_Grid3x3_rim_p_1576 : FcLB (evalCNF [[0, 9], [8, 17], [10, 12], [14, 18], [7, 16, 18], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]]) 17 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1575

theorem s_Grid3x3_rim_p_1577 : FcLB (evalCNF [[0, 9], [8, 17], [10, 12], [6, 14, 18], [7, 16, 18], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1576

theorem s_Grid3x3_rim_p_1578 : FcLB (evalCNF [[0, 9], [10, 12], [13, 15], [14, 18], [17, 19], [18, 19], [9, 13, 14], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_764

theorem s_Grid3x3_rim_p_1579 : FcLB (evalCNF [[13, 15], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1580 : FcLB (evalCNF [[13, 15], [17, 19]]) 3 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1568

theorem s_Grid3x3_rim_p_1581 : FcLB (evalCNF [[12], [13, 15], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1580

theorem s_Grid3x3_rim_p_1582 : FcLB (evalCNF [[10, 12], [17, 19]]) 3 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1061

theorem s_Grid3x3_rim_p_1583 : FcLB (evalCNF [[15], [10, 12], [17, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1582

theorem s_Grid3x3_rim_p_1584 : FcLB (evalCNF [[12], [15], [17, 19]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1385

theorem s_Grid3x3_rim_p_1585 : FcLB (evalCNF [[10, 12], [13, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1579 s_Grid3x3_rim_p_1140 s_Grid3x3_rim_p_1581 s_Grid3x3_rim_p_1583 s_Grid3x3_rim_p_1584

theorem s_Grid3x3_rim_p_1586 : FcLB (evalCNF [[14], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1585

theorem s_Grid3x3_rim_p_1587 : FcLB (evalCNF [[10, 12], [13, 14], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1585

theorem s_Grid3x3_rim_p_1588 : FcLB (evalCNF [[10, 12], [13, 14], [13, 15], [14, 18], [17, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1586 s_Grid3x3_rim_p_1587

theorem s_Grid3x3_rim_p_1589 : FcLB (evalCNF [[10, 12], [13, 15], [14, 18], [17, 19], [9, 13, 14], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1588

theorem s_Grid3x3_rim_p_1590 : FcLB (evalCNF [[9], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1585

theorem s_Grid3x3_rim_p_1591 : FcLB (evalCNF [[9, 13], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1585

theorem s_Grid3x3_rim_p_1592 : FcLB (evalCNF [[0, 9], [9, 13], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1590 s_Grid3x3_rim_p_1591

theorem s_Grid3x3_rim_p_1593 : FcLB (evalCNF [[0, 9], [10, 12], [13, 15], [17, 19], [9, 13, 14], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1592

theorem s_Grid3x3_rim_p_1594 : FcLB (evalCNF [[14], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1084

theorem s_Grid3x3_rim_p_1595 : FcLB (evalCNF [[10, 12], [13, 15], [14, 18], [17, 19], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1594

theorem s_Grid3x3_rim_p_1596 : FcLB (evalCNF [[9], [10, 12], [13, 15], [14, 18], [17, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1595

theorem s_Grid3x3_rim_p_1597 : FcLB (evalCNF [[0], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1084

theorem s_Grid3x3_rim_p_1598 : FcLB (evalCNF [[0, 9], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1597

theorem s_Grid3x3_rim_p_1599 : FcLB (evalCNF [[14], [0, 9], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1598

theorem s_Grid3x3_rim_p_1600 : FcLB (evalCNF [[13, 15], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1601 : FcLB (evalCNF [[10, 12], [13, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1167

theorem s_Grid3x3_rim_p_1602 : FcLB (evalCNF [[17], [10, 12], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1601

theorem s_Grid3x3_rim_p_1603 : FcLB (evalCNF [[13, 15], [17, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1220

theorem s_Grid3x3_rim_p_1604 : FcLB (evalCNF [[12], [13, 15], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1603

theorem s_Grid3x3_rim_p_1605 : FcLB (evalCNF [[12], [17], [13, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1536

theorem s_Grid3x3_rim_p_1606 : FcLB (evalCNF [[10, 12], [13, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 19) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1563 s_Grid3x3_rim_p_1600 s_Grid3x3_rim_p_1602 s_Grid3x3_rim_p_1604 s_Grid3x3_rim_p_1605

theorem s_Grid3x3_rim_p_1607 : FcLB (evalCNF [[14], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1606

theorem s_Grid3x3_rim_p_1608 : FcLB (evalCNF [[9], [14], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1607

theorem s_Grid3x3_rim_p_1609 : FcLB (evalCNF [[0, 9], [10, 12], [13, 15], [14, 18], [17, 19], [9, 13, 14], [12, 15, 17]]) 13 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1589 s_Grid3x3_rim_p_1593 s_Grid3x3_rim_p_1596 s_Grid3x3_rim_p_1599 s_Grid3x3_rim_p_1608

theorem s_Grid3x3_rim_p_1610 : FcLB (evalCNF [[0, 9], [10, 12], [13, 15], [14, 18], [17, 19], [7, 18, 19], [9, 13, 14], [12, 15, 17]]) 15 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1578 s_Grid3x3_rim_p_1609

theorem s_Grid3x3_rim_p_1611 : FcLB (evalCNF [[0, 9], [10, 12], [13, 15], [17, 19], [6, 14, 18], [7, 18, 19], [9, 13, 14], [12, 15, 17]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1610

theorem s_Grid3x3_rim_p_1612 : FcLB (evalCNF [[0, 9], [10, 12], [13, 15], [6, 14, 18], [7, 18, 19], [8, 17, 19], [9, 13, 14], [12, 15, 17]]) 17 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1611

theorem s_Grid3x3_rim_p_1613 : FcLB (evalCNF [[0, 9], [10, 12], [6, 14, 18], [7, 18, 19], [8, 17, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]]) 18 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1612

theorem s_Grid3x3_rim_p_1614 : FcLB (evalCNF [[13, 15], [17, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1385

theorem s_Grid3x3_rim_p_1615 : FcLB (evalCNF [[12], [13, 15], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1614

theorem s_Grid3x3_rim_p_1616 : FcLB (evalCNF [[10, 12], [13, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 19) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1600 s_Grid3x3_rim_p_1563 s_Grid3x3_rim_p_1615 s_Grid3x3_rim_p_1567 s_Grid3x3_rim_p_1569

theorem s_Grid3x3_rim_p_1617 : FcLB (evalCNF [[18], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1616

theorem s_Grid3x3_rim_p_1618 : FcLB (evalCNF [[10, 12], [13, 15], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1616

theorem s_Grid3x3_rim_p_1619 : FcLB (evalCNF [[6, 18], [10, 12], [13, 15], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1617 s_Grid3x3_rim_p_1618

theorem s_Grid3x3_rim_p_1620 : FcLB (evalCNF [[6, 18], [10, 12], [13, 15], [18, 19], [8, 17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1619

theorem s_Grid3x3_rim_p_1621 : FcLB (evalCNF [[6, 18], [8, 19]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_943

theorem s_Grid3x3_rim_p_1622 : FcLB (evalCNF [[16], [6, 18], [8, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1621

theorem s_Grid3x3_rim_p_1623 : FcLB (evalCNF [[6, 18], [8, 19], [13, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1100 s_Grid3x3_rim_p_126 s_Grid3x3_rim_p_1622 s_Grid3x3_rim_p_1092 s_Grid3x3_rim_p_1093

theorem s_Grid3x3_rim_p_1624 : FcLB (evalCNF [[6, 18], [8, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1623

theorem s_Grid3x3_rim_p_1625 : FcLB (evalCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1624

theorem s_Grid3x3_rim_p_1626 : FcLB (evalCNF [[6, 18], [10, 12], [12, 15], [15, 16], [16, 18]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1409 s_Grid3x3_rim_p_1410

theorem s_Grid3x3_rim_p_1627 : FcLB (evalCNF [[6, 18], [10, 12], [12, 15], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1626

theorem s_Grid3x3_rim_p_1628 : FcLB (evalCNF [[6, 18], [10, 12], [15, 16], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1627

theorem s_Grid3x3_rim_p_1629 : FcLB (evalCNF [[6, 18], [10, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1628

theorem s_Grid3x3_rim_p_1630 : FcLB (evalCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841

theorem s_Grid3x3_rim_p_1631 : FcLB (evalCNF [[18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1184

theorem s_Grid3x3_rim_p_1632 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1099 s_Grid3x3_rim_p_127 s_Grid3x3_rim_p_1102 s_Grid3x3_rim_p_135 s_Grid3x3_rim_p_138

theorem s_Grid3x3_rim_p_1633 : FcLB (evalCNF [[6, 18], [15, 16], [8, 17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1632

theorem s_Grid3x3_rim_p_1634 : FcLB (evalCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1633

theorem s_Grid3x3_rim_p_1635 : FcLB (evalCNF [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1634

theorem s_Grid3x3_rim_p_1636 : FcLB (evalCNF [[6, 18], [10, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226

theorem s_Grid3x3_rim_p_1637 : FcLB (evalCNF [[6, 18], [10, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1127

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_1638 : FcLB (evalCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 6 false = [[18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_6 : isNormCNF [[18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_6 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 6 true = [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 8 false = [[6, 18], [10, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[6, 18], [10, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 8 true = [[6, 18], [10, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[6, 18], [10, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 10 false = [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 10 true = [[6, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_12 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 false = [[10], [6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 true = [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 false = [[6, 18], [10, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[6, 18], [10, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 true = [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 false = [[6, 18], [10, 12], [12, 17], [13, 16], [8, 17, 19], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[6, 18], [10, 12], [12, 17], [13, 16], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 true = [[6, 18], [10, 12], [8, 17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[6, 18], [10, 12], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 false = [[6, 18], [10, 12], [13, 15], [18, 19], [8, 17, 19], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[6, 18], [10, 12], [13, 15], [18, 19], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 true = [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 false = [[6, 18], [8, 19], [10, 12], [12, 15], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_17 : isNormCNF [[6, 18], [8, 19], [10, 12], [12, 15], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_17 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 true = [[6, 18], [10, 12], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[6, 18], [10, 12], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 false = [[6], [10, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[6], [10, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 true = [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 false = [[6, 18], [8, 17], [10, 12], [16, 18], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[6, 18], [8, 17], [10, 12], [16, 18], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 true = [[6, 18], [10, 12], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[6, 18], [10, 12], [12, 15, 17], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [6, 8, 10, 12, 13, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1631) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1631) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1631) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1631) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1631) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1631) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1631) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1631) (fg_km2_d2 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1631) (fg_km6 hn hn0_6 hr0_6 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1171 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1631) (fg_km2_d2 hn hn1_6 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1636) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1629) (fg_km4 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km6 hn hn0_10 hr0_10 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1625 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1635) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1637) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1630) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1637) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km5 hn hn1_18 hr1_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1625 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km4 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1637) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1637) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1630) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1637) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1637) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1637) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1637) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1630) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1630)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1637) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1630)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km4 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1620)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km3 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km4 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_1639 : FcLB (evalCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [7, 16, 18, 19]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1638

theorem s_Grid3x3_rim_p_1640 : FcLB (evalCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [7, 16, 18, 19], [11, 13, 15, 16]]) 15 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1639

theorem s_Grid3x3_rim_p_1641 : FcLB (evalCNF [[10, 12], [6, 14, 18], [8, 17, 19], [12, 15, 17], [7, 16, 18, 19], [11, 13, 15, 16]]) 16 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1640

theorem s_Grid3x3_rim_p_1642 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  have hn : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 false = [[14], [15], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [15], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 true = [[14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 false = [[13], [18], [15, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [15, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 true = [[13, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[13, 15], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 false = [[13], [17], [14, 18], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[13], [17], [14, 18], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 true = [[13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_15 : isNormCNF [[13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[13, 14], [13, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [13, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [13, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [13, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[13, 14], [13, 15], [15, 17], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[13, 14], [13, 15], [15, 17], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [13, 14], [13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [13, 14], [13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[13, 14], [13, 15], [14, 18], [15, 17]] := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_51 rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_51 rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_51 rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_51 rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_57 rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_57 rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_57 rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_112 rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_112 rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_48 rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_1643 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1642

theorem s_Grid3x3_rim_p_1644 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1643

theorem s_Grid3x3_rim_p_1645 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1646 : FcLB (evalCNF [[13], [15, 17], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1645

theorem s_Grid3x3_rim_p_1647 : FcLB (evalCNF [[13, 14], [15, 17], [16, 19], [17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1646 s_Grid3x3_rim_p_70

theorem s_Grid3x3_rim_p_1648 : FcLB (evalCNF [[13, 14], [16, 19], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1649 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_33

theorem s_Grid3x3_rim_p_1650 : FcLB (evalCNF [[16], [13, 14]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1649

theorem s_Grid3x3_rim_p_1651 : FcLB (evalCNF [[13, 14], [16, 19]]) 3 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1650

theorem s_Grid3x3_rim_p_1652 : FcLB (evalCNF [[15], [13, 14], [16, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1651

theorem s_Grid3x3_rim_p_1653 : FcLB (evalCNF [[15, 17]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_131

theorem s_Grid3x3_rim_p_1654 : FcLB (evalCNF [[16], [15, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1653

theorem s_Grid3x3_rim_p_1655 : FcLB (evalCNF [[15, 17], [16, 19]]) 3 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1654

theorem s_Grid3x3_rim_p_1656 : FcLB (evalCNF [[13], [15, 17], [16, 19]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1655

theorem s_Grid3x3_rim_p_1657 : FcLB (evalCNF [[16, 19]]) 1 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_7

theorem s_Grid3x3_rim_p_1658 : FcLB (evalCNF [[13], [16, 19]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1657

theorem s_Grid3x3_rim_p_1659 : FcLB (evalCNF [[13], [15], [16, 19]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1658

theorem s_Grid3x3_rim_p_1660 : FcLB (evalCNF [[13, 14], [15, 17], [16, 19], [13, 15, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1648 s_Grid3x3_rim_p_1153 s_Grid3x3_rim_p_1652 s_Grid3x3_rim_p_1656 s_Grid3x3_rim_p_1659

theorem s_Grid3x3_rim_p_1661 : FcLB (evalCNF [[13, 14], [15, 17], [16, 19], [8, 17, 19], [13, 15, 16]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1647 s_Grid3x3_rim_p_1660

theorem s_Grid3x3_rim_p_1662 : FcLB (evalCNF [[13, 14], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1661

theorem s_Grid3x3_rim_p_1663 : FcLB (evalCNF [[13, 14], [15, 17], [6, 14, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1644 s_Grid3x3_rim_p_1662

theorem s_Grid3x3_rim_p_1664 : FcLB (evalCNF [[13, 14], [15, 17], [6, 14, 18], [8, 17, 19], [16, 18, 19], [11, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1663

theorem s_Grid3x3_rim_p_1665 : FcLB (evalCNF [[13, 14], [15, 17], [6, 14, 18], [8, 17, 19], [7, 16, 18, 19], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1664

theorem s_Grid3x3_rim_p_1666 : FcLB (evalCNF [[13, 14], [6, 14, 18], [8, 17, 19], [12, 15, 17], [7, 16, 18, 19], [11, 13, 15, 16]]) 15 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1665

theorem s_Grid3x3_rim_p_1667 : FcLB (evalCNF [[10, 12], [13, 14], [6, 14, 18], [8, 17, 19], [12, 15, 17], [7, 16, 18, 19], [11, 13, 15, 16]]) 16 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1666

theorem s_Grid3x3_rim_p_1668 : FcLB (evalCNF [[0], [10, 12], [13, 14], [6, 14, 18], [8, 17, 19], [12, 15, 17], [7, 16, 18, 19], [11, 13, 15, 16]]) 17 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1667

theorem s_Grid3x3_rim_p_1669 : FcLB (evalCNF [[10, 12], [17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1148

theorem s_Grid3x3_rim_p_1670 : FcLB (evalCNF [[10, 12], [13, 14], [17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1669

theorem s_Grid3x3_rim_p_1671 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_748

theorem s_Grid3x3_rim_p_1672 : FcLB (evalCNF [[10], [13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1671

theorem s_Grid3x3_rim_p_1673 : FcLB (evalCNF [[13, 14], [14, 18], [13, 15, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_224

theorem s_Grid3x3_rim_p_1674 : FcLB (evalCNF [[13, 14], [14, 18], [13, 15, 16], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_240 s_Grid3x3_rim_p_1673

theorem s_Grid3x3_rim_p_1675 : FcLB (evalCNF [[10], [13, 14], [14, 18], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1674

theorem s_Grid3x3_rim_p_1676 : FcLB (evalCNF [[10, 12], [13, 14], [14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1675

theorem s_Grid3x3_rim_p_1677 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1678 : FcLB (evalCNF [[12], [13, 14], [13, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1677

theorem s_Grid3x3_rim_p_1679 : FcLB (evalCNF [[12, 15], [13, 14], [13, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1680 : FcLB (evalCNF [[10, 12], [12, 15], [13, 14], [13, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1678 s_Grid3x3_rim_p_1679

theorem s_Grid3x3_rim_p_1681 : FcLB (evalCNF [[10, 12], [13, 14], [13, 15], [14, 18], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1680

theorem s_Grid3x3_rim_p_1682 : FcLB (evalCNF [[10, 12], [13, 14], [14, 18], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1681

theorem s_Grid3x3_rim_p_1683 : FcLB (evalCNF [[12], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_365

theorem s_Grid3x3_rim_p_1684 : FcLB (evalCNF [[12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_365

theorem s_Grid3x3_rim_p_1685 : FcLB (evalCNF [[10, 12], [12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1683 s_Grid3x3_rim_p_1684

theorem s_Grid3x3_rim_p_1686 : FcLB (evalCNF [[13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1671

theorem s_Grid3x3_rim_p_1687 : FcLB (evalCNF [[16, 19], [17, 19], [13, 15, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1136

theorem s_Grid3x3_rim_p_1688 : FcLB (evalCNF [[16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1152 s_Grid3x3_rim_p_1687

theorem s_Grid3x3_rim_p_1689 : FcLB (evalCNF [[10, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1688

theorem s_Grid3x3_rim_p_1690 : FcLB (evalCNF [[14], [10, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1689

theorem s_Grid3x3_rim_p_1691 : FcLB (evalCNF [[10, 12], [12, 15], [13, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1692 : FcLB (evalCNF [[14], [10, 12], [12, 15], [13, 15]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1691

theorem s_Grid3x3_rim_p_1693 : FcLB (evalCNF [[10, 12], [12, 15], [13, 14], [13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1694 : FcLB (evalCNF [[10, 12], [12, 15], [13, 14], [13, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1692 s_Grid3x3_rim_p_1693

theorem s_Grid3x3_rim_p_1695 : FcLB (evalCNF [[10, 12], [12, 15], [13, 14], [14, 18], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1694

theorem s_Grid3x3_rim_p_1696 : FcLB (evalCNF [[19], [10, 12], [12, 15], [13, 14], [14, 18], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1695

theorem s_Grid3x3_rim_p_1697 : FcLB (evalCNF [[14], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1225

theorem s_Grid3x3_rim_p_1698 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  have hn : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 false = [[14], [15], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [15], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 true = [[14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 false = [[13], [18], [15, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [15, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 true = [[13, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[13, 15], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 false = [[13], [17], [14, 18], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[13], [17], [14, 18], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 true = [[13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_15 : isNormCNF [[13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[13, 14], [13, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [13, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [13, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [13, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[13, 14], [13, 15], [15, 17], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[13, 14], [13, 15], [15, 17], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [13, 14], [13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [13, 14], [13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[13, 14], [13, 15], [14, 18], [15, 17]] := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_109 rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_109 rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_109 rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_109 rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_115 rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_112 rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_57 rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_57 rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_115 rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_112 rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_112 rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_115 rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_60 rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_115 rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_115 rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_1699 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1698

theorem s_Grid3x3_rim_p_1700 : FcLB (evalCNF [[10, 12], [13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1699

theorem s_Grid3x3_rim_p_1701 : FcLB (evalCNF [[13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1674

theorem s_Grid3x3_rim_p_1702 : FcLB (evalCNF [[12], [13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1701

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_1703 : FcLB (evalCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 12 :=
  have hn : isNormCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 10 false = [[12], [13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[12], [13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 10 true = [[13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 false = [[10], [13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hr1_12 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 true = [[13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 false = [[14], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 true = [[10, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[10, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 14 false = [[13], [18], [10, 12], [17, 19], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [10, 12], [17, 19], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 14 true = [[10, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[10, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 false = [[10, 12], [12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[10, 12], [12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 true = [[10, 12], [13, 14], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[10, 12], [13, 14], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 false = [[10, 12], [13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[10, 12], [13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 true = [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 false = [[19], [10, 12], [12, 15], [13, 14], [14, 18], [13, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [10, 12], [12, 15], [13, 14], [14, 18], [13, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 true = [[10, 12], [13, 14], [14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 12], [13, 14], [14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 false = [[14], [10, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [10, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 true = [[10, 12], [13, 14], [17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[10, 12], [13, 14], [17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 false = [[17], [10, 12], [13, 14], [14, 18], [16, 18], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [10, 12], [13, 14], [14, 18], [16, 18], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 true = [[10, 12], [13, 14], [14, 18], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[10, 12], [13, 14], [14, 18], [12, 15, 17], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [10, 12, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km4 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1702) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1686)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1697) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1349)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1700) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1696) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km3 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1672) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1682)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1697) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1697) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1349) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1349)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1697) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1349)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1697) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1697) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1349) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1349)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1697) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1697) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1349) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1349)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1697) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1697) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1349) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1349)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km4 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1700) (fg_km3 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1696) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1676) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1682) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1700) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1696) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km3 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1685) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1682)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1700) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1700) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1696) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1676)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1700) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1700) (fg_km3 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1700) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1682)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1696) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1696) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1676) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1676)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1690) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1670)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_1704 : FcLB (evalCNF [[10, 12], [13, 14], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1703

theorem s_Grid3x3_rim_p_1705 : FcLB (evalCNF [[8, 19], [14, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1477

theorem s_Grid3x3_rim_p_1706 : FcLB (evalCNF [[16], [8, 19], [14, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1705

theorem s_Grid3x3_rim_p_1707 : FcLB (evalCNF [[8, 19], [14, 18], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_937 s_Grid3x3_rim_p_936 s_Grid3x3_rim_p_964 s_Grid3x3_rim_p_1706 s_Grid3x3_rim_p_957

theorem s_Grid3x3_rim_p_1708 : FcLB (evalCNF [[12], [8, 19], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1707

theorem s_Grid3x3_rim_p_1709 : FcLB (evalCNF [[8, 19], [12, 15], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1707

theorem s_Grid3x3_rim_p_1710 : FcLB (evalCNF [[8, 19], [10, 12], [12, 15], [14, 18], [15, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1708 s_Grid3x3_rim_p_1709

theorem s_Grid3x3_rim_p_1711 : FcLB (evalCNF [[8, 19], [10, 12], [12, 15], [14, 18], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1710

theorem s_Grid3x3_rim_p_1712 : FcLB (evalCNF [[12], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_236

theorem s_Grid3x3_rim_p_1713 : FcLB (evalCNF [[12, 17], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_236

theorem s_Grid3x3_rim_p_1714 : FcLB (evalCNF [[10, 12], [12, 17], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1712 s_Grid3x3_rim_p_1713

theorem s_Grid3x3_rim_p_1715 : FcLB (evalCNF [[10, 12], [12, 17], [13, 16], [14, 18], [8, 17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1714

theorem s_Grid3x3_rim_p_1716 : FcLB (evalCNF [[10, 12], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1085 s_Grid3x3_rim_p_1086

theorem s_Grid3x3_rim_p_1717 : FcLB (evalCNF [[10, 12], [13, 15], [14, 18], [18, 19], [8, 17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1716

theorem s_Grid3x3_rim_p_1718 : FcLB (evalCNF [[8, 17], [10, 12], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1399

theorem s_Grid3x3_rim_p_1719 : FcLB (evalCNF [[10, 12], [13, 15], [8, 17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1539

theorem s_Grid3x3_rim_p_1720 : FcLB (evalCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1719

theorem s_Grid3x3_rim_p_1721 : FcLB (evalCNF [[14], [10, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1156

theorem s_Grid3x3_rim_p_1722 : FcLB (evalCNF [[10, 12], [14, 18], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1413

theorem s_Grid3x3_rim_p_1723 : FcLB (evalCNF [[14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1353

theorem s_Grid3x3_rim_p_1724 : FcLB (evalCNF [[14, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1116

theorem s_Grid3x3_rim_p_1725 : FcLB (evalCNF [[10], [14, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1724

theorem s_Grid3x3_rim_p_1726 : FcLB (evalCNF [[14, 18], [15, 16], [8, 17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1331

theorem s_Grid3x3_rim_p_1727 : FcLB (evalCNF [[14, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1726

theorem s_Grid3x3_rim_p_1728 : FcLB (evalCNF [[12], [14, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1727

theorem s_Grid3x3_rim_p_1729 : FcLB (evalCNF [[12], [15, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_562

theorem s_Grid3x3_rim_p_1730 : FcLB (evalCNF [[10, 12], [15, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1729

theorem s_Grid3x3_rim_p_1731 : FcLB (evalCNF [[17], [10, 12], [15, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1730

theorem s_Grid3x3_rim_p_1732 : FcLB (evalCNF [[10, 12], [15, 16], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 19) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1072 s_Grid3x3_rim_p_1158 s_Grid3x3_rim_p_1076 s_Grid3x3_rim_p_1731 s_Grid3x3_rim_p_1083

theorem s_Grid3x3_rim_p_1733 : FcLB (evalCNF [[10, 12], [17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1732

theorem s_Grid3x3_rim_p_1734 : FcLB (evalCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1733

theorem s_Grid3x3_rim_p_1735 : FcLB (evalCNF [[18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1734

theorem s_Grid3x3_rim_p_1736 : FcLB (evalCNF [[10, 12], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226

theorem s_Grid3x3_rim_p_1737 : FcLB (evalCNF [[14, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_236

theorem s_Grid3x3_rim_p_1738 : FcLB (evalCNF [[14, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1737

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_1739 : FcLB (evalCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 8 false = [[10, 12], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[10, 12], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 8 true = [[10, 12], [14, 18], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[10, 12], [14, 18], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 10 false = [[12], [14, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[12], [14, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 10 true = [[14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 false = [[10], [14, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [14, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 true = [[14, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[14, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 false = [[10, 12], [14, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[10, 12], [14, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 true = [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 14 false = [[18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_14 : isNormCNF [[18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_14 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 14 true = [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_15 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 false = [[10, 12], [12, 17], [13, 16], [14, 18], [8, 17, 19], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[10, 12], [12, 17], [13, 16], [14, 18], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 true = [[10, 12], [14, 18], [8, 17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[10, 12], [14, 18], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 false = [[10, 12], [13, 15], [14, 18], [18, 19], [8, 17, 19], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[10, 12], [13, 15], [14, 18], [18, 19], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 true = [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 false = [[8, 19], [10, 12], [12, 15], [14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_17 : isNormCNF [[8, 19], [10, 12], [12, 15], [14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_17 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 true = [[10, 12], [14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 12], [14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 false = [[14], [10, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [10, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 true = [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 false = [[8, 17], [10, 12], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[8, 17], [10, 12], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[10, 12], [14, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 true = [[10, 12], [14, 18], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[10, 12], [14, 18], [12, 15, 17], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [8, 10, 12, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1728) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1728) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1736) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1736) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1722) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1722)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1736) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1722)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1736) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1722)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1736) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1736) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1736) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1722) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1736) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1736) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1722) (fg_km4 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1718)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1728) (fg_km6 hn hn0_10 hr0_10 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1738 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1725) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1728) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1728) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1728) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1728) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1728) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1728) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1728) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1723)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1725) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1725) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1725) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1721) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1725) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1721) (fg_km6 hn hn1_12 hr1_12 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1720 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1721)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1725) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1725) (fg_km2_d2 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1718) (fg_km4 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1718)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1431) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1416)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km6 hn hn0_14 hr0_14 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1720 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1721) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1735) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1721) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1718) (fg_km3 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1715)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1721) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1718) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1717)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1721) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1718) (fg_km3 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1711)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1721) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1721) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1718) (fg_km4 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1718)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_1740 : FcLB (evalCNF [[10, 12], [14, 18], [8, 17, 19], [9, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 15 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1704 s_Grid3x3_rim_p_1739

theorem s_Grid3x3_rim_p_1741 : FcLB (evalCNF [[10, 12], [14, 18], [8, 17, 19], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 16 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1740

theorem s_Grid3x3_rim_p_1742 : FcLB (evalCNF [[10, 12], [14, 18], [8, 17, 19], [9, 13, 14], [12, 15, 17], [7, 16, 18, 19], [11, 13, 15, 16]]) 17 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1741

theorem s_Grid3x3_rim_p_1743 : FcLB (evalCNF [[10, 12], [6, 14, 18], [8, 17, 19], [9, 13, 14], [12, 15, 17], [7, 16, 18, 19], [11, 13, 15, 16]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1742

theorem s_Grid3x3_rim_p_1744 : FcLB (evalCNF [[10, 12], [14, 18], [8, 17, 19], [9, 13, 14], [12, 15, 17], [13, 15, 16], [7, 16, 18, 19]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1740

theorem s_Grid3x3_rim_p_1745 : FcLB (evalCNF [[10, 12], [6, 14, 18], [8, 17, 19], [9, 13, 14], [12, 15, 17], [13, 15, 16], [7, 16, 18, 19]]) 17 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1744

theorem s_Grid3x3_rim_p_1746 : FcLB (evalCNF [[0, 9], [10, 12], [6, 14, 18], [8, 17, 19], [9, 13, 14], [12, 15, 17], [13, 15, 16], [7, 16, 18, 19]]) 18 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1745

theorem s_Grid3x3_rim_p_1747 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_164 s_Grid3x3_rim_p_163 s_Grid3x3_rim_p_195 s_Grid3x3_rim_p_386 s_Grid3x3_rim_p_186

theorem s_Grid3x3_rim_p_1748 : FcLB (evalCNF [[17], [0, 9], [13, 15], [14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1747

theorem s_Grid3x3_rim_p_1749 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [15, 17], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1747

end FcKernel.Certs
