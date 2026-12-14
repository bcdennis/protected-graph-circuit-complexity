import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_rim_p_c0
import FcKernel.Certs.Grid3x3_rim_p_c1
import FcKernel.Certs.Grid3x3_rim_p_c2
import FcKernel.Certs.Grid3x3_rim_p_c3

namespace FcKernel.Certs

theorem s_Grid3x3_rim_p_1000 : FcLB (evalCNF [[18], [8, 19], [13, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_999

theorem s_Grid3x3_rim_p_1001 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_998 s_Grid3x3_rim_p_367 s_Grid3x3_rim_p_1000 s_Grid3x3_rim_p_372 s_Grid3x3_rim_p_373

theorem s_Grid3x3_rim_p_1002 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_997 s_Grid3x3_rim_p_1001

theorem s_Grid3x3_rim_p_1003 : FcLB (evalCNF [[8, 19], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1002

theorem s_Grid3x3_rim_p_1004 : FcLB (evalCNF [[0, 9], [8, 19], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1003

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_1005 : FcLB (evalCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 0 false = [[9], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_0 : isNormCNF [[9], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 0 true = [[8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_6 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 6 false = [[0, 9], [8, 19], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[0, 9], [8, 19], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 6 true = [[0, 9], [8, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [8, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 8 false = [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_8 : isNormCNF [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 8 true = [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[0], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[0], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[0, 9], [8, 19], [9, 14], [15, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[0, 9], [8, 19], [9, 14], [15, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[0, 9], [8, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[0, 9], [8, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[0, 9], [6, 18], [8, 19], [9, 13], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[0, 9], [6, 18], [8, 19], [9, 13], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[0, 9], [8, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[0, 9], [8, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[0, 9], [8, 19], [13, 16], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[0, 9], [8, 19], [13, 16], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[0, 9], [8, 19], [13, 15], [18, 19], [6, 14, 18], [9, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[0, 9], [8, 19], [13, 15], [18, 19], [6, 14, 18], [9, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14]] = true := rfl
  have hr0_18 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[0, 9], [6, 14], [8, 19], [16, 19], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[0, 9], [6, 14], [8, 19], [16, 19], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[0, 9], [8, 19], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[0, 9], [8, 19], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[8], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[8], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [0, 6, 8, 9, 13, 14, 15, 16, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km6 hn hn0_0 hr0_0 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_967 rfl (le_of_ble rfl) s_Grid3x3_rim_p_969) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_rim_p_981)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn1_15 hr0_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981) (fg_km1_d2 hn hn1_15 hr1_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn1_19 hr0_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_995) (fg_km1_d2 hn hn0_19 hr1_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981) (fg_km1_d2 hn hn1_19 hr1_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_981)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn0_6 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn1_6 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km2_d2 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km6 hn hn0_8 hr0_8 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_662 rfl (le_of_ble rfl) s_Grid3x3_rim_p_989) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_969) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_969) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_989) (fg_km5 hn hn1_19 hr1_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_967 rfl (le_of_ble rfl) s_Grid3x3_rim_p_969)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_989) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_949)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_989) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_989) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km1_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_989) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_989) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_933)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_1006 : FcLB (evalCNF [[12], [0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1005

theorem s_Grid3x3_rim_p_1007 : FcLB (evalCNF [[8, 19], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1008 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_Grid3x3_rim_p_1009 : FcLB (evalCNF [[8, 19]]) 1 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1008

theorem s_Grid3x3_rim_p_1010 : FcLB (evalCNF [[16], [8, 19]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1009

theorem s_Grid3x3_rim_p_1011 : FcLB (evalCNF [[8, 19], [15, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1010

theorem s_Grid3x3_rim_p_1012 : FcLB (evalCNF [[18], [8, 19], [15, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1011

theorem s_Grid3x3_rim_p_1013 : FcLB (evalCNF [[8, 19], [14, 18], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_554 s_Grid3x3_rim_p_1007 s_Grid3x3_rim_p_558 s_Grid3x3_rim_p_1012 s_Grid3x3_rim_p_564

theorem s_Grid3x3_rim_p_1014 : FcLB (evalCNF [[9], [8, 19], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1013

theorem s_Grid3x3_rim_p_1015 : FcLB (evalCNF [[8, 19], [9, 14], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1013

theorem s_Grid3x3_rim_p_1016 : FcLB (evalCNF [[0, 9], [8, 19], [9, 14], [14, 18], [15, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1014 s_Grid3x3_rim_p_1015

theorem s_Grid3x3_rim_p_1017 : FcLB (evalCNF [[0, 9], [8, 19], [9, 14], [15, 16], [6, 14, 18], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1016

theorem s_Grid3x3_rim_p_1018 : FcLB (evalCNF [[0, 9], [6, 14], [8, 19], [13, 16], [16, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_188 s_Grid3x3_rim_p_189

theorem s_Grid3x3_rim_p_1019 : FcLB (evalCNF [[0, 9], [6, 14], [8, 19], [16, 19], [9, 13, 14], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1018

theorem s_Grid3x3_rim_p_1020 : FcLB (evalCNF [[9], [6, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_622

theorem s_Grid3x3_rim_p_1021 : FcLB (evalCNF [[0, 9], [6, 14]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1020

theorem s_Grid3x3_rim_p_1022 : FcLB (evalCNF [[13], [0, 9], [6, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1021

theorem s_Grid3x3_rim_p_1023 : FcLB (evalCNF [[0, 9], [6, 14], [13, 15], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_178 s_Grid3x3_rim_p_164 s_Grid3x3_rim_p_1022 s_Grid3x3_rim_p_170 s_Grid3x3_rim_p_171

theorem s_Grid3x3_rim_p_1024 : FcLB (evalCNF [[0, 9], [6, 14], [9, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1023

theorem s_Grid3x3_rim_p_1025 : FcLB (evalCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1024

theorem s_Grid3x3_rim_p_1026 : FcLB (evalCNF [[13, 14], [13, 16], [16, 18], [6, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1027 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1028 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1026 s_Grid3x3_rim_p_1027

theorem s_Grid3x3_rim_p_1029 : FcLB (evalCNF [[16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1028

theorem s_Grid3x3_rim_p_1030 : FcLB (evalCNF [[0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1029

theorem s_Grid3x3_rim_p_1031 : FcLB (evalCNF [[8], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1030

theorem s_Grid3x3_rim_p_1032 : FcLB (evalCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39

theorem s_Grid3x3_rim_p_1033 : FcLB (evalCNF [[8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1003

theorem s_Grid3x3_rim_p_1034 : FcLB (evalCNF [[13, 14], [13, 16], [16, 18], [6, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1035 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1036 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1034 s_Grid3x3_rim_p_1035

theorem s_Grid3x3_rim_p_1037 : FcLB (evalCNF [[13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1036

theorem s_Grid3x3_rim_p_1038 : FcLB (evalCNF [[8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1037

theorem s_Grid3x3_rim_p_1039 : FcLB (evalCNF [[0], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1038

theorem s_Grid3x3_rim_p_1040 : FcLB (evalCNF [[8, 19], [14, 18], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_945

theorem s_Grid3x3_rim_p_1041 : FcLB (evalCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1040

theorem s_Grid3x3_rim_p_1042 : FcLB (evalCNF [[9], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1041

theorem s_Grid3x3_rim_p_1043 : FcLB (evalCNF [[0, 9], [13, 16], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_177 s_Grid3x3_rim_p_163 s_Grid3x3_rim_p_180 s_Grid3x3_rim_p_386 s_Grid3x3_rim_p_186

theorem s_Grid3x3_rim_p_1044 : FcLB (evalCNF [[0, 9], [13, 16], [6, 14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1043

theorem s_Grid3x3_rim_p_1045 : FcLB (evalCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1044

theorem s_Grid3x3_rim_p_1046 : FcLB (evalCNF [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1045

theorem s_Grid3x3_rim_p_1047 : FcLB (evalCNF [[8, 19], [13, 16], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_958

theorem s_Grid3x3_rim_p_1048 : FcLB (evalCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1047

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_1049 : FcLB (evalCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 0 false = [[9], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_0 : isNormCNF [[9], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 0 true = [[8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_0 : isNormCNF [[8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 6 false = [[0, 9], [8, 19], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[0, 9], [8, 19], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 6 true = [[0, 9], [8, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [8, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 8 false = [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_8 : isNormCNF [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 8 true = [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_9 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[0], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[0], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[0, 9], [8, 19], [9, 14], [15, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[0, 9], [8, 19], [9, 14], [15, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[0, 9], [8, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[0, 9], [8, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[0, 9], [6, 18], [8, 19], [9, 13], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[0, 9], [6, 18], [8, 19], [9, 13], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[0, 9], [8, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[0, 9], [8, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[0, 9], [8, 19], [13, 16], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[0, 9], [8, 19], [13, 16], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[0, 9], [8, 19], [13, 15], [18, 19], [6, 14, 18], [9, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[0, 9], [8, 19], [13, 15], [18, 19], [6, 14, 18], [9, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14]] = true := rfl
  have hr0_18 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[0, 9], [6, 14], [8, 19], [16, 19], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[0, 9], [6, 14], [8, 19], [16, 19], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[0, 9], [8, 19], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[0, 9], [8, 19], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[8], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[8], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [0, 6, 8, 9, 13, 14, 15, 16, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1042) (fg_km6 hn hn0_0 hr0_0 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1048 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1039) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1042) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1042) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1042) (fg_km1_d2 hn hn1_15 hr0_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1042) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033) (fg_km1_d2 hn hn1_15 hr1_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1042) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1042) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1042) (fg_km2_d2 hn hn1_0 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1042) (fg_km1_d2 hn hn1_19 hr0_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1042) (fg_km1_d2 hn hn0_19 hr1_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033) (fg_km1_d2 hn hn1_19 hr1_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1033)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1004) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_988)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1046) (fg_km6 hn hn0_8 hr0_8 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1025 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1031) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1032)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1039) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1039) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1039) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1039) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1039) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1031) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1039) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1031) (fg_km6 hn hn1_9 hr1_9 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1025 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1031)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1031) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1017)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1031) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_962)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km1_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_996) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_973)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1031) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1031) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_935)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1031) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1019)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_1050 : FcLB (evalCNF [[0, 9], [8, 19], [12, 15], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1049

theorem s_Grid3x3_rim_p_1051 : FcLB (evalCNF [[0, 9], [8, 19], [10, 12], [12, 15], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 16 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1006 s_Grid3x3_rim_p_1050

theorem s_Grid3x3_rim_p_1052 : FcLB (evalCNF [[0, 9], [8, 19], [10, 12], [12, 15], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 17 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1051

theorem s_Grid3x3_rim_p_1053 : FcLB (evalCNF [[0, 9], [8, 19], [10, 12], [12, 15], [6, 14, 18], [9, 13, 14], [7, 16, 18, 19], [11, 13, 15, 16]]) 18 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1052

theorem s_Grid3x3_rim_p_1054 : FcLB (evalCNF [[8, 17], [15, 16], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1055 : FcLB (evalCNF [[8, 17], [10, 12], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1056 : FcLB (evalCNF [[17], [15, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_150

theorem s_Grid3x3_rim_p_1057 : FcLB (evalCNF [[8, 17], [15, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1056

theorem s_Grid3x3_rim_p_1058 : FcLB (evalCNF [[12], [8, 17], [15, 16]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1057

theorem s_Grid3x3_rim_p_1059 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_Grid3x3_rim_p_1060 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1059

theorem s_Grid3x3_rim_p_1061 : FcLB (evalCNF [[17], [10, 12]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1060

theorem s_Grid3x3_rim_p_1062 : FcLB (evalCNF [[8, 17], [10, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1061

theorem s_Grid3x3_rim_p_1063 : FcLB (evalCNF [[15], [8, 17], [10, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1062

theorem s_Grid3x3_rim_p_1064 : FcLB (evalCNF [[8, 17]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_131

theorem s_Grid3x3_rim_p_1065 : FcLB (evalCNF [[15], [8, 17]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1064

theorem s_Grid3x3_rim_p_1066 : FcLB (evalCNF [[12], [15], [8, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1065

theorem s_Grid3x3_rim_p_1067 : FcLB (evalCNF [[8, 17], [10, 12], [15, 16], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1054 s_Grid3x3_rim_p_1055 s_Grid3x3_rim_p_1058 s_Grid3x3_rim_p_1063 s_Grid3x3_rim_p_1066

theorem s_Grid3x3_rim_p_1068 : FcLB (evalCNF [[18], [8, 17], [10, 12], [15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1067

theorem s_Grid3x3_rim_p_1069 : FcLB (evalCNF [[8, 17], [10, 12], [15, 16], [16, 18], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1067

theorem s_Grid3x3_rim_p_1070 : FcLB (evalCNF [[6, 18], [8, 17], [10, 12], [15, 16], [16, 18], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1068 s_Grid3x3_rim_p_1069

theorem s_Grid3x3_rim_p_1071 : FcLB (evalCNF [[6, 18], [8, 17], [10, 12], [16, 18], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1070

theorem s_Grid3x3_rim_p_1072 : FcLB (evalCNF [[10, 12], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1073 : FcLB (evalCNF [[10, 12], [13, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1074 : FcLB (evalCNF [[12], [17, 19]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_132

theorem s_Grid3x3_rim_p_1075 : FcLB (evalCNF [[10, 12], [17, 19]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1074

theorem s_Grid3x3_rim_p_1076 : FcLB (evalCNF [[15], [10, 12], [17, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1075

theorem s_Grid3x3_rim_p_1077 : FcLB (evalCNF [[12], [13, 15]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_192

theorem s_Grid3x3_rim_p_1078 : FcLB (evalCNF [[10, 12], [13, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1077

theorem s_Grid3x3_rim_p_1079 : FcLB (evalCNF [[17], [10, 12], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1078

theorem s_Grid3x3_rim_p_1080 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_Grid3x3_rim_p_1081 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1080

theorem s_Grid3x3_rim_p_1082 : FcLB (evalCNF [[17], [10, 12]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1081

theorem s_Grid3x3_rim_p_1083 : FcLB (evalCNF [[15], [17], [10, 12]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1082

theorem s_Grid3x3_rim_p_1084 : FcLB (evalCNF [[10, 12], [13, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 19) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1072 s_Grid3x3_rim_p_1073 s_Grid3x3_rim_p_1076 s_Grid3x3_rim_p_1079 s_Grid3x3_rim_p_1083

theorem s_Grid3x3_rim_p_1085 : FcLB (evalCNF [[18], [10, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1084

theorem s_Grid3x3_rim_p_1086 : FcLB (evalCNF [[10, 12], [13, 15], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1084

theorem s_Grid3x3_rim_p_1087 : FcLB (evalCNF [[6, 18], [10, 12], [13, 15], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1085 s_Grid3x3_rim_p_1086

theorem s_Grid3x3_rim_p_1088 : FcLB (evalCNF [[6, 18], [10, 12], [13, 15], [18, 19], [8, 17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1087

theorem s_Grid3x3_rim_p_1089 : FcLB (evalCNF [[6, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_156

theorem s_Grid3x3_rim_p_1090 : FcLB (evalCNF [[16], [6, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1089

theorem s_Grid3x3_rim_p_1091 : FcLB (evalCNF [[6, 18], [13, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_232

theorem s_Grid3x3_rim_p_1092 : FcLB (evalCNF [[19], [6, 18], [13, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1091

theorem s_Grid3x3_rim_p_1093 : FcLB (evalCNF [[16], [19], [6, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_822

theorem s_Grid3x3_rim_p_1094 : FcLB (evalCNF [[6, 18], [13, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_127 s_Grid3x3_rim_p_126 s_Grid3x3_rim_p_1090 s_Grid3x3_rim_p_1092 s_Grid3x3_rim_p_1093

theorem s_Grid3x3_rim_p_1095 : FcLB (evalCNF [[12], [6, 18], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1094

theorem s_Grid3x3_rim_p_1096 : FcLB (evalCNF [[6, 18], [12, 17], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1094

theorem s_Grid3x3_rim_p_1097 : FcLB (evalCNF [[6, 18], [10, 12], [12, 17], [13, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1095 s_Grid3x3_rim_p_1096

theorem s_Grid3x3_rim_p_1098 : FcLB (evalCNF [[6, 18], [10, 12], [12, 17], [13, 16], [8, 17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1097

theorem s_Grid3x3_rim_p_1099 : FcLB (evalCNF [[6, 18], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1100 : FcLB (evalCNF [[6, 18], [8, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1101 : FcLB (evalCNF [[6, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_563

theorem s_Grid3x3_rim_p_1102 : FcLB (evalCNF [[19], [6, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1101

theorem s_Grid3x3_rim_p_1103 : FcLB (evalCNF [[18], [8, 19]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1009

theorem s_Grid3x3_rim_p_1104 : FcLB (evalCNF [[6, 18], [8, 19]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1103

theorem s_Grid3x3_rim_p_1105 : FcLB (evalCNF [[16], [6, 18], [8, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1104

theorem s_Grid3x3_rim_p_1106 : FcLB (evalCNF [[6, 18], [8, 19], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1099 s_Grid3x3_rim_p_1100 s_Grid3x3_rim_p_1102 s_Grid3x3_rim_p_1105 s_Grid3x3_rim_p_138

theorem s_Grid3x3_rim_p_1107 : FcLB (evalCNF [[12], [6, 18], [8, 19], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1106

theorem s_Grid3x3_rim_p_1108 : FcLB (evalCNF [[6, 18], [8, 19], [12, 15], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1106

theorem s_Grid3x3_rim_p_1109 : FcLB (evalCNF [[6, 18], [8, 19], [10, 12], [12, 15], [15, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1107 s_Grid3x3_rim_p_1108

theorem s_Grid3x3_rim_p_1110 : FcLB (evalCNF [[6, 18], [8, 19], [10, 12], [12, 15], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1109

theorem s_Grid3x3_rim_p_1111 : FcLB (evalCNF [[6, 18], [8, 19], [13, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_126 s_Grid3x3_rim_p_1100 s_Grid3x3_rim_p_130 s_Grid3x3_rim_p_1105 s_Grid3x3_rim_p_138

theorem s_Grid3x3_rim_p_1112 : FcLB (evalCNF [[6, 18], [13, 16], [8, 17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1111

theorem s_Grid3x3_rim_p_1113 : FcLB (evalCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1112

theorem s_Grid3x3_rim_p_1114 : FcLB (evalCNF [[15, 17], [16, 19], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1115 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_70 s_Grid3x3_rim_p_1114

theorem s_Grid3x3_rim_p_1116 : FcLB (evalCNF [[15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1115

theorem s_Grid3x3_rim_p_1117 : FcLB (evalCNF [[6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1116

theorem s_Grid3x3_rim_p_1118 : FcLB (evalCNF [[10], [6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1117

theorem s_Grid3x3_rim_p_1119 : FcLB (evalCNF [[6, 18], [10, 12], [12, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_421 s_Grid3x3_rim_p_422

theorem s_Grid3x3_rim_p_1120 : FcLB (evalCNF [[6, 18], [10, 12], [12, 17], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1119

theorem s_Grid3x3_rim_p_1121 : FcLB (evalCNF [[6, 18], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1120

theorem s_Grid3x3_rim_p_1122 : FcLB (evalCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1121

theorem s_Grid3x3_rim_p_1123 : FcLB (evalCNF [[18], [15, 16], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_71

theorem s_Grid3x3_rim_p_1124 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1125 : FcLB (evalCNF [[6, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1123 s_Grid3x3_rim_p_1124

theorem s_Grid3x3_rim_p_1126 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1125 s_Grid3x3_rim_p_825

theorem s_Grid3x3_rim_p_1127 : FcLB (evalCNF [[6, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1126

theorem s_Grid3x3_rim_p_1128 : FcLB (evalCNF [[6, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1127

theorem s_Grid3x3_rim_p_1129 : FcLB (evalCNF [[6, 18], [15, 16], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1130 : FcLB (evalCNF [[12], [6, 18], [15, 16], [16, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1129

theorem s_Grid3x3_rim_p_1131 : FcLB (evalCNF [[6, 18], [12, 15], [15, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1132 : FcLB (evalCNF [[6, 18], [10, 12], [12, 15], [15, 16], [16, 18]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1130 s_Grid3x3_rim_p_1131

theorem s_Grid3x3_rim_p_1133 : FcLB (evalCNF [[6, 18], [10, 12], [15, 16], [16, 18], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1132

theorem s_Grid3x3_rim_p_1134 : FcLB (evalCNF [[6, 18], [10, 12], [15, 16], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1133

theorem s_Grid3x3_rim_p_1135 : FcLB (evalCNF [[6, 18], [10, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1134

theorem s_Grid3x3_rim_p_1136 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1137 : FcLB (evalCNF [[12], [15, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1136

theorem s_Grid3x3_rim_p_1138 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1139 : FcLB (evalCNF [[10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1137 s_Grid3x3_rim_p_1138

theorem s_Grid3x3_rim_p_1140 : FcLB (evalCNF [[10, 12], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1141 : FcLB (evalCNF [[15, 16], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1142 : FcLB (evalCNF [[10, 12], [17, 19]]) 3 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1082

theorem s_Grid3x3_rim_p_1143 : FcLB (evalCNF [[15], [10, 12], [17, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1142

theorem s_Grid3x3_rim_p_1144 : FcLB (evalCNF [[17], [15, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_562

theorem s_Grid3x3_rim_p_1145 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1144

theorem s_Grid3x3_rim_p_1146 : FcLB (evalCNF [[12], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1145

theorem s_Grid3x3_rim_p_1147 : FcLB (evalCNF [[12], [15], [17, 19]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1074

theorem s_Grid3x3_rim_p_1148 : FcLB (evalCNF [[10, 12], [15, 16], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1140 s_Grid3x3_rim_p_1141 s_Grid3x3_rim_p_1143 s_Grid3x3_rim_p_1146 s_Grid3x3_rim_p_1147

theorem s_Grid3x3_rim_p_1149 : FcLB (evalCNF [[10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1139 s_Grid3x3_rim_p_1148

theorem s_Grid3x3_rim_p_1150 : FcLB (evalCNF [[10, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1149

theorem s_Grid3x3_rim_p_1151 : FcLB (evalCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1150

theorem s_Grid3x3_rim_p_1152 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1153 : FcLB (evalCNF [[15, 17], [16, 19], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1154 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1152 s_Grid3x3_rim_p_1153

theorem s_Grid3x3_rim_p_1155 : FcLB (evalCNF [[16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1154

theorem s_Grid3x3_rim_p_1156 : FcLB (evalCNF [[10, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1155

theorem s_Grid3x3_rim_p_1157 : FcLB (evalCNF [[6], [10, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1156

theorem s_Grid3x3_rim_p_1158 : FcLB (evalCNF [[10, 12], [15, 16], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1159 : FcLB (evalCNF [[8, 17], [10, 12], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1160 : FcLB (evalCNF [[12], [15, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_150

theorem s_Grid3x3_rim_p_1161 : FcLB (evalCNF [[10, 12], [15, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1160

theorem s_Grid3x3_rim_p_1162 : FcLB (evalCNF [[17], [10, 12], [15, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1161

theorem s_Grid3x3_rim_p_1163 : FcLB (evalCNF [[8, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1008

theorem s_Grid3x3_rim_p_1164 : FcLB (evalCNF [[12], [8, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1163

theorem s_Grid3x3_rim_p_1165 : FcLB (evalCNF [[8, 17], [10, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1164

theorem s_Grid3x3_rim_p_1166 : FcLB (evalCNF [[15], [8, 17], [10, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1165

theorem s_Grid3x3_rim_p_1167 : FcLB (evalCNF [[15], [10, 12]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1081

theorem s_Grid3x3_rim_p_1168 : FcLB (evalCNF [[15], [17], [10, 12]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1167

theorem s_Grid3x3_rim_p_1169 : FcLB (evalCNF [[8, 17], [10, 12], [15, 16], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1158 s_Grid3x3_rim_p_1159 s_Grid3x3_rim_p_1162 s_Grid3x3_rim_p_1166 s_Grid3x3_rim_p_1168

theorem s_Grid3x3_rim_p_1170 : FcLB (evalCNF [[10, 12], [15, 16], [8, 17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1169

theorem s_Grid3x3_rim_p_1171 : FcLB (evalCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1170

theorem s_Grid3x3_rim_p_1172 : FcLB (evalCNF [[18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1171

theorem s_Grid3x3_rim_p_1173 : FcLB (evalCNF [[18], [15, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_150

theorem s_Grid3x3_rim_p_1174 : FcLB (evalCNF [[6, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1173

theorem s_Grid3x3_rim_p_1175 : FcLB (evalCNF [[19], [6, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1174

theorem s_Grid3x3_rim_p_1176 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_127 s_Grid3x3_rim_p_1099 s_Grid3x3_rim_p_1090 s_Grid3x3_rim_p_1175 s_Grid3x3_rim_p_1093

theorem s_Grid3x3_rim_p_1177 : FcLB (evalCNF [[6, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1176

theorem s_Grid3x3_rim_p_1178 : FcLB (evalCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1177

theorem s_Grid3x3_rim_p_1179 : FcLB (evalCNF [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1178

theorem s_Grid3x3_rim_p_1180 : FcLB (evalCNF [[6, 18], [10, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1150

theorem s_Grid3x3_rim_p_1181 : FcLB (evalCNF [[6, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_833

theorem s_Grid3x3_rim_p_1182 : FcLB (evalCNF [[6, 18], [10, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1181

theorem s_Grid3x3_rim_p_1183 : FcLB (evalCNF [[10, 12], [17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1084

theorem s_Grid3x3_rim_p_1184 : FcLB (evalCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1183

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_1185 : FcLB (evalCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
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
  cnf_first_gate (vs := [6, 8, 10, 12, 13, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1172) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1172) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1172) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1172) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1172) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1172) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1172) (fg_km1_d2 hn hn1_17 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1172) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km1_d2 hn hn1_17 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1172) (fg_km6 hn hn0_6 hr0_6 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1184 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1157) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1172) (fg_km2_d2 hn hn1_6 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1151)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km2_d2 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km4 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km6 hn hn0_10 hr0_10 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1113 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1118) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1179) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1128)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1118) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1118) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1118) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1118) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1118) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1118) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1157) (fg_km5 hn hn1_18 hr1_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1113 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1118) (fg_km2_d2 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km4 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1157) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km3 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1098)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1157) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km4 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1157) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1157) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km4 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1157) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071) (fg_km4 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1071)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_1186 : FcLB (evalCNF [[9], [6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1185

theorem s_Grid3x3_rim_p_1187 : FcLB (evalCNF [[6, 18], [13, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1188 : FcLB (evalCNF [[16], [6, 18]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_251

theorem s_Grid3x3_rim_p_1189 : FcLB (evalCNF [[6, 18], [13, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1188

theorem s_Grid3x3_rim_p_1190 : FcLB (evalCNF [[19], [6, 18], [13, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1189

theorem s_Grid3x3_rim_p_1191 : FcLB (evalCNF [[6, 18], [13, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_366 s_Grid3x3_rim_p_1187 s_Grid3x3_rim_p_369 s_Grid3x3_rim_p_1190 s_Grid3x3_rim_p_373

theorem s_Grid3x3_rim_p_1192 : FcLB (evalCNF [[12], [6, 18], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1191

theorem s_Grid3x3_rim_p_1193 : FcLB (evalCNF [[6, 18], [12, 17], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1191

theorem s_Grid3x3_rim_p_1194 : FcLB (evalCNF [[6, 18], [10, 12], [12, 17], [13, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1192 s_Grid3x3_rim_p_1193

theorem s_Grid3x3_rim_p_1195 : FcLB (evalCNF [[6, 18], [10, 12], [12, 17], [13, 16], [8, 17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1194

theorem s_Grid3x3_rim_p_1196 : FcLB (evalCNF [[18], [8, 17], [10, 12], [15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1169

theorem s_Grid3x3_rim_p_1197 : FcLB (evalCNF [[8, 17], [10, 12], [15, 16], [16, 18], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1169

theorem s_Grid3x3_rim_p_1198 : FcLB (evalCNF [[6, 18], [8, 17], [10, 12], [15, 16], [16, 18], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1196 s_Grid3x3_rim_p_1197

theorem s_Grid3x3_rim_p_1199 : FcLB (evalCNF [[6, 18], [8, 17], [10, 12], [16, 18], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1198

theorem s_Grid3x3_rim_p_1200 : FcLB (evalCNF [[12], [8, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1064

theorem s_Grid3x3_rim_p_1201 : FcLB (evalCNF [[8, 17], [10, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1200

theorem s_Grid3x3_rim_p_1202 : FcLB (evalCNF [[15], [8, 17], [10, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1201

theorem s_Grid3x3_rim_p_1203 : FcLB (evalCNF [[8, 17], [10, 12], [13, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1159 s_Grid3x3_rim_p_1073 s_Grid3x3_rim_p_1202 s_Grid3x3_rim_p_1079 s_Grid3x3_rim_p_1083

theorem s_Grid3x3_rim_p_1204 : FcLB (evalCNF [[8, 17], [10, 12], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1203

theorem s_Grid3x3_rim_p_1205 : FcLB (evalCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1204

theorem s_Grid3x3_rim_p_1206 : FcLB (evalCNF [[15, 16], [15, 17], [16, 19], [8, 17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1207 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1208 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1206 s_Grid3x3_rim_p_1207

theorem s_Grid3x3_rim_p_1209 : FcLB (evalCNF [[16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1208

theorem s_Grid3x3_rim_p_1210 : FcLB (evalCNF [[10, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1209

theorem s_Grid3x3_rim_p_1211 : FcLB (evalCNF [[6], [10, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1210

theorem s_Grid3x3_rim_p_1212 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1213 : FcLB (evalCNF [[12], [15, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1212

theorem s_Grid3x3_rim_p_1214 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1215 : FcLB (evalCNF [[10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1213 s_Grid3x3_rim_p_1214

theorem s_Grid3x3_rim_p_1216 : FcLB (evalCNF [[10, 12], [15, 16], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1217 : FcLB (evalCNF [[15, 16], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1218 : FcLB (evalCNF [[10, 12], [15, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1167

theorem s_Grid3x3_rim_p_1219 : FcLB (evalCNF [[17], [10, 12], [15, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1218

theorem s_Grid3x3_rim_p_1220 : FcLB (evalCNF [[15], [17, 19]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_155

theorem s_Grid3x3_rim_p_1221 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1220

theorem s_Grid3x3_rim_p_1222 : FcLB (evalCNF [[12], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1221

theorem s_Grid3x3_rim_p_1223 : FcLB (evalCNF [[12], [17], [15, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1160

theorem s_Grid3x3_rim_p_1224 : FcLB (evalCNF [[10, 12], [15, 16], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 19) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1216 s_Grid3x3_rim_p_1217 s_Grid3x3_rim_p_1219 s_Grid3x3_rim_p_1222 s_Grid3x3_rim_p_1223

theorem s_Grid3x3_rim_p_1225 : FcLB (evalCNF [[10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1215 s_Grid3x3_rim_p_1224

theorem s_Grid3x3_rim_p_1226 : FcLB (evalCNF [[10, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1225

theorem s_Grid3x3_rim_p_1227 : FcLB (evalCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1226

theorem s_Grid3x3_rim_p_1228 : FcLB (evalCNF [[6, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1181

theorem s_Grid3x3_rim_p_1229 : FcLB (evalCNF [[15, 16], [15, 17], [16, 19], [8, 17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1230 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1231 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1229 s_Grid3x3_rim_p_1230

theorem s_Grid3x3_rim_p_1232 : FcLB (evalCNF [[15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1231

theorem s_Grid3x3_rim_p_1233 : FcLB (evalCNF [[6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1232

theorem s_Grid3x3_rim_p_1234 : FcLB (evalCNF [[10], [6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1233

theorem s_Grid3x3_rim_p_1235 : FcLB (evalCNF [[6, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1094

theorem s_Grid3x3_rim_p_1236 : FcLB (evalCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1235

theorem s_Grid3x3_rim_p_1237 : FcLB (evalCNF [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1236

theorem s_Grid3x3_rim_p_1238 : FcLB (evalCNF [[12], [17, 19]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_155

theorem s_Grid3x3_rim_p_1239 : FcLB (evalCNF [[10, 12], [17, 19]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1238

theorem s_Grid3x3_rim_p_1240 : FcLB (evalCNF [[15], [10, 12], [17, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1239

theorem s_Grid3x3_rim_p_1241 : FcLB (evalCNF [[10, 12], [15, 16], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 19) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_1158 s_Grid3x3_rim_p_1072 s_Grid3x3_rim_p_1162 s_Grid3x3_rim_p_1240 s_Grid3x3_rim_p_1168

theorem s_Grid3x3_rim_p_1242 : FcLB (evalCNF [[10, 12], [15, 16], [8, 17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1241

theorem s_Grid3x3_rim_p_1243 : FcLB (evalCNF [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1242

theorem s_Grid3x3_rim_p_1244 : FcLB (evalCNF [[18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1243

theorem s_Grid3x3_rim_p_1245 : FcLB (evalCNF [[6, 18], [15, 16], [8, 17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1106

theorem s_Grid3x3_rim_p_1246 : FcLB (evalCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1245

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_1247 : FcLB (evalCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 6 false = [[18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_6 : isNormCNF [[18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_6 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 6 true = [[10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_8 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 8 false = [[6, 18], [10, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[6, 18], [10, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 8 true = [[6, 18], [10, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[6, 18], [10, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 10 false = [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[6, 18], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 10 true = [[6, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[6, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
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
  cnf_first_gate (vs := [6, 8, 10, 12, 13, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn1_17 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_17 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km6 hn hn0_6 hr0_6 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1205 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1244) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1227)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1182) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1135) (fg_km4 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1237) (fg_km6 hn hn0_10 hr0_10 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1246 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1237) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1237) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1237) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1237) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1237) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1237) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1237) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1237) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1237) (fg_km2_d2 hn hn1_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1228)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km6 hn hn1_12 hr1_12 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1205 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km4 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1180) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1122)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1195) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km4 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1088) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km4 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1110) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km4 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1211) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199) (fg_km4 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1199)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_1248 : FcLB (evalCNF [[6, 18], [9, 13], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_1247

theorem s_Grid3x3_rim_p_1249 : FcLB (evalCNF [[0, 9], [6, 18], [9, 13], [10, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 16 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_1186 s_Grid3x3_rim_p_1248

end FcKernel.Certs
