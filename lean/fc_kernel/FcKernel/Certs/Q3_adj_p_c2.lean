import FcKernel.CertHelpers
import FcKernel.Certs.Q3_adj_p_c0
import FcKernel.Certs.Q3_adj_p_c1

namespace FcKernel.Certs

theorem s_Q3_adj_p_500 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_461

theorem s_Q3_adj_p_501 : FcLB (evalCNF [[2, 12], [9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_500

theorem s_Q3_adj_p_502 : FcLB (evalCNF [[9, 10], [9, 13], [12, 15], [13, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_63

theorem s_Q3_adj_p_503 : FcLB (evalCNF [[2, 12], [9, 10], [9, 13], [12, 15], [13, 16], [14, 15], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_174 s_Q3_adj_p_502

theorem s_Q3_adj_p_504 : FcLB (evalCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 12 :=
  have hn : isNormCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 2 false = [[12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_2 : isNormCNF [[12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_2 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 2 true = [[9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hr0_9 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 9 false = [[10], [13], [2, 12], [14, 15], [12, 15, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [13], [2, 12], [14, 15], [12, 15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 9 true = [[2, 12], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[2, 12], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 10 false = [[9], [2, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [2, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 10 true = [[2, 12], [9, 13], [14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[2, 12], [9, 13], [14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 12 false = [[2], [9, 10], [9, 13], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[2], [9, 10], [9, 13], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 12 true = [[9, 10], [9, 13], [14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 13], [14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 13 false = [[9], [2, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[9], [2, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 13 true = [[2, 12], [9, 10], [14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[2, 12], [9, 10], [14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 14 false = [[15], [2, 12], [9, 10], [9, 13], [10, 16], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [2, 12], [9, 10], [9, 13], [10, 16], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 14 true = [[2, 12], [9, 10], [9, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[2, 12], [9, 10], [9, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 15 false = [[14], [2, 12], [9, 10], [9, 13], [12, 17], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [2, 12], [9, 10], [9, 13], [12, 17], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 15 true = [[2, 12], [9, 10], [9, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[2, 12], [9, 10], [9, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 16 false = [[2, 12], [9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[2, 12], [9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 16 true = [[2, 12], [9, 10], [9, 13], [14, 15], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[2, 12], [9, 10], [9, 13], [14, 15], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 17 false = [[2, 12], [9, 10], [9, 13], [12, 15], [13, 16], [14, 15], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[2, 12], [9, 10], [9, 13], [12, 15], [13, 16], [14, 15], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 17 true = [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[2, 12], [9, 10], [9, 13], [14, 15], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [2, 9, 10, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_Q3_adj_p_473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn1_17 hr0_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473) (fg_km1_d2 hn hn1_17 hr1_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_473)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km3 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_486) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_491) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_496) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_497) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_499) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_Q3_adj_p_501) (fg_km3 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_503) (fg_km3 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_485)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_476) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_477)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_486) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_496)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_497) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_501) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_503) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_486) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_486) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_491) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_486) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_486) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_491) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_486) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_486) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_491) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_486) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_486) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_491) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_491)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_497) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_499) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_496) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_501) (fg_km4 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_501) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_496) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_503) (fg_km4 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_503) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_496) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_496)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_497) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_497) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_499) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_497) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_497) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_499) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_499)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_501) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_501) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_503) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_501)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_505 : FcLB (evalCNF [[2, 12], [9, 10], [9, 13], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_504

theorem s_Q3_adj_p_506 : FcLB (evalCNF [[9, 10], [13, 16], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_507 : FcLB (evalCNF [[14], [9, 10], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_134

theorem s_Q3_adj_p_508 : FcLB (evalCNF [[4, 14], [9, 10], [13, 16], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_506 s_Q3_adj_p_313 s_Q3_adj_p_507 s_Q3_adj_p_317 s_Q3_adj_p_321

theorem s_Q3_adj_p_509 : FcLB (evalCNF [[4, 14], [9, 10], [10, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_508

theorem s_Q3_adj_p_510 : FcLB (evalCNF [[9, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_509

theorem s_Q3_adj_p_511 : FcLB (evalCNF [[12], [9, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_510

theorem s_Q3_adj_p_512 : FcLB (evalCNF [[9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_59

theorem s_Q3_adj_p_513 : FcLB (evalCNF [[9, 10], [15, 17], [4, 14, 15], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_193

theorem s_Q3_adj_p_514 : FcLB (evalCNF [[2], [9, 10], [15, 17], [4, 14, 15], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_513

theorem s_Q3_adj_p_515 : FcLB (evalCNF [[2, 12], [9, 10], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_59

theorem s_Q3_adj_p_516 : FcLB (evalCNF [[12], [9, 10], [10, 16], [16, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_83

theorem s_Q3_adj_p_517 : FcLB (evalCNF [[9, 10], [10, 16], [12, 17], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_518 : FcLB (evalCNF [[2, 12], [9, 10], [10, 16], [12, 17], [16, 17]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_516 s_Q3_adj_p_517

theorem s_Q3_adj_p_519 : FcLB (evalCNF [[2, 12], [9, 10], [10, 16], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_518

theorem s_Q3_adj_p_520 : FcLB (evalCNF [[2, 12], [9, 10], [16, 17], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_519

theorem s_Q3_adj_p_521 : FcLB (evalCNF [[2, 12], [9, 10], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_520

theorem s_Q3_adj_p_522 : FcLB (evalCNF [[2, 12], [4, 15], [16, 17], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_296 s_Q3_adj_p_479 s_Q3_adj_p_299 s_Q3_adj_p_482 s_Q3_adj_p_21

theorem s_Q3_adj_p_523 : FcLB (evalCNF [[10], [2, 12], [4, 15], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_522

theorem s_Q3_adj_p_524 : FcLB (evalCNF [[2, 12], [4, 15], [10, 16], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_522

theorem s_Q3_adj_p_525 : FcLB (evalCNF [[2, 12], [4, 15], [9, 10], [10, 16], [16, 17], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_523 s_Q3_adj_p_524

theorem s_Q3_adj_p_526 : FcLB (evalCNF [[2, 12], [4, 15], [9, 10], [10, 16], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_525

theorem s_Q3_adj_p_527 : FcLB (evalCNF [[4, 14], [9, 10], [16, 17], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_51 s_Q3_adj_p_305 s_Q3_adj_p_55 s_Q3_adj_p_307 s_Q3_adj_p_56

theorem s_Q3_adj_p_528 : FcLB (evalCNF [[12], [4, 14], [9, 10], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_527

theorem s_Q3_adj_p_529 : FcLB (evalCNF [[4, 14], [9, 10], [12, 17], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_527

theorem s_Q3_adj_p_530 : FcLB (evalCNF [[2, 12], [4, 14], [9, 10], [12, 17], [16, 17], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_528 s_Q3_adj_p_529

theorem s_Q3_adj_p_531 : FcLB (evalCNF [[2, 12], [4, 14], [9, 10], [12, 17], [10, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_530

theorem s_Q3_adj_p_532 : FcLB (evalCNF [[2, 12], [13, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_533 : FcLB (evalCNF [[2, 12], [13, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_406

theorem s_Q3_adj_p_534 : FcLB (evalCNF [[15], [2, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_533

theorem s_Q3_adj_p_535 : FcLB (evalCNF [[2, 12], [4, 15], [13, 17], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_275 s_Q3_adj_p_532 s_Q3_adj_p_279 s_Q3_adj_p_534 s_Q3_adj_p_281

theorem s_Q3_adj_p_536 : FcLB (evalCNF [[2, 12], [4, 15], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_535

theorem s_Q3_adj_p_537 : FcLB (evalCNF [[2, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_536

theorem s_Q3_adj_p_538 : FcLB (evalCNF [[10], [2, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_537

theorem s_Q3_adj_p_539 : FcLB (evalCNF [[14, 16], [4, 14, 15], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_183

theorem s_Q3_adj_p_540 : FcLB (evalCNF [[2, 12], [14, 16], [4, 14, 15], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_539

theorem s_Q3_adj_p_541 : FcLB (evalCNF [[9], [2, 12], [14, 16], [4, 14, 15], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_540

theorem s_Q3_adj_p_542 : FcLB (evalCNF [[2, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_485

theorem s_Q3_adj_p_543 : FcLB (evalCNF [[9, 10], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_58

theorem s_Q3_adj_p_544 : FcLB (evalCNF [[2, 12], [9, 10], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_543

theorem s_Q3_adj_p_545 : FcLB (evalCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_491

theorem s_Q3_adj_p_546 : FcLB (evalCNF [[10], [2, 12], [13, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_387

theorem s_Q3_adj_p_547 : FcLB (evalCNF [[2, 12], [10, 14], [13, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_387

theorem s_Q3_adj_p_548 : FcLB (evalCNF [[2, 12], [9, 10], [10, 14], [13, 17], [14, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_546 s_Q3_adj_p_547

theorem s_Q3_adj_p_549 : FcLB (evalCNF [[2, 12], [9, 10], [10, 14], [13, 17], [4, 14, 15], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_548

theorem s_Q3_adj_p_550 : FcLB (evalCNF [[12], [9, 10], [13, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_76

theorem s_Q3_adj_p_551 : FcLB (evalCNF [[2, 12], [9, 10], [12, 15], [13, 16], [14, 15], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_550 s_Q3_adj_p_175

theorem s_Q3_adj_p_552 : FcLB (evalCNF [[2, 12], [9, 10], [12, 15], [13, 16], [4, 14, 15], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_551

theorem s_Q3_adj_p_553 : FcLB (evalCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 13 :=
  have hn : isNormCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 2 false = [[12], [9, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_2 : isNormCNF [[12], [9, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_2 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 2 true = [[9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hr0_4 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 4 false = [[2, 12], [9, 10], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_4 : isNormCNF [[2, 12], [9, 10], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_4 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 4 true = [[2, 12], [9, 10], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_4 : isNormCNF [[2, 12], [9, 10], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 9 false = [[10], [2, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [2, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 9 true = [[2, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[2, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 10 false = [[9], [2, 12], [14, 16], [4, 14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [2, 12], [14, 16], [4, 14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 10 true = [[2, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[2, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 12 false = [[2], [9, 10], [15, 17], [4, 14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[2], [9, 10], [15, 17], [4, 14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 12 true = [[9, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 13 false = [[2, 12], [9, 10], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [9, 10], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 13 true = [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 14 false = [[2, 12], [4, 15], [9, 10], [10, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[2, 12], [4, 15], [9, 10], [10, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 14 true = [[2, 12], [9, 10], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[2, 12], [9, 10], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 15 false = [[2, 12], [4, 14], [9, 10], [12, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[2, 12], [4, 14], [9, 10], [12, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 15 true = [[2, 12], [9, 10], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[2, 12], [9, 10], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 16 false = [[2, 12], [9, 10], [10, 14], [13, 17], [4, 14, 15], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[2, 12], [9, 10], [10, 14], [13, 17], [4, 14, 15], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 16 true = [[2, 12], [9, 10], [4, 14, 15], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[2, 12], [9, 10], [4, 14, 15], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 17 false = [[2, 12], [9, 10], [12, 15], [13, 16], [4, 14, 15], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[2, 12], [9, 10], [12, 15], [13, 16], [4, 14, 15], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 17 true = [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[2, 12], [9, 10], [4, 14, 15], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [2, 4, 9, 10, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km6 hn hn0_2 hr0_2 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_510 rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_Q3_adj_p_512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn1_17 hr0_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_511) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512) (fg_km1_d2 hn hn1_17 hr1_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_512)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521) (fg_km4 hn hn1_4 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_515) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_521)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km6 hn hn0_9 hr0_9 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_537 rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_Q3_adj_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_538) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_542)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km5 hn hn1_12 hr1_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_537 rfl (le_of_ble rfl) s_Q3_adj_p_541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_544) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_545)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531) (fg_km4 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_549) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_541) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_552) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_552)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_544) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_545)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_549) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_514) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_552) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_552)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_544) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_544) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_545) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_545)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_544) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_544) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_545) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_545)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_544) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Q3_adj_p_544) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_545) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_544) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Q3_adj_p_544) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_545) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_552)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_549) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_552) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_526)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_549) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_552) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_531)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_549) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_549) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_552) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_549)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_554 : FcLB (evalCNF [[2, 12], [9, 10], [3, 9, 13], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 15 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_505 s_Q3_adj_p_553

theorem s_Q3_adj_p_555 : FcLB (evalCNF [[2, 12], [9, 10], [3, 9, 13], [4, 14, 15], [10, 14, 16], [12, 15, 17], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_554

theorem s_Q3_adj_p_556 : FcLB (evalCNF [[2, 12], [9, 10], [3, 9, 13], [4, 14, 15], [10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_555

theorem s_Q3_adj_p_557 : FcLB (evalCNF [[2, 12], [9, 10], [3, 9, 13], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_556

theorem s_Q3_adj_p_558 : FcLB (evalCNF [[2, 12], [1, 9, 10], [3, 9, 13], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_557

theorem s_Q3_adj_p_559 : FcLB (evalCNF [[9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_462

theorem s_Q3_adj_p_560 : FcLB (evalCNF [[11], [13, 17], [14, 15], [15, 17]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_147

theorem s_Q3_adj_p_561 : FcLB (evalCNF [[11, 13], [13, 17], [14, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_562 : FcLB (evalCNF [[2, 11], [11, 13], [13, 17], [14, 15], [15, 17]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_560 s_Q3_adj_p_561

theorem s_Q3_adj_p_563 : FcLB (evalCNF [[2, 11], [11, 13], [14, 15], [15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_562

theorem s_Q3_adj_p_564 : FcLB (evalCNF [[10], [2, 11], [11, 13], [14, 15], [15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_563

theorem s_Q3_adj_p_565 : FcLB (evalCNF [[2], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_192

theorem s_Q3_adj_p_566 : FcLB (evalCNF [[2, 11], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_565

theorem s_Q3_adj_p_567 : FcLB (evalCNF [[2, 11], [14, 15], [15, 17], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_563

theorem s_Q3_adj_p_568 : FcLB (evalCNF [[9, 10], [9, 11], [14, 15], [15, 17], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_49

theorem s_Q3_adj_p_569 : FcLB (evalCNF [[2, 11], [9, 10], [9, 11], [14, 15], [15, 17], [16, 17], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_81 s_Q3_adj_p_568

theorem s_Q3_adj_p_570 : FcLB (evalCNF [[2, 11], [9, 10], [10, 16], [9, 11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_196

theorem s_Q3_adj_p_571 : FcLB (evalCNF [[15], [2, 11], [9, 10], [10, 16], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_570

theorem s_Q3_adj_p_572 : FcLB (evalCNF [[2, 11], [9, 10], [13, 16], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_129 s_Q3_adj_p_417 s_Q3_adj_p_135 s_Q3_adj_p_420 s_Q3_adj_p_136

theorem s_Q3_adj_p_573 : FcLB (evalCNF [[2, 11], [9, 10], [9, 11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_572

theorem s_Q3_adj_p_574 : FcLB (evalCNF [[2, 11], [9, 10], [15, 17], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_573

theorem s_Q3_adj_p_575 : FcLB (evalCNF [[2, 11], [9, 10], [10, 16], [13, 16], [9, 11, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_125 s_Q3_adj_p_126

theorem s_Q3_adj_p_576 : FcLB (evalCNF [[2, 11], [9, 10], [13, 16], [9, 11, 13], [10, 14, 16]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_575 s_Q3_adj_p_572

theorem s_Q3_adj_p_577 : FcLB (evalCNF [[2, 11], [9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_576

theorem s_Q3_adj_p_578 : FcLB (evalCNF [[9, 10], [10, 14], [13, 17], [14, 15], [15, 17], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_461

theorem s_Q3_adj_p_579 : FcLB (evalCNF [[2, 11], [9, 10], [10, 14], [13, 17], [14, 15], [15, 17], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_578

theorem s_Q3_adj_p_580 : FcLB (evalCNF [[15], [2, 11], [9, 10], [13, 16], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_576

theorem s_Q3_adj_p_581 : FcLB (evalCNF [[2, 11], [9, 10], [9, 11], [10, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_96 s_Q3_adj_p_97

theorem s_Q3_adj_p_582 : FcLB (evalCNF [[2, 11], [9, 10], [9, 11], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_581

theorem s_Q3_adj_p_583 : FcLB (evalCNF [[2, 11], [9, 10], [14, 15], [9, 11, 13], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_582

theorem s_Q3_adj_p_584 : FcLB (evalCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 12 :=
  have hn : isNormCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_2 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 2 false = [[11], [9, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_2 : isNormCNF [[11], [9, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_2 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 2 true = [[9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hr0_9 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 9 false = [[10], [2, 11], [11, 13], [14, 15], [15, 17], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [2, 11], [11, 13], [14, 15], [15, 17], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 9 true = [[2, 11], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[2, 11], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 10 false = [[9], [2, 11], [14, 15], [14, 16], [15, 17], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [2, 11], [14, 15], [14, 16], [15, 17], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 10 true = [[2, 11], [14, 15], [15, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[2, 11], [14, 15], [15, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 11 false = [[2], [9, 10], [9, 13], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[2], [9, 10], [9, 13], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 11 true = [[9, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 13 false = [[2, 11], [9, 10], [9, 11], [14, 15], [15, 17], [16, 17], [10, 14, 16]] := rfl
  have hn0_13 : isNormCNF [[2, 11], [9, 10], [9, 11], [14, 15], [15, 17], [16, 17], [10, 14, 16]] = true := rfl
  have hr1_13 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 13 true = [[2, 11], [9, 10], [14, 15], [15, 17], [10, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[2, 11], [9, 10], [14, 15], [15, 17], [10, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 14 false = [[15], [2, 11], [9, 10], [10, 16], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [2, 11], [9, 10], [10, 16], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 14 true = [[2, 11], [9, 10], [15, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[2, 11], [9, 10], [15, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 15 false = [[14], [17], [2, 11], [9, 10], [9, 11, 13]] := rfl
  have hn0_15 : isNormCNF [[14], [17], [2, 11], [9, 10], [9, 11, 13]] = true := rfl
  have hr1_15 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 15 true = [[2, 11], [9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[2, 11], [9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 16 false = [[2, 11], [9, 10], [10, 14], [13, 17], [14, 15], [15, 17], [9, 11, 13]] := rfl
  have hn0_16 : isNormCNF [[2, 11], [9, 10], [10, 14], [13, 17], [14, 15], [15, 17], [9, 11, 13]] = true := rfl
  have hr1_16 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 16 true = [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13]] := rfl
  have hn1_16 : isNormCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13]] = true := rfl
  have hr0_17 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 17 false = [[15], [2, 11], [9, 10], [13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[15], [2, 11], [9, 10], [13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[2, 11], [9, 10], [14, 15], [15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 17 true = [[2, 11], [9, 10], [14, 15], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[2, 11], [9, 10], [14, 15], [9, 11, 13], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [2, 9, 10, 11, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km4 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_Q3_adj_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn1_17 hr0_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559) (fg_km1_d2 hn hn1_17 hr1_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_559)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_564) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_566)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_571) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_574) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_577) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_577) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_579) (fg_km4 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_579) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_580) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_583) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_567)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_571) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km3 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_579) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_474) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_580) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_583)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_571) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km3 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_579) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_569) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_580) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_583)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_571) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_571) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_574) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_571) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_571) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_574) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_571) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_571) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_574) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_574)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_Q3_adj_p_579) (fg_km3 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_577) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_577) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_580) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_583) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_577) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_577)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_579) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_579) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_580) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_583)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_585 : FcLB (evalCNF [[2, 11], [14, 15], [15, 17], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_584

theorem s_Q3_adj_p_586 : FcLB (evalCNF [[2, 11], [9, 10], [14, 15], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_78

theorem s_Q3_adj_p_587 : FcLB (evalCNF [[11], [13, 16], [14, 15], [14, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_167

theorem s_Q3_adj_p_588 : FcLB (evalCNF [[2, 11], [11, 13], [13, 16], [14, 15], [14, 16]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_587 s_Q3_adj_p_209

theorem s_Q3_adj_p_589 : FcLB (evalCNF [[2, 11], [11, 13], [14, 15], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_588

theorem s_Q3_adj_p_590 : FcLB (evalCNF [[2, 11], [11, 13], [14, 15], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_589

theorem s_Q3_adj_p_591 : FcLB (evalCNF [[2, 11], [14, 15], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_590

theorem s_Q3_adj_p_592 : FcLB (evalCNF [[11], [1, 10], [13, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_253

theorem s_Q3_adj_p_593 : FcLB (evalCNF [[1, 10], [11, 13], [13, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_253

theorem s_Q3_adj_p_594 : FcLB (evalCNF [[1, 10], [2, 11], [11, 13], [13, 16], [14, 15], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_592 s_Q3_adj_p_593

theorem s_Q3_adj_p_595 : FcLB (evalCNF [[1, 10], [2, 11], [11, 13], [14, 15], [10, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_594

theorem s_Q3_adj_p_596 : FcLB (evalCNF [[14], [1, 9], [2, 11], [13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_421

theorem s_Q3_adj_p_597 : FcLB (evalCNF [[1, 9], [2, 11], [13, 16], [14, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_421

theorem s_Q3_adj_p_598 : FcLB (evalCNF [[1, 9], [2, 11], [13, 16], [14, 15], [14, 16], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_596 s_Q3_adj_p_597

theorem s_Q3_adj_p_599 : FcLB (evalCNF [[1, 9], [2, 11], [14, 15], [14, 16], [9, 11, 13], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_598

theorem s_Q3_adj_p_600 : FcLB (evalCNF [[14, 15], [1, 9, 10], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_254

theorem s_Q3_adj_p_601 : FcLB (evalCNF [[11], [14, 15], [1, 9, 10], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_600

theorem s_Q3_adj_p_602 : FcLB (evalCNF [[14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_78

theorem s_Q3_adj_p_603 : FcLB (evalCNF [[9, 13], [14, 15], [1, 9, 10], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_189

theorem s_Q3_adj_p_604 : FcLB (evalCNF [[2], [9, 13], [14, 15], [1, 9, 10], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_603

theorem s_Q3_adj_p_605 : FcLB (evalCNF [[11], [9, 10], [14, 15], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_57

theorem s_Q3_adj_p_606 : FcLB (evalCNF [[2, 11], [9, 10], [9, 11], [14, 15], [16, 17], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_605 s_Q3_adj_p_82

theorem s_Q3_adj_p_607 : FcLB (evalCNF [[2, 11], [9, 11], [14, 15], [16, 17], [1, 9, 10], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_606

theorem s_Q3_adj_p_608 : FcLB (evalCNF [[2, 11], [10, 16], [1, 9, 10], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_570

theorem s_Q3_adj_p_609 : FcLB (evalCNF [[15], [2, 11], [10, 16], [1, 9, 10], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_608

theorem s_Q3_adj_p_610 : FcLB (evalCNF [[2, 11], [1, 9, 10], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_422

theorem s_Q3_adj_p_611 : FcLB (evalCNF [[14], [2, 11], [1, 9, 10], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_610

theorem s_Q3_adj_p_612 : FcLB (evalCNF [[2, 11], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_577

theorem s_Q3_adj_p_613 : FcLB (evalCNF [[2, 11], [9, 10], [13, 17], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_113 s_Q3_adj_p_405 s_Q3_adj_p_119 s_Q3_adj_p_408 s_Q3_adj_p_120

theorem s_Q3_adj_p_614 : FcLB (evalCNF [[14], [2, 11], [9, 10], [13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_613

theorem s_Q3_adj_p_615 : FcLB (evalCNF [[2, 11], [9, 10], [10, 14], [13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_613

theorem s_Q3_adj_p_616 : FcLB (evalCNF [[2, 11], [9, 10], [10, 14], [13, 17], [14, 15], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_614 s_Q3_adj_p_615

theorem s_Q3_adj_p_617 : FcLB (evalCNF [[2, 11], [10, 14], [13, 17], [14, 15], [1, 9, 10], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_616

theorem s_Q3_adj_p_618 : FcLB (evalCNF [[2, 11], [9, 10], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_77

theorem s_Q3_adj_p_619 : FcLB (evalCNF [[2, 11], [13, 16], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_618

theorem s_Q3_adj_p_620 : FcLB (evalCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_583

theorem s_Q3_adj_p_621 : FcLB (evalCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 13 :=
  have hn : isNormCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 1 false = [[2, 11], [9, 10], [14, 15], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hr1_1 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 1 true = [[2, 11], [14, 15], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [14, 15], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_2 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 2 false = [[11], [14, 15], [1, 9, 10], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_2 : isNormCNF [[11], [14, 15], [1, 9, 10], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_2 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 2 true = [[14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_2 : isNormCNF [[14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 9 false = [[1, 10], [2, 11], [11, 13], [14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [2, 11], [11, 13], [14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 9 true = [[2, 11], [14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[2, 11], [14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 10 false = [[1, 9], [2, 11], [14, 15], [14, 16], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [2, 11], [14, 15], [14, 16], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 10 true = [[2, 11], [14, 15], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[2, 11], [14, 15], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 11 false = [[2], [9, 13], [14, 15], [1, 9, 10], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[2], [9, 13], [14, 15], [1, 9, 10], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 11 true = [[14, 15], [1, 9, 10], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[14, 15], [1, 9, 10], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 13 false = [[2, 11], [9, 11], [14, 15], [16, 17], [1, 9, 10], [10, 14, 16]] := rfl
  have hn0_13 : isNormCNF [[2, 11], [9, 11], [14, 15], [16, 17], [1, 9, 10], [10, 14, 16]] = true := rfl
  have hr1_13 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 13 true = [[2, 11], [14, 15], [1, 9, 10], [10, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[2, 11], [14, 15], [1, 9, 10], [10, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 14 false = [[15], [2, 11], [10, 16], [1, 9, 10], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [2, 11], [10, 16], [1, 9, 10], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 14 true = [[2, 11], [1, 9, 10], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[2, 11], [1, 9, 10], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 15 false = [[14], [2, 11], [1, 9, 10], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [2, 11], [1, 9, 10], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 15 true = [[2, 11], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[2, 11], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 16 false = [[2, 11], [10, 14], [13, 17], [14, 15], [1, 9, 10], [9, 11, 13]] := rfl
  have hn0_16 : isNormCNF [[2, 11], [10, 14], [13, 17], [14, 15], [1, 9, 10], [9, 11, 13]] = true := rfl
  have hr1_16 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 16 true = [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13]] := rfl
  have hn1_16 : isNormCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13]] = true := rfl
  have hr0_17 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 17 false = [[2, 11], [13, 16], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[2, 11], [13, 16], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 17 true = [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[2, 11], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [1, 2, 9, 10, 11, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_586) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_591)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km6 hn hn0_2 hr0_2 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_600 rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_Q3_adj_p_602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn1_17 hr0_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_601) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602) (fg_km1_d2 hn hn1_17 hr1_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_602)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_611) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_617) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_595) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_619) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_620)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_611) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_617) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_599) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_619) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_620)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km5 hn hn1_14 hr1_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_600 rfl (le_of_ble rfl) s_Q3_adj_p_604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_611) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_617) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_604) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_619) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_620)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_611) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_617) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_Q3_adj_p_619) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_607)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km5 hn hn0_15 hr1_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_610 rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_Q3_adj_p_612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_617) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_609) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_619) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_620)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_611) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_611) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_612) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_611) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_611) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_612) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_612)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_617) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_617) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_Q3_adj_p_619) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_617)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_622 : FcLB (evalCNF [[2, 11], [14, 15], [1, 9, 10], [6, 15, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 15 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_585 s_Q3_adj_p_621

theorem s_Q3_adj_p_623 : FcLB (evalCNF [[2, 11], [14, 15], [1, 9, 10], [6, 15, 17], [9, 11, 13], [10, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_622

theorem s_Q3_adj_p_624 : FcLB (evalCNF [[2, 11], [14, 15], [1, 9, 10], [6, 15, 17], [9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_623

theorem s_Q3_adj_p_625 : FcLB (evalCNF [[2, 11], [1, 9, 10], [4, 14, 15], [6, 15, 17], [9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_624

theorem s_Q3_adj_p_626 : FcLB (evalCNF [[2, 11], [1, 9, 10], [4, 14, 15], [6, 15, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_625

theorem s_Q3_adj_p_627 : FcLB (evalCNF [[9, 10], [2, 11, 12], [4, 14, 15], [9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_203

theorem s_Q3_adj_p_628 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_627

theorem s_Q3_adj_p_629 : FcLB (evalCNF [[4, 15], [7, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_630 : FcLB (evalCNF [[2, 12], [7, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_631 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_Q3_adj_p_632 : FcLB (evalCNF [[7, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_631

theorem s_Q3_adj_p_633 : FcLB (evalCNF [[4], [7, 17]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_632

theorem s_Q3_adj_p_634 : FcLB (evalCNF [[4, 15], [7, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_633

theorem s_Q3_adj_p_635 : FcLB (evalCNF [[12], [4, 15], [7, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_634

theorem s_Q3_adj_p_636 : FcLB (evalCNF [[2], [7, 17]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_632

theorem s_Q3_adj_p_637 : FcLB (evalCNF [[2, 12], [7, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_636

theorem s_Q3_adj_p_638 : FcLB (evalCNF [[15], [2, 12], [7, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_637

theorem s_Q3_adj_p_639 : FcLB (evalCNF [[15], [7, 17]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_632

theorem s_Q3_adj_p_640 : FcLB (evalCNF [[12], [15], [7, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_639

theorem s_Q3_adj_p_641 : FcLB (evalCNF [[2, 12], [4, 15], [7, 17], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_629 s_Q3_adj_p_630 s_Q3_adj_p_635 s_Q3_adj_p_638 s_Q3_adj_p_640

theorem s_Q3_adj_p_642 : FcLB (evalCNF [[2, 12], [4, 15], [7, 16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_641

theorem s_Q3_adj_p_643 : FcLB (evalCNF [[2, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_642

theorem s_Q3_adj_p_644 : FcLB (evalCNF [[10], [2, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_643

theorem s_Q3_adj_p_645 : FcLB (evalCNF [[2, 12], [14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_484

theorem s_Q3_adj_p_646 : FcLB (evalCNF [[2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_645

theorem s_Q3_adj_p_647 : FcLB (evalCNF [[12, 15], [14, 15], [14, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_648 : FcLB (evalCNF [[14, 15], [14, 16], [12, 15, 17]]) 5 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_647

theorem s_Q3_adj_p_649 : FcLB (evalCNF [[14, 15], [14, 16], [7, 16, 17], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_8 s_Q3_adj_p_648

theorem s_Q3_adj_p_650 : FcLB (evalCNF [[14, 16], [4, 14, 15], [7, 16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_649

theorem s_Q3_adj_p_651 : FcLB (evalCNF [[2, 12], [14, 16], [4, 14, 15], [7, 16, 17], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_650

theorem s_Q3_adj_p_652 : FcLB (evalCNF [[1], [2, 12], [14, 16], [4, 14, 15], [7, 16, 17], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_651

theorem s_Q3_adj_p_653 : FcLB (evalCNF [[4, 14], [7, 16], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_654 : FcLB (evalCNF [[1, 10], [7, 16], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_655 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_Q3_adj_p_656 : FcLB (evalCNF [[7, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_655

theorem s_Q3_adj_p_657 : FcLB (evalCNF [[4], [7, 16]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_656

theorem s_Q3_adj_p_658 : FcLB (evalCNF [[4, 14], [7, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_657

theorem s_Q3_adj_p_659 : FcLB (evalCNF [[10], [4, 14], [7, 16]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_658

theorem s_Q3_adj_p_660 : FcLB (evalCNF [[1], [7, 16]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_656

theorem s_Q3_adj_p_661 : FcLB (evalCNF [[1, 10], [7, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_660

theorem s_Q3_adj_p_662 : FcLB (evalCNF [[14], [1, 10], [7, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_661

theorem s_Q3_adj_p_663 : FcLB (evalCNF [[14], [7, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_656

theorem s_Q3_adj_p_664 : FcLB (evalCNF [[10], [14], [7, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_663

theorem s_Q3_adj_p_665 : FcLB (evalCNF [[1, 10], [4, 14], [7, 16], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_653 s_Q3_adj_p_654 s_Q3_adj_p_659 s_Q3_adj_p_662 s_Q3_adj_p_664

theorem s_Q3_adj_p_666 : FcLB (evalCNF [[1, 10], [4, 14], [7, 16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_665

theorem s_Q3_adj_p_667 : FcLB (evalCNF [[1, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_666

theorem s_Q3_adj_p_668 : FcLB (evalCNF [[12], [1, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_667

theorem s_Q3_adj_p_669 : FcLB (evalCNF [[1, 10], [14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_245

theorem s_Q3_adj_p_670 : FcLB (evalCNF [[1, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_669

theorem s_Q3_adj_p_671 : FcLB (evalCNF [[10, 14], [14, 15], [15, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_672 : FcLB (evalCNF [[14, 15], [15, 17], [10, 14, 16]]) 5 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_671

theorem s_Q3_adj_p_673 : FcLB (evalCNF [[14, 15], [15, 17], [7, 16, 17], [10, 14, 16]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_48 s_Q3_adj_p_672

theorem s_Q3_adj_p_674 : FcLB (evalCNF [[15, 17], [4, 14, 15], [7, 16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_673

theorem s_Q3_adj_p_675 : FcLB (evalCNF [[1, 10], [15, 17], [4, 14, 15], [7, 16, 17], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_674

theorem s_Q3_adj_p_676 : FcLB (evalCNF [[2], [1, 10], [15, 17], [4, 14, 15], [7, 16, 17], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_675

theorem s_Q3_adj_p_677 : FcLB (evalCNF [[1, 10], [2, 12], [14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_645

theorem s_Q3_adj_p_678 : FcLB (evalCNF [[2, 12], [12, 17], [16, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_679 : FcLB (evalCNF [[10], [2, 12], [12, 17], [16, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_678

theorem s_Q3_adj_p_680 : FcLB (evalCNF [[2, 12], [10, 16], [12, 17], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_681 : FcLB (evalCNF [[1, 10], [2, 12], [10, 16], [12, 17], [16, 17]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_679 s_Q3_adj_p_680

theorem s_Q3_adj_p_682 : FcLB (evalCNF [[1, 10], [2, 12], [10, 16], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_681

theorem s_Q3_adj_p_683 : FcLB (evalCNF [[1, 10], [2, 12], [16, 17], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_682

theorem s_Q3_adj_p_684 : FcLB (evalCNF [[1, 10], [2, 12], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_683

theorem s_Q3_adj_p_685 : FcLB (evalCNF [[1, 10], [2, 12], [4, 15], [10, 16], [16, 17], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_523 s_Q3_adj_p_524

theorem s_Q3_adj_p_686 : FcLB (evalCNF [[1, 10], [2, 12], [4, 15], [10, 16], [7, 16, 17], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_685

theorem s_Q3_adj_p_687 : FcLB (evalCNF [[1, 10], [2, 12], [4, 14], [12, 17], [16, 17], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_309 s_Q3_adj_p_310

theorem s_Q3_adj_p_688 : FcLB (evalCNF [[1, 10], [2, 12], [4, 14], [12, 17], [7, 16, 17], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_687

theorem s_Q3_adj_p_689 : FcLB (evalCNF [[2, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_484

theorem s_Q3_adj_p_690 : FcLB (evalCNF [[1, 10], [2, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_689

theorem s_Q3_adj_p_691 : FcLB (evalCNF [[2, 12], [12, 15], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_692 : FcLB (evalCNF [[10], [2, 12], [12, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_691

theorem s_Q3_adj_p_693 : FcLB (evalCNF [[2, 12], [10, 14], [12, 15], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_694 : FcLB (evalCNF [[1, 10], [2, 12], [10, 14], [12, 15], [14, 15]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_692 s_Q3_adj_p_693

theorem s_Q3_adj_p_695 : FcLB (evalCNF [[1, 10], [2, 12], [10, 14], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_694

theorem s_Q3_adj_p_696 : FcLB (evalCNF [[1, 10], [2, 12], [14, 15], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_695

theorem s_Q3_adj_p_697 : FcLB (evalCNF [[1, 10], [2, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_696

theorem s_Q3_adj_p_698 : FcLB (evalCNF [[7, 17], [14, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_699 : FcLB (evalCNF [[14], [7, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_632

theorem s_Q3_adj_p_700 : FcLB (evalCNF [[7, 17], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_699

theorem s_Q3_adj_p_701 : FcLB (evalCNF [[12], [7, 17], [14, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_700

theorem s_Q3_adj_p_702 : FcLB (evalCNF [[2, 12], [7, 17], [14, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_698 s_Q3_adj_p_383 s_Q3_adj_p_701 s_Q3_adj_p_386 s_Q3_adj_p_42

theorem s_Q3_adj_p_703 : FcLB (evalCNF [[10], [2, 12], [7, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_702

theorem s_Q3_adj_p_704 : FcLB (evalCNF [[2, 12], [7, 17], [10, 14], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_702

theorem s_Q3_adj_p_705 : FcLB (evalCNF [[1, 10], [2, 12], [7, 17], [10, 14], [14, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_703 s_Q3_adj_p_704

theorem s_Q3_adj_p_706 : FcLB (evalCNF [[1, 10], [2, 12], [7, 17], [10, 14], [4, 14, 15], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_705

theorem s_Q3_adj_p_707 : FcLB (evalCNF [[7, 16], [14, 15], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_708 : FcLB (evalCNF [[7, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_663

theorem s_Q3_adj_p_709 : FcLB (evalCNF [[10], [7, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_708

theorem s_Q3_adj_p_710 : FcLB (evalCNF [[1, 10], [7, 16], [14, 15], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_707 s_Q3_adj_p_249 s_Q3_adj_p_709 s_Q3_adj_p_252 s_Q3_adj_p_75

theorem s_Q3_adj_p_711 : FcLB (evalCNF [[12], [1, 10], [7, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_710

theorem s_Q3_adj_p_712 : FcLB (evalCNF [[1, 10], [7, 16], [12, 15], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_710

theorem s_Q3_adj_p_713 : FcLB (evalCNF [[1, 10], [2, 12], [7, 16], [12, 15], [14, 15], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_711 s_Q3_adj_p_712

theorem s_Q3_adj_p_714 : FcLB (evalCNF [[1, 10], [2, 12], [7, 16], [12, 15], [4, 14, 15], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_713

theorem s_Q3_adj_p_715 : FcLB (evalCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 13 :=
  have hn : isNormCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 1 false = [[10], [2, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]] := rfl
  have hn0_1 : isNormCNF [[10], [2, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 1 true = [[2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hr0_2 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 2 false = [[12], [1, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]] := rfl
  have hn0_2 : isNormCNF [[12], [1, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]] = true := rfl
  have hr1_2 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 2 true = [[1, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_2 : isNormCNF [[1, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_4 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 4 false = [[1, 10], [2, 12], [14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hn0_4 : isNormCNF [[1, 10], [2, 12], [14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr1_4 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 4 true = [[1, 10], [2, 12], [7, 16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_4 : isNormCNF [[1, 10], [2, 12], [7, 16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_7 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 7 false = [[1, 10], [2, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn0_7 : isNormCNF [[1, 10], [2, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 7 true = [[1, 10], [2, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [2, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 10 false = [[1], [2, 12], [14, 16], [4, 14, 15], [7, 16, 17], [12, 15, 17]] := rfl
  have hn0_10 : isNormCNF [[1], [2, 12], [14, 16], [4, 14, 15], [7, 16, 17], [12, 15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 10 true = [[2, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[2, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 12 false = [[2], [1, 10], [15, 17], [4, 14, 15], [7, 16, 17], [10, 14, 16]] := rfl
  have hn0_12 : isNormCNF [[2], [1, 10], [15, 17], [4, 14, 15], [7, 16, 17], [10, 14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 12 true = [[1, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 14 false = [[1, 10], [2, 12], [4, 15], [10, 16], [7, 16, 17], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[1, 10], [2, 12], [4, 15], [10, 16], [7, 16, 17], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 14 true = [[1, 10], [2, 12], [7, 16, 17], [12, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [2, 12], [7, 16, 17], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 15 false = [[1, 10], [2, 12], [4, 14], [12, 17], [7, 16, 17], [10, 14, 16]] := rfl
  have hn0_15 : isNormCNF [[1, 10], [2, 12], [4, 14], [12, 17], [7, 16, 17], [10, 14, 16]] = true := rfl
  have hr1_15 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 15 true = [[1, 10], [2, 12], [7, 16, 17], [10, 14, 16]] := rfl
  have hn1_15 : isNormCNF [[1, 10], [2, 12], [7, 16, 17], [10, 14, 16]] = true := rfl
  have hr0_16 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 16 false = [[1, 10], [2, 12], [7, 17], [10, 14], [4, 14, 15], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 10], [2, 12], [7, 17], [10, 14], [4, 14, 15], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 16 true = [[1, 10], [2, 12], [4, 14, 15], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[1, 10], [2, 12], [4, 14, 15], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 17 false = [[1, 10], [2, 12], [7, 16], [12, 15], [4, 14, 15], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[1, 10], [2, 12], [7, 16], [12, 15], [4, 14, 15], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 17 true = [[1, 10], [2, 12], [4, 14, 15], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[1, 10], [2, 12], [4, 14, 15], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 7, 10, 12, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km6 hn hn0_1 hr0_1 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_643 rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_Q3_adj_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_644) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_646)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km6 hn hn0_2 hr0_2 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_667 rfl (le_of_ble rfl) s_Q3_adj_p_676) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_Q3_adj_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn1_17 hr0_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_668) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670) (fg_km1_d2 hn hn1_17 hr1_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_670)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684) (fg_km4 hn hn1_4 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_677) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_684)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_697) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_697) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_697) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d2 hn hn0_15 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_697) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d2 hn hn0_16 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_697) (fg_km4 hn hn1_7 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_690) (fg_km1_d2 hn hn0_17 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_697) (fg_km4 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_714)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_676) (fg_km5 hn hn1_12 hr1_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_643 rfl (le_of_ble rfl) s_Q3_adj_p_652)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688) (fg_km4 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_706) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_652) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_714) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_714)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_676) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_676) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_676) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_676) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_676) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_676) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_706) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_676) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_676) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_714) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_714)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_706) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_714) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_686)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_706) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_714) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_688)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_706) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_706) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_714) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_706)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_716 : FcLB (evalCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [6, 12, 15, 17]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_715

theorem s_Q3_adj_p_717 : FcLB (evalCNF [[1, 10], [2, 12], [4, 14, 15], [7, 16, 17], [5, 10, 14, 16], [6, 12, 15, 17]]) 15 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_716

theorem s_Q3_adj_p_718 : FcLB (evalCNF [[1, 10], [2, 12], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_717

theorem s_Q3_adj_p_719 : FcLB (evalCNF [[1, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_718

theorem s_Q3_adj_p_720 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_719

theorem s_Q3_adj_p_721 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_107

theorem s_Q3_adj_p_722 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_721

theorem s_Q3_adj_p_723 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_23

theorem s_Q3_adj_p_724 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_723

theorem s_Q3_adj_p_725 : FcLB (evalCNF [[9, 10], [10, 16], [11, 12], [12, 17], [16, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_290 s_Q3_adj_p_291

theorem s_Q3_adj_p_726 : FcLB (evalCNF [[9, 10], [10, 16], [11, 12], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_725

theorem s_Q3_adj_p_727 : FcLB (evalCNF [[9, 10], [11, 12], [16, 17], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_726

theorem s_Q3_adj_p_728 : FcLB (evalCNF [[9, 10], [11, 12], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_727

theorem s_Q3_adj_p_729 : FcLB (evalCNF [[4, 15], [9, 10], [10, 16], [11, 12], [16, 17], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_301 s_Q3_adj_p_302

theorem s_Q3_adj_p_730 : FcLB (evalCNF [[4, 15], [9, 10], [10, 16], [11, 12], [7, 16, 17], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_729

theorem s_Q3_adj_p_731 : FcLB (evalCNF [[4, 14], [9, 10], [11, 12], [12, 17], [16, 17], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_528 s_Q3_adj_p_529

theorem s_Q3_adj_p_732 : FcLB (evalCNF [[4, 14], [9, 10], [11, 12], [12, 17], [7, 16, 17], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_731

theorem s_Q3_adj_p_733 : FcLB (evalCNF [[9, 10], [11, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_723

theorem s_Q3_adj_p_734 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_157

theorem s_Q3_adj_p_735 : FcLB (evalCNF [[9, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_734

theorem s_Q3_adj_p_736 : FcLB (evalCNF [[7, 17], [11, 12], [14, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_30 s_Q3_adj_p_698 s_Q3_adj_p_40 s_Q3_adj_p_701 s_Q3_adj_p_42

theorem s_Q3_adj_p_737 : FcLB (evalCNF [[10], [7, 17], [11, 12], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_736

theorem s_Q3_adj_p_738 : FcLB (evalCNF [[7, 17], [10, 14], [11, 12], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_736

theorem s_Q3_adj_p_739 : FcLB (evalCNF [[7, 17], [9, 10], [10, 14], [11, 12], [14, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_737 s_Q3_adj_p_738

theorem s_Q3_adj_p_740 : FcLB (evalCNF [[7, 17], [9, 10], [10, 14], [11, 12], [4, 14, 15], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_739

theorem s_Q3_adj_p_741 : FcLB (evalCNF [[7, 16], [9, 10], [14, 15], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_65 s_Q3_adj_p_707 s_Q3_adj_p_73 s_Q3_adj_p_709 s_Q3_adj_p_75

theorem s_Q3_adj_p_742 : FcLB (evalCNF [[12], [7, 16], [9, 10], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_741

theorem s_Q3_adj_p_743 : FcLB (evalCNF [[7, 16], [9, 10], [12, 15], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_741

theorem s_Q3_adj_p_744 : FcLB (evalCNF [[7, 16], [9, 10], [11, 12], [12, 15], [14, 15], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_742 s_Q3_adj_p_743

theorem s_Q3_adj_p_745 : FcLB (evalCNF [[7, 16], [9, 10], [11, 12], [12, 15], [4, 14, 15], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_744

theorem s_Q3_adj_p_746 : FcLB (evalCNF [[7, 17], [11, 12], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_747 : FcLB (evalCNF [[4, 15], [11, 12], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_748 : FcLB (evalCNF [[11], [7, 17]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_632

theorem s_Q3_adj_p_749 : FcLB (evalCNF [[7, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_748

end FcKernel.Certs
