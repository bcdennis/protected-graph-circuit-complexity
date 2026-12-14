import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c11
import FcKernel.Certs.K5_p_c12
import FcKernel.Certs.K5_p_c13
import FcKernel.Certs.K5_p_c14
import FcKernel.Certs.K5_p_c15
import FcKernel.Certs.K5_p_c24
import FcKernel.Certs.K5_p_c25
import FcKernel.Certs.K5_p_c26
import FcKernel.Certs.K5_p_c28
import FcKernel.Certs.K5_p_c29
import FcKernel.Certs.K5_p_c34
import FcKernel.Certs.K5_p_c36

namespace FcKernel.Certs

theorem s_K5_p_9250 : FcLB (evalCNF [[5, 9], [5, 6, 8], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9249

theorem s_K5_p_9251 : FcLB (evalCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]]) 10 :=
  have hn : isNormCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 5 false = [[9], [6, 8], [12, 14], [8, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[9], [6, 8], [12, 14], [8, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 5 true = [[12, 14], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hr0_6 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 6 false = [[5, 8], [5, 9], [12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [5, 9], [12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 6 true = [[5, 9], [12, 14], [8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 9], [12, 14], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 8 false = [[5, 6], [5, 9], [12, 14], [13, 14], [6, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [5, 9], [12, 14], [13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 8 true = [[5, 9], [12, 14], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 9 false = [[5], [12, 14], [6, 12, 13], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[5], [12, 14], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 9 true = [[12, 14], [5, 6, 8], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[12, 14], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 12 false = [[14], [5, 9], [5, 6, 8], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[14], [5, 9], [5, 6, 8], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 12 true = [[5, 9], [5, 6, 8], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 9], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 13 false = [[5, 9], [8, 14], [12, 14], [5, 6, 8], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[5, 9], [8, 14], [12, 14], [5, 6, 8], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 13 true = [[5, 9], [12, 14], [5, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[5, 9], [12, 14], [5, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 14 false = [[12], [5, 9], [8, 13], [5, 6, 8]] := rfl
  have hn0_14 : isNormCNF [[12], [5, 9], [8, 13], [5, 6, 8]] = true := rfl
  have hr1_14 : restrictCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] 14 true = [[5, 9], [5, 6, 8], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 9], [5, 6, 8], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9242) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9242) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_9242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km5 hn hn1_9 hr0_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3680 rfl (le_of_ble rfl) s_K5_p_9242) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9242) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km5 hn hn1_12 hr0_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3680 rfl (le_of_ble rfl) s_K5_p_9242) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9242) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9242) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9242)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3680 rfl (le_of_ble rfl) s_K5_p_9242) (fg_km2_d2 hn hn0_5 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9246) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9242) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9242)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km3 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9246)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km3 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9232) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9246)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km5 hn hn1_12 hr1_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9248 rfl (le_of_ble rfl) s_K5_p_563)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km5 hn hn0_14 hr1_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9248 rfl (le_of_ble rfl) s_K5_p_563) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9246)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km5 hn hn0_14 hr1_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9250 rfl (le_of_ble rfl) s_K5_p_9243) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9246)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9246)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9252 : FcLB (evalCNF [[5, 6, 8], [6, 9, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_207

theorem s_K5_p_9253 : FcLB (evalCNF [[6, 9], [8, 14], [10, 14], [5, 6, 8], [5, 9, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_115

theorem s_K5_p_9254 : FcLB (evalCNF [[10], [8, 13], [5, 6, 8], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9214

theorem s_K5_p_9255 : FcLB (evalCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]]) 10 :=
  have hn : isNormCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 5 false = [[6, 8], [9, 10], [10, 14], [6, 9, 13], [8, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 5 true = [[10, 14], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[10, 14], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 6 false = [[5, 8], [9, 13], [10, 14], [5, 9, 10], [8, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [9, 13], [10, 14], [5, 9, 10], [8, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 6 true = [[10, 14], [5, 9, 10], [8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[10, 14], [5, 9, 10], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 8 false = [[5, 6], [10, 14], [13, 14], [5, 9, 10], [6, 9, 13]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [10, 14], [13, 14], [5, 9, 10], [6, 9, 13]] = true := rfl
  have hr1_8 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 8 true = [[10, 14], [5, 9, 10], [6, 9, 13]] := rfl
  have hn1_8 : isNormCNF [[10, 14], [5, 9, 10], [6, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 9 false = [[5, 10], [6, 13], [10, 14], [5, 6, 8], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 10], [6, 13], [10, 14], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 9 true = [[10, 14], [5, 6, 8], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[10, 14], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 10 false = [[14], [5, 9], [5, 6, 8], [6, 9, 13]] := rfl
  have hn0_10 : isNormCNF [[14], [5, 9], [5, 6, 8], [6, 9, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 10 true = [[5, 6, 8], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 6, 8], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 13 false = [[6, 9], [8, 14], [10, 14], [5, 6, 8], [5, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[6, 9], [8, 14], [10, 14], [5, 6, 8], [5, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 13 true = [[10, 14], [5, 6, 8], [5, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[10, 14], [5, 6, 8], [5, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 14 false = [[10], [8, 13], [5, 6, 8], [6, 9, 13]] := rfl
  have hn0_14 : isNormCNF [[10], [8, 13], [5, 6, 8], [6, 9, 13]] = true := rfl
  have hr1_14 : restrictCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] 14 true = [[5, 6, 8], [5, 9, 10], [6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 6, 8], [5, 9, 10], [6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 9, 10, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9233) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km2_d2 hn hn1_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9200)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9233) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_776)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_776)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_776)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_776) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9200)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9233) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9233) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9233) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9233) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9233) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9233) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9233) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9233) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9200)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_575)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9200)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9252) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9243) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9252) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9252)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9200)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9256 : FcLB (evalCNF [[5, 9, 10], [6, 9, 12], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3236

theorem s_K5_p_9257 : FcLB (evalCNF [[10, 12], [5, 9, 10], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_932

theorem s_K5_p_9258 : FcLB (evalCNF [[8], [10, 12], [5, 9, 10], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9257

theorem s_K5_p_9259 : FcLB (evalCNF [[5, 6, 8], [5, 9, 10], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9234

theorem s_K5_p_9260 : FcLB (evalCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]]) 10 :=
  have hn : isNormCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 5 false = [[6, 8], [8, 14], [9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hr1_5 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 5 true = [[8, 14], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[8, 14], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 6 false = [[5, 8], [8, 14], [9, 12], [5, 9, 10], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [8, 14], [9, 12], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 6 true = [[8, 14], [5, 9, 10], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[8, 14], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 8 false = [[14], [5, 6], [5, 9, 10], [6, 9, 12]] := rfl
  have hn0_8 : isNormCNF [[14], [5, 6], [5, 9, 10], [6, 9, 12]] = true := rfl
  have hr1_8 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 8 true = [[5, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 9 false = [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 9 true = [[8, 14], [5, 6, 8], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[8, 14], [5, 6, 8], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 10 false = [[5, 9], [8, 14], [12, 14], [5, 6, 8], [6, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[5, 9], [8, 14], [12, 14], [5, 6, 8], [6, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 10 true = [[8, 14], [5, 6, 8], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[8, 14], [5, 6, 8], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 12 false = [[6, 9], [8, 14], [10, 14], [5, 6, 8], [5, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[6, 9], [8, 14], [10, 14], [5, 6, 8], [5, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 12 true = [[8, 14], [5, 6, 8], [5, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[8, 14], [5, 6, 8], [5, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 14 false = [[8], [10, 12], [5, 9, 10], [6, 9, 12]] := rfl
  have hn0_14 : isNormCNF [[8], [10, 12], [5, 9, 10], [6, 9, 12]] = true := rfl
  have hr1_14 : restrictCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] 14 true = [[5, 6, 8], [5, 9, 10], [6, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[5, 6, 8], [5, 9, 10], [6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_858)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_9256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_858)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_858)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_858)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km2_d2 hn hn1_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9259)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_9256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_777) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9259)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9256) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9256) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9256) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9256) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9256)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9259)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9259)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9259)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9261 : FcLB (evalCNF [[10, 12], [5, 9, 10], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9257

theorem s_K5_p_9262 : FcLB (evalCNF [[8, 13], [5, 6, 8], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9214

theorem s_K5_p_9263 : FcLB (evalCNF [[13], [5, 6], [10, 12], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9239

theorem s_K5_p_9264 : FcLB (evalCNF [[12], [5, 9], [8, 13], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9249

theorem s_K5_p_9265 : FcLB (evalCNF [[8, 13], [5, 6, 8], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9249

theorem s_K5_p_9266 : FcLB (evalCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]]) 10 :=
  have hn : isNormCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 5 false = [[6, 8], [8, 13], [9, 10], [10, 12], [6, 9, 12, 13]] := rfl
  have hr1_5 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 5 true = [[8, 13], [10, 12], [6, 9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[8, 13], [10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 6 false = [[5, 8], [8, 13], [10, 12], [5, 9, 10], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [8, 13], [10, 12], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 6 true = [[8, 13], [10, 12], [5, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[8, 13], [10, 12], [5, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 8 false = [[13], [5, 6], [10, 12], [5, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[13], [5, 6], [10, 12], [5, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 8 true = [[10, 12], [5, 9, 10], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[10, 12], [5, 9, 10], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 9 false = [[5, 10], [8, 13], [10, 12], [5, 6, 8], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[5, 10], [8, 13], [10, 12], [5, 6, 8], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 9 true = [[8, 13], [10, 12], [5, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[8, 13], [10, 12], [5, 6, 8]] = true := rfl
  have hr0_10 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 10 false = [[12], [5, 9], [8, 13], [5, 6, 8]] := rfl
  have hn0_10 : isNormCNF [[12], [5, 9], [8, 13], [5, 6, 8]] = true := rfl
  have hr1_10 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 10 true = [[8, 13], [5, 6, 8], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[8, 13], [5, 6, 8], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 12 false = [[10], [8, 13], [5, 6, 8], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[10], [8, 13], [5, 6, 8], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 12 true = [[8, 13], [5, 6, 8], [5, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[8, 13], [5, 6, 8], [5, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 13 false = [[8], [10, 12], [5, 9, 10], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[8], [10, 12], [5, 9, 10], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] 13 true = [[10, 12], [5, 6, 8], [5, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[10, 12], [5, 6, 8], [5, 9, 10]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 9, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_939)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km3 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_9261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_939)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km3 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9262)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_939)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_939)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km3 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_9261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_778)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9262)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_778)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_778)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9261) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9261)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9263 rfl (le_of_ble rfl) s_K5_p_9261) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9262) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9261) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km5 hn hn1_12 hr0_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9263 rfl (le_of_ble rfl) s_K5_p_9261) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9261) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km5 hn hn1_13 hr0_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9263 rfl (le_of_ble rfl) s_K5_p_9261) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9261) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9261)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km3 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9262)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_592)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km5 hn hn1_12 hr0_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9264 rfl (le_of_ble rfl) s_K5_p_9262) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9262) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9262)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km5 hn hn1_13 hr0_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9264 rfl (le_of_ble rfl) s_K5_p_9262) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9262) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9262)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9254) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km5 hn hn1_13 hr1_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9265 rfl (le_of_ble rfl) s_K5_p_9254)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9267 : FcLB (evalCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]]) 12 :=
  have hn : isNormCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 5 false = [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hr1_5 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 5 true = [[8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 6 false = [[5, 8], [5, 9, 10], [8, 13, 14], [9, 12, 13], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [5, 9, 10], [8, 13, 14], [9, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 6 true = [[5, 9, 10], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 9, 10], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 8 false = [[5, 6], [13, 14], [5, 9, 10], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [13, 14], [5, 9, 10], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 8 true = [[5, 9, 10], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[5, 9, 10], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 9 false = [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 9 true = [[5, 6, 8], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 6, 8], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 10 false = [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[5, 9], [12, 14], [5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 10 true = [[5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[5, 6, 8], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 12 false = [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[10, 14], [5, 6, 8], [5, 9, 10], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 12 true = [[5, 6, 8], [5, 9, 10], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 13 false = [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 13 true = [[5, 6, 8], [5, 9, 10], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 6, 8], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 14 false = [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[8, 13], [10, 12], [5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 14 true = [[5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 6, 8], [5, 9, 10], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3843)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3843)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3843)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9251) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3843)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9255) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3843)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3843)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3843) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9266) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3843)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9251) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9255) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_779) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9266) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_779)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9251) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9255) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9241) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9266) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9241)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9251) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9255) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9266) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_593)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9251) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9251) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9255) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9251) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9251) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9251) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9251) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9266) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9251)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9255) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9255) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9255) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9255) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9266) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9255)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9266) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9260)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9268 : FcLB (evalCNF [[5, 6, 8], [5, 9, 10], [8, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9267

theorem s_K5_p_9269 : FcLB (evalCNF [[5, 9, 10], [8, 13, 14], [0, 5, 6, 8], [3, 10, 12, 14], [6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9268

theorem s_K5_p_9270 : FcLB (evalCNF [[6, 12], [11, 14], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9271 : FcLB (evalCNF [[11, 14], [6, 9, 12], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9270

theorem s_K5_p_9272 : FcLB (evalCNF [[11, 14], [10, 12, 14], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6288

theorem s_K5_p_9273 : FcLB (evalCNF [[5, 6], [11, 14], [12, 14], [5, 9, 11], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_523

theorem s_K5_p_9274 : FcLB (evalCNF [[6], [10, 14], [11, 14], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6234

theorem s_K5_p_9275 : FcLB (evalCNF [[14], [5, 6], [6, 9], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9175

theorem s_K5_p_9276 : FcLB (evalCNF [[5, 6], [6, 9], [5, 9, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9140

theorem s_K5_p_9277 : FcLB (evalCNF [[14], [5, 6], [6, 9], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9276

theorem s_K5_p_9278 : FcLB (evalCNF [[5, 6], [6, 9], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9276

theorem s_K5_p_9279 : FcLB (evalCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]]) 8 :=
  have hn : isNormCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 5 false = [[6], [10, 14], [11, 14], [9, 10, 11]] := rfl
  have hr1_5 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 5 true = [[6, 9], [10, 14], [11, 14]] := rfl
  have hn1_5 : isNormCNF [[6, 9], [10, 14], [11, 14]] = true := rfl
  have hr0_6 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 6 false = [[5], [9], [10, 14], [11, 14]] := rfl
  have hn0_6 : isNormCNF [[5], [9], [10, 14], [11, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 6 true = [[10, 14], [11, 14], [5, 9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[10, 14], [11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 9 false = [[6], [10, 14], [11, 14], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[6], [10, 14], [11, 14], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 9 true = [[5, 6], [10, 14], [11, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 6], [10, 14], [11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 10 false = [[14], [5, 6], [6, 9], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[14], [5, 6], [6, 9], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 10 true = [[5, 6], [6, 9], [11, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 6], [6, 9], [11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 11 false = [[14], [5, 6], [6, 9], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[14], [5, 6], [6, 9], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 11 true = [[5, 6], [6, 9], [10, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 6], [6, 9], [10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 14 false = [[10], [11], [5, 6], [6, 9]] := rfl
  have hn0_14 : isNormCNF [[10], [11], [5, 6], [6, 9]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] 14 true = [[5, 6], [6, 9], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 6], [6, 9], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 9, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km3 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_6562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9274) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9275) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9277) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km3 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3316) (fg_km2_d2 hn hn1_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9278)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9274) (fg_km3 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6562) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6562) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6562)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9275) (fg_km3 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6562) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6562) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6562)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9277) (fg_km3 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6562) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6562) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6562)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6562) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9278) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6562) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6562)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9274) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9274) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9275) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9274) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9274) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9277) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9274) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9274) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9274) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9278)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9275) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9275) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9277) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9275)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9275) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9275) (fg_km3 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9275) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9278)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9277) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9277) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9277) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9278)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9280 : FcLB (evalCNF [[5, 6], [6, 9, 12], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9234

theorem s_K5_p_9281 : FcLB (evalCNF [[5, 6], [10, 12], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9282 : FcLB (evalCNF [[5, 6], [6, 9, 12], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9281

theorem s_K5_p_9283 : FcLB (evalCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]]) 10 :=
  have hn : isNormCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 5 false = [[6], [11, 14], [9, 10, 11], [10, 12, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 5 true = [[11, 14], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[11, 14], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 6 false = [[5], [9, 12], [11, 14], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[5], [9, 12], [11, 14], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 6 true = [[11, 14], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[11, 14], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 9 false = [[5, 6], [6, 12], [11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 6], [6, 12], [11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 9 true = [[5, 6], [11, 14], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 6], [11, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 10 false = [[5, 6], [11, 14], [12, 14], [5, 9, 11], [6, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[5, 6], [11, 14], [12, 14], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 10 true = [[5, 6], [11, 14], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[5, 6], [11, 14], [6, 9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 11 false = [[14], [5, 6], [5, 9, 10], [6, 9, 12]] := rfl
  have hn0_11 : isNormCNF [[14], [5, 6], [5, 9, 10], [6, 9, 12]] = true := rfl
  have hr1_11 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 11 true = [[5, 6], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 6], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 12 false = [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 12 true = [[5, 6], [11, 14], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[5, 6], [11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 14 false = [[11], [5, 6], [10, 12], [6, 9, 12]] := rfl
  have hn0_14 : isNormCNF [[11], [5, 6], [10, 12], [6, 9, 12]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] 14 true = [[5, 6], [6, 9, 12], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 6], [6, 9, 12], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km5 hn hn0_6 hr1_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9271 rfl (le_of_ble rfl) s_K5_p_840) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9272)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km5 hn hn1_11 hr1_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9271 rfl (le_of_ble rfl) s_K5_p_840)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_840) (fg_km5 hn hn0_14 hr1_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9271 rfl (le_of_ble rfl) s_K5_p_840) (fg_km2_d2 hn hn1_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9280)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km4 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9272) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9272)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km4 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9272) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9272)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km5 hn hn1_11 hr0_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7267 rfl (le_of_ble rfl) s_K5_p_9272) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9272) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9272)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km4 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9272) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9272)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7267 rfl (le_of_ble rfl) s_K5_p_9272) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9280) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9272) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9272)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9280)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km3 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9280)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9235) (fg_km5 hn hn0_14 hr1_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9282 rfl (le_of_ble rfl) s_K5_p_9235) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9280)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9280)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9284 : FcLB (evalCNF [[14], [6, 9], [5, 6, 8], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9176

theorem s_K5_p_9285 : FcLB (evalCNF [[5, 6, 8], [5, 9, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_432

theorem s_K5_p_9286 : FcLB (evalCNF [[12], [8, 11], [5, 6, 8], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9218

theorem s_K5_p_9287 : FcLB (evalCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]]) 10 :=
  have hn : isNormCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] = true := rfl
  have hr0_5 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 5 false = [[6, 8], [9, 11], [12, 14], [6, 9, 12], [8, 11, 14]] := rfl
  have hr1_5 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 5 true = [[12, 14], [6, 9, 12], [8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[12, 14], [6, 9, 12], [8, 11, 14]] = true := rfl
  have hr0_6 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 6 false = [[5, 8], [9, 12], [12, 14], [5, 9, 11], [8, 11, 14]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [9, 12], [12, 14], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_6 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 6 true = [[12, 14], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_6 : isNormCNF [[12, 14], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 8 false = [[5, 6], [11, 14], [12, 14], [5, 9, 11], [6, 9, 12]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [11, 14], [12, 14], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr1_8 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 8 true = [[12, 14], [5, 9, 11], [6, 9, 12]] := rfl
  have hn1_8 : isNormCNF [[12, 14], [5, 9, 11], [6, 9, 12]] = true := rfl
  have hr0_9 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 9 false = [[5, 11], [6, 12], [12, 14], [5, 6, 8], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 11], [6, 12], [12, 14], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 9 true = [[12, 14], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[12, 14], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 11 false = [[5, 9], [8, 14], [12, 14], [5, 6, 8], [6, 9, 12]] := rfl
  have hn0_11 : isNormCNF [[5, 9], [8, 14], [12, 14], [5, 6, 8], [6, 9, 12]] = true := rfl
  have hr1_11 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 11 true = [[12, 14], [5, 6, 8], [6, 9, 12]] := rfl
  have hn1_11 : isNormCNF [[12, 14], [5, 6, 8], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 12 false = [[14], [6, 9], [5, 6, 8], [5, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[14], [6, 9], [5, 6, 8], [5, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 12 true = [[5, 6, 8], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 6, 8], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 14 false = [[12], [8, 11], [5, 6, 8], [5, 9, 11]] := rfl
  have hn0_14 : isNormCNF [[12], [8, 11], [5, 6, 8], [5, 9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] 14 true = [[5, 6, 8], [5, 9, 11], [6, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[5, 6, 8], [5, 9, 11], [6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 9, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_857)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_857)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_857)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_857)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9285)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_857) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km2_d2 hn hn1_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9182)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9285)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9182)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9285)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9273) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9182)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9285)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9182)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9285)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9244) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9182)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9285) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9285)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9288 : FcLB (evalCNF [[10, 14], [8, 11, 14], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_594

theorem s_K5_p_9289 : FcLB (evalCNF [[6, 9], [5, 6, 8], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9276

theorem s_K5_p_9290 : FcLB (evalCNF [[6, 9], [5, 6, 8], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9289

theorem s_K5_p_9291 : FcLB (evalCNF [[10, 14], [5, 6, 8], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7186

theorem s_K5_p_9292 : FcLB (evalCNF [[6, 9], [8, 11], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9293 : FcLB (evalCNF [[6, 9], [5, 6, 8], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9292

theorem s_K5_p_9294 : FcLB (evalCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]]) 10 :=
  have hn : isNormCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 5 false = [[6, 8], [6, 9], [10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hr1_5 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 5 true = [[6, 9], [10, 14], [8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[6, 9], [10, 14], [8, 11, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 6 false = [[9], [5, 8], [10, 14], [8, 11, 14]] := rfl
  have hn0_6 : isNormCNF [[9], [5, 8], [10, 14], [8, 11, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 6 true = [[10, 14], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[10, 14], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 8 false = [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [6, 9], [10, 14], [11, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 8 true = [[6, 9], [10, 14], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[6, 9], [10, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 9 false = [[6], [10, 14], [5, 10, 11], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[6], [10, 14], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 9 true = [[10, 14], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[10, 14], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 10 false = [[14], [6, 9], [5, 6, 8], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[14], [6, 9], [5, 6, 8], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 10 true = [[6, 9], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 9], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 11 false = [[6, 9], [8, 14], [10, 14], [5, 6, 8], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[6, 9], [8, 14], [10, 14], [5, 6, 8], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 11 true = [[6, 9], [10, 14], [5, 6, 8]] := rfl
  have hn1_11 : isNormCNF [[6, 9], [10, 14], [5, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 14 false = [[10], [6, 9], [8, 11], [5, 6, 8]] := rfl
  have hn0_14 : isNormCNF [[10], [6, 9], [8, 11], [5, 6, 8]] = true := rfl
  have hr1_14 : restrictCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] 14 true = [[6, 9], [5, 6, 8], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 9], [5, 6, 8], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 9, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km3 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km3 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9290)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9288) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_9288)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km5 hn hn1_9 hr0_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7187 rfl (le_of_ble rfl) s_K5_p_9288) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9288) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9288)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km5 hn hn1_10 hr0_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7187 rfl (le_of_ble rfl) s_K5_p_9288) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9288) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9288)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km4 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9288) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9288)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7187 rfl (le_of_ble rfl) s_K5_p_9288) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9290) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9288) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9288)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km3 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9279) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9290)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km5 hn hn1_10 hr1_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9291 rfl (le_of_ble rfl) s_K5_p_598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km5 hn hn0_14 hr1_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9291 rfl (le_of_ble rfl) s_K5_p_598) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9290)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9284) (fg_km5 hn hn0_14 hr1_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9293 rfl (le_of_ble rfl) s_K5_p_9284) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9290)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9253) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9290)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9295 : FcLB (evalCNF [[10, 12], [6, 9, 12], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9257

theorem s_K5_p_9296 : FcLB (evalCNF [[8, 11], [5, 6, 8], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9218

theorem s_K5_p_9297 : FcLB (evalCNF [[11], [5, 6], [10, 12], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9281

theorem s_K5_p_9298 : FcLB (evalCNF [[8, 11], [5, 6, 8], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9292

theorem s_K5_p_9299 : FcLB (evalCNF [[10, 12], [5, 6, 8], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9281

theorem s_K5_p_9300 : FcLB (evalCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]]) 10 :=
  have hn : isNormCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 5 false = [[6, 8], [8, 11], [10, 12], [6, 9, 12], [9, 10, 11]] := rfl
  have hr1_5 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 5 true = [[8, 11], [10, 12], [6, 9, 12]] := rfl
  have hn1_5 : isNormCNF [[8, 11], [10, 12], [6, 9, 12]] = true := rfl
  have hr0_6 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 6 false = [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 6 true = [[8, 11], [10, 12], [5, 9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[8, 11], [10, 12], [5, 9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 8 false = [[11], [5, 6], [10, 12], [6, 9, 12]] := rfl
  have hn0_8 : isNormCNF [[11], [5, 6], [10, 12], [6, 9, 12]] = true := rfl
  have hr1_8 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 8 true = [[10, 12], [6, 9, 12], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[10, 12], [6, 9, 12], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 9 false = [[6, 12], [8, 11], [10, 12], [5, 6, 8], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[6, 12], [8, 11], [10, 12], [5, 6, 8], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 9 true = [[8, 11], [10, 12], [5, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[8, 11], [10, 12], [5, 6, 8]] = true := rfl
  have hr0_10 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 10 false = [[12], [8, 11], [5, 6, 8], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[12], [8, 11], [5, 6, 8], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 10 true = [[8, 11], [5, 6, 8], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[8, 11], [5, 6, 8], [6, 9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 11 false = [[8], [10, 12], [5, 9, 10], [6, 9, 12]] := rfl
  have hn0_11 : isNormCNF [[8], [10, 12], [5, 9, 10], [6, 9, 12]] = true := rfl
  have hr1_11 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 11 true = [[10, 12], [5, 6, 8], [6, 9, 12]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [5, 6, 8], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 12 false = [[10], [6, 9], [8, 11], [5, 6, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [6, 9], [8, 11], [5, 6, 8]] = true := rfl
  have hr1_12 : restrictCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] 12 true = [[8, 11], [5, 6, 8], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[8, 11], [5, 6, 8], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km3 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_9295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km3 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_859) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9296)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km3 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_9295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9296)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9295) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9295)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km5 hn hn1_10 hr0_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9297 rfl (le_of_ble rfl) s_K5_p_9295) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9295) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9295)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km5 hn hn1_11 hr0_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9297 rfl (le_of_ble rfl) s_K5_p_9295) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9295) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9295)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9297 rfl (le_of_ble rfl) s_K5_p_9295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9296) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9295) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9295)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_605)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_605)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9296)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km5 hn hn1_11 hr1_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9298 rfl (le_of_ble rfl) s_K5_p_9286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9286) (fg_km5 hn hn0_12 hr1_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9298 rfl (le_of_ble rfl) s_K5_p_9286) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9296)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9258) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9299 rfl (le_of_ble rfl) s_K5_p_9258) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9296)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9301 : FcLB (evalCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]]) 12 :=
  have hn : isNormCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 5 false = [[6, 8], [6, 9, 12], [8, 11, 14], [9, 10, 11], [10, 12, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 5 true = [[6, 9, 12], [8, 11, 14], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[6, 9, 12], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 6 false = [[5, 8], [9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 6 true = [[8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 8 false = [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [11, 14], [6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 8 true = [[6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[6, 9, 12], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 9 false = [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 9 true = [[5, 6, 8], [8, 11, 14], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 6, 8], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 10 false = [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[12, 14], [5, 6, 8], [5, 9, 11], [6, 9, 12], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 10 true = [[5, 6, 8], [6, 9, 12], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 11 false = [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[8, 14], [5, 6, 8], [5, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 11 true = [[5, 6, 8], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 6, 8], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 12 false = [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[6, 9], [10, 14], [5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 12 true = [[5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[5, 6, 8], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 14 false = [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[8, 11], [10, 12], [5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] 14 true = [[5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 6, 8], [6, 9, 12], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9287) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9294) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_860) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9300) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_860)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9287) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9294) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7269) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9300) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7269)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9287) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9294) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9283) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9300) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9283)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9287) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9294) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9300) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_606)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9287) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9287) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9287) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9287) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9294) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9287) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9287) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9300) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9287)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9294) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9260) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9300) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9260)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9294) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9294) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9300) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9294)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9302 : FcLB (evalCNF [[5, 6, 8], [6, 9, 12], [8, 11, 14], [3, 10, 12, 14], [5, 9, 10, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9301

theorem s_K5_p_9303 : FcLB (evalCNF [[6, 9, 12], [8, 11, 14], [0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9302

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9304 : FcLB (evalCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 0 false = [[5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 0 true = [[3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 3 false = [[10, 12, 14], [0, 5, 6, 8], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[10, 12, 14], [0, 5, 6, 8], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 3 true = [[0, 5, 6, 8], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 6, 8], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 5 false = [[0, 6, 8], [9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 6, 8], [9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 5 true = [[3, 10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 6 false = [[0, 5, 8], [9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 5, 8], [9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 6 true = [[3, 10, 12, 14], [5, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 10, 12, 14], [5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 8 false = [[0, 5, 6], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 5, 6], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 8 true = [[3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 9 false = [[5, 10, 11], [6, 12, 13], [0, 5, 6, 8], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 10, 11], [6, 12, 13], [0, 5, 6, 8], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 9 true = [[0, 5, 6, 8], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 6, 8], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 10 false = [[3, 12, 14], [5, 9, 11], [0, 5, 6, 8], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[3, 12, 14], [5, 9, 11], [0, 5, 6, 8], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 10 true = [[0, 5, 6, 8], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 6, 8], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 11 false = [[5, 9, 10], [8, 13, 14], [0, 5, 6, 8], [3, 10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 9, 10], [8, 13, 14], [0, 5, 6, 8], [3, 10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 11 true = [[0, 5, 6, 8], [3, 10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6, 8], [3, 10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 12 false = [[3, 10, 14], [6, 9, 13], [0, 5, 6, 8], [5, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[3, 10, 14], [6, 9, 13], [0, 5, 6, 8], [5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 12 true = [[0, 5, 6, 8], [5, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 6, 8], [5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 13 false = [[6, 9, 12], [8, 11, 14], [0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[6, 9, 12], [8, 11, 14], [0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 13 true = [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 14 false = [[3, 10, 12], [8, 11, 13], [0, 5, 6, 8], [5, 9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 10, 12], [8, 11, 13], [0, 5, 6, 8], [5, 9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] 14 true = [[0, 5, 6, 8], [5, 9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 6, 8], [5, 9, 10, 11], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9107) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9107) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9107) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9107) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9107) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9107) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9107) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9107) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9107) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9105) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9107) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9107)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9186) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9186) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9186) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_9186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9186) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9186) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9186) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9186) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9186) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9121) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9186) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9224)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9206) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9303) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3452) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9224) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3452)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9206) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9303) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6646) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9224) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6646)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_9120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9206) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9303) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9120) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9224) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9120)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9206) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9303) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9226) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9224) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9226)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9206) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9303) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9189) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9224) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9189)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9206) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9303) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9269) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9224) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9269)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9206) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9206) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9303) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9206) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9206) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9224) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9206)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9303) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9303) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9224) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9303)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9305 : FcLB (evalCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [4, 8, 11, 13, 14]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9304

theorem s_K5_p_9306 : FcLB (evalCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [2, 6, 9, 12, 13], [4, 8, 11, 13, 14]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9305

theorem s_K5_p_9307 : FcLB (evalCNF [[0, 5, 6, 8], [3, 10, 12, 14], [6, 9, 12, 13], [1, 5, 9, 10, 11], [4, 8, 11, 13, 14]]) 18 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9305

theorem s_K5_p_9308 : FcLB (evalCNF [[5, 6, 8], [10, 12, 14], [5, 9, 10, 11], [2, 6, 9, 12, 13], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9101

theorem s_K5_p_9309 : FcLB (evalCNF [[5, 6, 8], [10, 12, 14], [1, 5, 9, 10, 11], [2, 6, 9, 12, 13], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9308

theorem s_K5_p_9310 : FcLB (evalCNF [[10, 12, 14], [0, 5, 6, 8], [1, 5, 9, 10, 11], [2, 6, 9, 12, 13], [4, 8, 11, 13, 14]]) 17 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9309

theorem s_K5_p_9311 : FcLB (evalCNF [[3, 10, 12, 14], [1, 5, 9, 10, 11], [2, 6, 9, 12, 13], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2985

theorem s_K5_p_9312 : FcLB (evalCNF [[0, 5, 6, 8], [3, 10, 12, 14], [5, 9, 10, 11], [8, 11, 13, 14], [2, 6, 9, 12, 13]]) 17 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9304

theorem s_K5_p_9313 : FcLB (evalCNF [[0, 5, 6, 8], [3, 10, 12, 14], [8, 11, 13, 14], [1, 5, 9, 10, 11], [2, 6, 9, 12, 13]]) 18 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9312

theorem s_K5_p_9314 : FcLB (evalCNF [[5, 6], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11], [6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9108

theorem s_K5_p_9315 : FcLB (evalCNF [[5, 6], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9314

theorem s_K5_p_9316 : FcLB (evalCNF [[5, 6], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9315

theorem s_K5_p_9317 : FcLB (evalCNF [[5, 6], [3, 10, 12, 14], [4, 11, 13, 14], [1, 5, 9, 10, 11], [2, 6, 9, 12, 13]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9316

theorem s_K5_p_9318 : FcLB (evalCNF [[1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1092

theorem s_K5_p_9319 : FcLB (evalCNF [[3, 10, 12, 14], [4, 11, 13, 14], [1, 5, 9, 10, 11], [2, 6, 9, 12, 13]]) 15 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9318

theorem s_K5_p_9320 : FcLB (evalCNF [[0, 5, 6], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11], [6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9119

theorem s_K5_p_9321 : FcLB (evalCNF [[0, 5, 6], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11], [6, 9, 12, 13]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9320

theorem s_K5_p_9322 : FcLB (evalCNF [[0, 5, 6], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11], [2, 6, 9, 12, 13]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9321

theorem s_K5_p_9323 : FcLB (evalCNF [[0, 5, 6], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13], [1, 5, 9, 10, 11]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9321

theorem s_K5_p_9324 : FcLB (evalCNF [[0, 5, 6], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11], [2, 6, 9, 12, 13]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9320

theorem s_K5_p_9325 : FcLB (evalCNF [[0, 5, 6], [10, 12, 14], [4, 11, 13, 14], [1, 5, 9, 10, 11], [2, 6, 9, 12, 13]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9324

theorem s_K5_p_9326 : FcLB (evalCNF [[0, 5, 6], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11], [2, 6, 9, 12, 13]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9120

theorem s_K5_p_9327 : FcLB (evalCNF [[0, 5, 6], [11, 13, 14], [3, 10, 12, 14], [1, 5, 9, 10, 11], [2, 6, 9, 12, 13]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9326

theorem s_K5_p_9328 : FcLB (evalCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_560

theorem s_K5_p_9329 : FcLB (evalCNF [[5, 6], [5, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9328

theorem s_K5_p_9330 : FcLB (evalCNF [[5, 6], [5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9329

theorem s_K5_p_9331 : FcLB (evalCNF [[5, 6], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9330

theorem s_K5_p_9332 : FcLB (evalCNF [[1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3460

theorem s_K5_p_9333 : FcLB (evalCNF [[1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9332

theorem s_K5_p_9334 : FcLB (evalCNF [[0, 5, 6], [5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9330

theorem s_K5_p_9335 : FcLB (evalCNF [[5, 6], [6, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9329

theorem s_K5_p_9336 : FcLB (evalCNF [[0, 5, 6], [6, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9335

theorem s_K5_p_9337 : FcLB (evalCNF [[5, 6], [5, 10, 11], [10, 12, 14], [2, 6, 12, 13], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9328

theorem s_K5_p_9338 : FcLB (evalCNF [[5, 6], [10, 12, 14], [1, 5, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9337

theorem s_K5_p_9339 : FcLB (evalCNF [[0, 5, 6], [10, 12, 14], [1, 5, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9338

theorem s_K5_p_9340 : FcLB (evalCNF [[5, 6], [5, 10, 11], [6, 12, 13], [11, 13, 14], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_560

theorem s_K5_p_9341 : FcLB (evalCNF [[5, 6], [5, 10, 11], [11, 13, 14], [2, 6, 12, 13], [3, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9340

theorem s_K5_p_9342 : FcLB (evalCNF [[5, 6], [11, 13, 14], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9341

theorem s_K5_p_9343 : FcLB (evalCNF [[0, 5, 6], [11, 13, 14], [1, 5, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9342

theorem s_K5_p_9344 : FcLB (evalCNF [[5, 6], [5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_524

theorem s_K5_p_9345 : FcLB (evalCNF [[5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9344

theorem s_K5_p_9346 : FcLB (evalCNF [[1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3034

theorem s_K5_p_9347 : FcLB (evalCNF [[0, 5], [5, 11], [12, 13], [3, 12, 14], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6335

theorem s_K5_p_9348 : FcLB (evalCNF [[0, 5], [12, 13], [1, 5, 11], [3, 12, 14], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9347

theorem s_K5_p_9349 : FcLB (evalCNF [[5, 11], [0, 5, 6], [3, 12, 14], [6, 12, 13], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9344

theorem s_K5_p_9350 : FcLB (evalCNF [[0, 5, 6], [3, 12, 14], [6, 12, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3041

theorem s_K5_p_9351 : FcLB (evalCNF [[5, 6], [12, 14], [13, 14], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3023

theorem s_K5_p_9352 : FcLB (evalCNF [[1, 5], [5, 6], [12, 14], [13, 14], [6, 12, 13]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9228 s_K5_p_9351

theorem s_K5_p_9353 : FcLB (evalCNF [[1, 5], [5, 6], [13, 14], [3, 12, 14], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9352

theorem s_K5_p_9354 : FcLB (evalCNF [[1, 5], [13, 14], [0, 5, 6], [3, 12, 14], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9353

theorem s_K5_p_9355 : FcLB (evalCNF [[5, 6], [12, 14], [1, 5, 11], [6, 12, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_524

theorem s_K5_p_9356 : FcLB (evalCNF [[12, 14], [0, 5, 6], [1, 5, 11], [6, 12, 13], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9355

theorem s_K5_p_9357 : FcLB (evalCNF [[5, 6], [5, 11], [6, 13], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9358 : FcLB (evalCNF [[5, 6], [5, 11], [11, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_550

theorem s_K5_p_9359 : FcLB (evalCNF [[5, 6], [5, 11], [6, 12, 13], [11, 13, 14]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9357 s_K5_p_9358

theorem s_K5_p_9360 : FcLB (evalCNF [[5, 6], [1, 5, 11], [6, 12, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9359

theorem s_K5_p_9361 : FcLB (evalCNF [[0, 5, 6], [1, 5, 11], [6, 12, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9360

theorem s_K5_p_9362 : FcLB (evalCNF [[3, 14], [5, 6], [5, 11], [6, 13], [11, 13, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_682 s_K5_p_9357

theorem s_K5_p_9363 : FcLB (evalCNF [[14], [5, 11], [6, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9148

theorem s_K5_p_9364 : FcLB (evalCNF [[3, 14], [5, 11], [6, 13], [11, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_683 s_K5_p_3048 s_K5_p_9363 s_K5_p_3052 s_K5_p_3056

theorem s_K5_p_9365 : FcLB (evalCNF [[3, 14], [5, 11], [6, 13], [0, 5, 6], [11, 13, 14]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9362 s_K5_p_9364

theorem s_K5_p_9366 : FcLB (evalCNF [[3, 14], [6, 13], [0, 5, 6], [1, 5, 11], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9365

theorem s_K5_p_9367 : FcLB (evalCNF [[3, 12], [5, 6], [5, 11], [11, 13], [6, 12, 13]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_551 s_K5_p_9210

theorem s_K5_p_9368 : FcLB (evalCNF [[12], [5, 6], [11, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9130

theorem s_K5_p_9369 : FcLB (evalCNF [[3, 12], [5, 6], [11, 13], [6, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_552 s_K5_p_3059 s_K5_p_9368 s_K5_p_3063 s_K5_p_3067

theorem s_K5_p_9370 : FcLB (evalCNF [[3, 12], [5, 6], [11, 13], [1, 5, 11], [6, 12, 13]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9367 s_K5_p_9369

theorem s_K5_p_9371 : FcLB (evalCNF [[3, 12], [11, 13], [0, 5, 6], [1, 5, 11], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9370

theorem s_K5_p_9372 : FcLB (evalCNF [[5, 6], [5, 11], [6, 12], [11, 14], [3, 12, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_523

theorem s_K5_p_9373 : FcLB (evalCNF [[5, 6], [6, 12], [11, 14], [1, 5, 11], [3, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9372

theorem s_K5_p_9374 : FcLB (evalCNF [[6, 12], [11, 14], [0, 5, 6], [1, 5, 11], [3, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9373

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9375 : FcLB (evalCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]]) 12 :=
  have hn : isNormCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 0 false = [[5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 0 true = [[1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 1 false = [[5, 11], [0, 5, 6], [3, 12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[5, 11], [0, 5, 6], [3, 12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 1 true = [[0, 5, 6], [3, 12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 6], [3, 12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 3 false = [[12, 14], [0, 5, 6], [1, 5, 11], [6, 12, 13], [11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[12, 14], [0, 5, 6], [1, 5, 11], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 3 true = [[0, 5, 6], [1, 5, 11], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 6], [1, 5, 11], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 5 false = [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 5 true = [[3, 12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 6 false = [[0, 5], [12, 13], [1, 5, 11], [3, 12, 14], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [12, 13], [1, 5, 11], [3, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 6 true = [[1, 5, 11], [3, 12, 14], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 11], [3, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 11 false = [[1, 5], [13, 14], [0, 5, 6], [3, 12, 14], [6, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [13, 14], [0, 5, 6], [3, 12, 14], [6, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 11 true = [[0, 5, 6], [3, 12, 14], [6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6], [3, 12, 14], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 12 false = [[3, 14], [6, 13], [0, 5, 6], [1, 5, 11], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[3, 14], [6, 13], [0, 5, 6], [1, 5, 11], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 12 true = [[0, 5, 6], [1, 5, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 6], [1, 5, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 13 false = [[6, 12], [11, 14], [0, 5, 6], [1, 5, 11], [3, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 12], [11, 14], [0, 5, 6], [1, 5, 11], [3, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 13 true = [[0, 5, 6], [1, 5, 11], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 14 false = [[3, 12], [11, 13], [0, 5, 6], [1, 5, 11], [6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [11, 13], [0, 5, 6], [1, 5, 11], [6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 14 true = [[0, 5, 6], [1, 5, 11], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 6], [1, 5, 11], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9346) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9346) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9346) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9346) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9346) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9346) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9346) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9345) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9346) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9346)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9350) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9350) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9350) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9350) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9350) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9350) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9349) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9350) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9350)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9361) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9361) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9361) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9361) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9361) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9356) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9361) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9371)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9348) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9354) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9366) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9374) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9371) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3075)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9348) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9348) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9354) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9348) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9348) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9366) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9348) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9348) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9374) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9348) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9348) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9371) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9348)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9354) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9354) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9366) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9354) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9354) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9374) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9354) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9354) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9371) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9354)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9366) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9366) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9374) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9366) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9366) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9371) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9366)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9374) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9374) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9371) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9374)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9376 : FcLB (evalCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [6, 12, 13], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9375

theorem s_K5_p_9377 : FcLB (evalCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9376

theorem s_K5_p_9378 : FcLB (evalCNF [[5, 6], [5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_541

theorem s_K5_p_9379 : FcLB (evalCNF [[5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9378

theorem s_K5_p_9380 : FcLB (evalCNF [[1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3082

theorem s_K5_p_9381 : FcLB (evalCNF [[0, 5], [12, 13], [1, 5, 10], [4, 13, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6341

theorem s_K5_p_9382 : FcLB (evalCNF [[5, 10], [0, 5, 6], [4, 13, 14], [6, 12, 13], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9378

theorem s_K5_p_9383 : FcLB (evalCNF [[0, 5, 6], [4, 13, 14], [6, 12, 13], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3089

theorem s_K5_p_9384 : FcLB (evalCNF [[1, 5], [5, 6], [12, 14], [4, 13, 14], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9352

theorem s_K5_p_9385 : FcLB (evalCNF [[1, 5], [12, 14], [0, 5, 6], [4, 13, 14], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9384

theorem s_K5_p_9386 : FcLB (evalCNF [[5, 6], [13, 14], [1, 5, 10], [6, 12, 13], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_541

theorem s_K5_p_9387 : FcLB (evalCNF [[13, 14], [0, 5, 6], [1, 5, 10], [6, 12, 13], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9386

theorem s_K5_p_9388 : FcLB (evalCNF [[5, 6], [5, 10], [6, 12], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9389 : FcLB (evalCNF [[5, 6], [5, 10], [10, 12, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_553

theorem s_K5_p_9390 : FcLB (evalCNF [[5, 6], [5, 10], [6, 12, 13], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9388 s_K5_p_9389

theorem s_K5_p_9391 : FcLB (evalCNF [[5, 6], [1, 5, 10], [6, 12, 13], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9390

theorem s_K5_p_9392 : FcLB (evalCNF [[0, 5, 6], [1, 5, 10], [6, 12, 13], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9391

theorem s_K5_p_9393 : FcLB (evalCNF [[4, 14], [5, 6], [5, 10], [6, 12], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_583 s_K5_p_9388

theorem s_K5_p_9394 : FcLB (evalCNF [[5], [6, 12]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_467

theorem s_K5_p_9395 : FcLB (evalCNF [[5, 10], [6, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9394

theorem s_K5_p_9396 : FcLB (evalCNF [[14], [5, 10], [6, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9395

theorem s_K5_p_9397 : FcLB (evalCNF [[4, 14], [5, 10], [6, 12], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_584 s_K5_p_3095 s_K5_p_9396 s_K5_p_3099 s_K5_p_3103

theorem s_K5_p_9398 : FcLB (evalCNF [[4, 14], [5, 10], [6, 12], [0, 5, 6], [10, 12, 14]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9393 s_K5_p_9397

theorem s_K5_p_9399 : FcLB (evalCNF [[4, 14], [6, 12], [0, 5, 6], [1, 5, 10], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9398

theorem s_K5_p_9400 : FcLB (evalCNF [[5, 6], [5, 10], [10, 12], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9401 : FcLB (evalCNF [[4, 13], [5, 6], [5, 10], [10, 12], [6, 12, 13]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_554 s_K5_p_9400

theorem s_K5_p_9402 : FcLB (evalCNF [[5], [10, 12]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_461

theorem s_K5_p_9403 : FcLB (evalCNF [[5, 6], [10, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9402

theorem s_K5_p_9404 : FcLB (evalCNF [[13], [5, 6], [10, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9403

theorem s_K5_p_9405 : FcLB (evalCNF [[4, 13], [5, 6], [10, 12], [6, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_555 s_K5_p_3106 s_K5_p_9404 s_K5_p_3110 s_K5_p_3114

theorem s_K5_p_9406 : FcLB (evalCNF [[4, 13], [5, 6], [10, 12], [1, 5, 10], [6, 12, 13]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9401 s_K5_p_9405

theorem s_K5_p_9407 : FcLB (evalCNF [[4, 13], [10, 12], [0, 5, 6], [1, 5, 10], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9406

theorem s_K5_p_9408 : FcLB (evalCNF [[5, 6], [5, 10], [6, 13], [10, 14], [4, 13, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_540

theorem s_K5_p_9409 : FcLB (evalCNF [[5, 6], [6, 13], [10, 14], [1, 5, 10], [4, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9408

theorem s_K5_p_9410 : FcLB (evalCNF [[6, 13], [10, 14], [0, 5, 6], [1, 5, 10], [4, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9409

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9411 : FcLB (evalCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]]) 12 :=
  have hn : isNormCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 0 false = [[5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 0 true = [[1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 1 false = [[5, 10], [0, 5, 6], [4, 13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[5, 10], [0, 5, 6], [4, 13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 1 true = [[0, 5, 6], [4, 13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 6], [4, 13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 4 false = [[13, 14], [0, 5, 6], [1, 5, 10], [6, 12, 13], [10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[13, 14], [0, 5, 6], [1, 5, 10], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 4 true = [[0, 5, 6], [1, 5, 10], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 6], [1, 5, 10], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 5 false = [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 5 true = [[4, 13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[4, 13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 6 false = [[0, 5], [12, 13], [1, 5, 10], [4, 13, 14], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [12, 13], [1, 5, 10], [4, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 6 true = [[1, 5, 10], [4, 13, 14], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 10], [4, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 10 false = [[1, 5], [12, 14], [0, 5, 6], [4, 13, 14], [6, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 5], [12, 14], [0, 5, 6], [4, 13, 14], [6, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 10 true = [[0, 5, 6], [4, 13, 14], [6, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 6], [4, 13, 14], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 12 false = [[6, 13], [10, 14], [0, 5, 6], [1, 5, 10], [4, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 13], [10, 14], [0, 5, 6], [1, 5, 10], [4, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 12 true = [[0, 5, 6], [1, 5, 10], [4, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 13 false = [[4, 14], [6, 12], [0, 5, 6], [1, 5, 10], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[4, 14], [6, 12], [0, 5, 6], [1, 5, 10], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 13 true = [[0, 5, 6], [1, 5, 10], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 6], [1, 5, 10], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 14 false = [[4, 13], [10, 12], [0, 5, 6], [1, 5, 10], [6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[4, 13], [10, 12], [0, 5, 6], [1, 5, 10], [6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 14 true = [[0, 5, 6], [1, 5, 10], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 6], [1, 5, 10], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 6, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_9380) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_9380)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9380) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9380)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9380) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9380) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9380) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9380)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9380) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9380)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9380) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9380)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9379) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9380) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9380)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9383) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9383) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9383) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9383) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9383) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9383) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9382) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9383) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9383)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9392) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9392) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9392) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9392) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9392) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9387) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9392) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9407)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9381) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9385) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9410) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9399) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9407) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3122)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9381) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9381) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9385) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9381) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9381) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9410) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9381) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9381) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9399) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9381) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9381) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9407) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9381)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9385) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9385) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9410) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9385) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9385) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9399) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9385) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9385) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9407) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9385)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9410) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9410) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9399) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9410) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9410) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9407) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9410)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9399) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9399) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9407) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9399)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9412 : FcLB (evalCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [6, 12, 13], [3, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9411

theorem s_K5_p_9413 : FcLB (evalCNF [[0, 5, 6], [1, 5, 10], [4, 13, 14], [2, 6, 12, 13], [3, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9412

theorem s_K5_p_9414 : FcLB (evalCNF [[5, 6], [6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_542

theorem s_K5_p_9415 : FcLB (evalCNF [[5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9414

theorem s_K5_p_9416 : FcLB (evalCNF [[2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6245

theorem s_K5_p_9417 : FcLB (evalCNF [[0, 6], [6, 13], [10, 11], [3, 10, 14], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3129

theorem s_K5_p_9418 : FcLB (evalCNF [[0, 6], [10, 11], [2, 6, 13], [3, 10, 14], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9417

theorem s_K5_p_9419 : FcLB (evalCNF [[6, 13], [0, 5, 6], [3, 10, 14], [5, 10, 11], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9414

theorem s_K5_p_9420 : FcLB (evalCNF [[0, 5, 6], [3, 10, 14], [5, 10, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6251

theorem s_K5_p_9421 : FcLB (evalCNF [[6], [10, 11], [10, 14], [11, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_74

theorem s_K5_p_9422 : FcLB (evalCNF [[5, 6], [10, 14], [11, 14], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9421

theorem s_K5_p_9423 : FcLB (evalCNF [[2, 6], [5, 6], [10, 14], [11, 14], [5, 10, 11]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9274 s_K5_p_9422

theorem s_K5_p_9424 : FcLB (evalCNF [[2, 6], [5, 6], [11, 14], [3, 10, 14], [5, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9423

theorem s_K5_p_9425 : FcLB (evalCNF [[2, 6], [11, 14], [0, 5, 6], [3, 10, 14], [5, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9424

theorem s_K5_p_9426 : FcLB (evalCNF [[5, 6], [10, 14], [2, 6, 13], [5, 10, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_542

theorem s_K5_p_9427 : FcLB (evalCNF [[10, 14], [0, 5, 6], [2, 6, 13], [5, 10, 11], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9426

theorem s_K5_p_9428 : FcLB (evalCNF [[5, 6], [6, 13], [11, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_556

theorem s_K5_p_9429 : FcLB (evalCNF [[5, 6], [6, 13], [5, 10, 11], [11, 13, 14]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9357 s_K5_p_9428

theorem s_K5_p_9430 : FcLB (evalCNF [[5, 6], [2, 6, 13], [5, 10, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9429

theorem s_K5_p_9431 : FcLB (evalCNF [[0, 5, 6], [2, 6, 13], [5, 10, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9430

theorem s_K5_p_9432 : FcLB (evalCNF [[3, 14], [5, 11], [0, 5, 6], [2, 6, 13], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9365

theorem s_K5_p_9433 : FcLB (evalCNF [[5, 6], [6, 13], [11, 13], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9434 : FcLB (evalCNF [[3, 10], [5, 6], [6, 13], [11, 13], [5, 10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_557 s_K5_p_9433

theorem s_K5_p_9435 : FcLB (evalCNF [[10], [5, 6], [11, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9130

theorem s_K5_p_9436 : FcLB (evalCNF [[3, 10], [5, 6], [11, 13], [5, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_558 s_K5_p_6269 s_K5_p_9435 s_K5_p_6272 s_K5_p_6275

theorem s_K5_p_9437 : FcLB (evalCNF [[3, 10], [5, 6], [11, 13], [2, 6, 13], [5, 10, 11]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9434 s_K5_p_9436

theorem s_K5_p_9438 : FcLB (evalCNF [[3, 10], [11, 13], [0, 5, 6], [2, 6, 13], [5, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9437

theorem s_K5_p_9439 : FcLB (evalCNF [[5, 6], [5, 10], [6, 13], [13, 14], [3, 10, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_540

theorem s_K5_p_9440 : FcLB (evalCNF [[5, 6], [5, 10], [13, 14], [2, 6, 13], [3, 10, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9439

theorem s_K5_p_9441 : FcLB (evalCNF [[5, 10], [13, 14], [0, 5, 6], [2, 6, 13], [3, 10, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9440

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9442 : FcLB (evalCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]]) 12 :=
  have hn : isNormCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 0 false = [[5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 0 true = [[2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 2 false = [[6, 13], [0, 5, 6], [3, 10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[6, 13], [0, 5, 6], [3, 10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 2 true = [[0, 5, 6], [3, 10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 6], [3, 10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 3 false = [[10, 14], [0, 5, 6], [2, 6, 13], [5, 10, 11], [11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[10, 14], [0, 5, 6], [2, 6, 13], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 3 true = [[0, 5, 6], [2, 6, 13], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 6], [2, 6, 13], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 5 false = [[0, 6], [10, 11], [2, 6, 13], [3, 10, 14], [11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [10, 11], [2, 6, 13], [3, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 5 true = [[2, 6, 13], [3, 10, 14], [11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 6, 13], [3, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 6 false = [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 6 true = [[3, 10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 10 false = [[3, 14], [5, 11], [0, 5, 6], [2, 6, 13], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[3, 14], [5, 11], [0, 5, 6], [2, 6, 13], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 10 true = [[0, 5, 6], [2, 6, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 6], [2, 6, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 11 false = [[5, 10], [13, 14], [0, 5, 6], [2, 6, 13], [3, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [13, 14], [0, 5, 6], [2, 6, 13], [3, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 11 true = [[0, 5, 6], [2, 6, 13], [3, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 13 false = [[2, 6], [11, 14], [0, 5, 6], [3, 10, 14], [5, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[2, 6], [11, 14], [0, 5, 6], [3, 10, 14], [5, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 13 true = [[0, 5, 6], [3, 10, 14], [5, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 6], [3, 10, 14], [5, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 14 false = [[3, 10], [11, 13], [0, 5, 6], [2, 6, 13], [5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[3, 10], [11, 13], [0, 5, 6], [2, 6, 13], [5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 14 true = [[0, 5, 6], [2, 6, 13], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 6], [2, 6, 13], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9416) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9416) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9416) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9418)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9416) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9416) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9416) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9416) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9415) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9416) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9416)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_9420) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_9420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9420) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9420) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9420) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9420) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9420) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9419) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9420) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9420)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9431) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9431) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9431) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9431) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9431) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_9427) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9431) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9438)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9418) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9418) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9418)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9418) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9418) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9432) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9418)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9418) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9418) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9441) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9418)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9418) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9418) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9425) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9418)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9418) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9418) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9438) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9418)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9432) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9441) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9425) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9438) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6283)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9432) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9432) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9441) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9432) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9432) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9425) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9432) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9432) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9438) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9432)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9441) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9441) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9425) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9441) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9441) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9438) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9441)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9425) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9425) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9438) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9425)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9443 : FcLB (evalCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [5, 10, 11], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9442

theorem s_K5_p_9444 : FcLB (evalCNF [[0, 5, 6], [2, 6, 13], [3, 10, 14], [1, 5, 10, 11], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9443

theorem s_K5_p_9445 : FcLB (evalCNF [[5, 6], [6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_543

theorem s_K5_p_9446 : FcLB (evalCNF [[5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9445

theorem s_K5_p_9447 : FcLB (evalCNF [[2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6290

theorem s_K5_p_9448 : FcLB (evalCNF [[0, 6], [10, 11], [2, 6, 12], [4, 11, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3135

theorem s_K5_p_9449 : FcLB (evalCNF [[6, 12], [0, 5, 6], [4, 11, 14], [5, 10, 11], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9445

theorem s_K5_p_9450 : FcLB (evalCNF [[0, 5, 6], [4, 11, 14], [5, 10, 11], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6296

theorem s_K5_p_9451 : FcLB (evalCNF [[2, 6], [5, 6], [10, 14], [4, 11, 14], [5, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9423

theorem s_K5_p_9452 : FcLB (evalCNF [[2, 6], [10, 14], [0, 5, 6], [4, 11, 14], [5, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9451

theorem s_K5_p_9453 : FcLB (evalCNF [[5, 6], [11, 14], [2, 6, 12], [5, 10, 11], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_543

theorem s_K5_p_9454 : FcLB (evalCNF [[11, 14], [0, 5, 6], [2, 6, 12], [5, 10, 11], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9453

theorem s_K5_p_9455 : FcLB (evalCNF [[5, 6], [6, 12], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9456 : FcLB (evalCNF [[5, 6], [6, 12], [10, 12, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9455

theorem s_K5_p_9457 : FcLB (evalCNF [[5, 6], [6, 12], [5, 10, 11], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9388 s_K5_p_9456

theorem s_K5_p_9458 : FcLB (evalCNF [[5, 6], [2, 6, 12], [5, 10, 11], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9457

theorem s_K5_p_9459 : FcLB (evalCNF [[0, 5, 6], [2, 6, 12], [5, 10, 11], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9458

theorem s_K5_p_9460 : FcLB (evalCNF [[4, 14], [5, 10], [0, 5, 6], [2, 6, 12], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9398

theorem s_K5_p_9461 : FcLB (evalCNF [[11], [5, 6], [6, 12], [10, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9455

theorem s_K5_p_9462 : FcLB (evalCNF [[5, 6], [6, 12], [10, 12], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9463 : FcLB (evalCNF [[4, 11], [5, 6], [6, 12], [10, 12], [5, 10, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9461 s_K5_p_9462

theorem s_K5_p_9464 : FcLB (evalCNF [[5, 6], [10, 12], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9465 : FcLB (evalCNF [[11], [5, 6], [10, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9403

theorem s_K5_p_9466 : FcLB (evalCNF [[4, 11], [5, 6], [10, 12], [5, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_9464 s_K5_p_6313 s_K5_p_9465 s_K5_p_6317 s_K5_p_6320

theorem s_K5_p_9467 : FcLB (evalCNF [[4, 11], [5, 6], [10, 12], [2, 6, 12], [5, 10, 11]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9463 s_K5_p_9466

theorem s_K5_p_9468 : FcLB (evalCNF [[4, 11], [10, 12], [0, 5, 6], [2, 6, 12], [5, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9467

theorem s_K5_p_9469 : FcLB (evalCNF [[5, 6], [5, 11], [6, 12], [12, 14], [4, 11, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_523

theorem s_K5_p_9470 : FcLB (evalCNF [[5, 6], [5, 11], [12, 14], [2, 6, 12], [4, 11, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9469

theorem s_K5_p_9471 : FcLB (evalCNF [[5, 11], [12, 14], [0, 5, 6], [2, 6, 12], [4, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9470

set_option maxHeartbeats 4000000 in
theorem s_K5_p_9472 : FcLB (evalCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]]) 12 :=
  have hn : isNormCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 0 false = [[5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 0 true = [[2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 2 false = [[6, 12], [0, 5, 6], [4, 11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[6, 12], [0, 5, 6], [4, 11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 2 true = [[0, 5, 6], [4, 11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 6], [4, 11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 4 false = [[11, 14], [0, 5, 6], [2, 6, 12], [5, 10, 11], [10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[11, 14], [0, 5, 6], [2, 6, 12], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 4 true = [[0, 5, 6], [2, 6, 12], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 6], [2, 6, 12], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 5 false = [[0, 6], [10, 11], [2, 6, 12], [4, 11, 14], [10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [10, 11], [2, 6, 12], [4, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 5 true = [[2, 6, 12], [4, 11, 14], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 6, 12], [4, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 6 false = [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 6 true = [[4, 11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[4, 11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 10 false = [[5, 11], [12, 14], [0, 5, 6], [2, 6, 12], [4, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [12, 14], [0, 5, 6], [2, 6, 12], [4, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 10 true = [[0, 5, 6], [2, 6, 12], [4, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 11 false = [[4, 14], [5, 10], [0, 5, 6], [2, 6, 12], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[4, 14], [5, 10], [0, 5, 6], [2, 6, 12], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 11 true = [[0, 5, 6], [2, 6, 12], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6], [2, 6, 12], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 12 false = [[2, 6], [10, 14], [0, 5, 6], [4, 11, 14], [5, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[2, 6], [10, 14], [0, 5, 6], [4, 11, 14], [5, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 12 true = [[0, 5, 6], [4, 11, 14], [5, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 6], [4, 11, 14], [5, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 14 false = [[4, 11], [10, 12], [0, 5, 6], [2, 6, 12], [5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[4, 11], [10, 12], [0, 5, 6], [2, 6, 12], [5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 14 true = [[0, 5, 6], [2, 6, 12], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 6], [2, 6, 12], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 6, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_9447) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_9447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9447) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9447) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9447) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9447) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9447) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9447) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9446) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9447) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9447)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_9450) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_9450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9450) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9450) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9450) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9450) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9450) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9449) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9450) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9450)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_9459) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_9459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9459) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9459) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9459) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9459) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_9454) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9459) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9468)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_9448) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9448) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_9448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9448) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9448) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9471) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_9448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9448) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9448) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9460) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9448) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9448) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9452) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9448) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9448) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9468) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9448)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_9471) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9460) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9452) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9468) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6328)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9471) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9471) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9460) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9471) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9471) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9452) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9471) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9471) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9468) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9471)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9460) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9460) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9452) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9460) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9460) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9468) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9460)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9452) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9452) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9468) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9452)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_9473 : FcLB (evalCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [5, 10, 11], [3, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9472

theorem s_K5_p_9474 : FcLB (evalCNF [[0, 5, 6], [2, 6, 12], [4, 11, 14], [1, 5, 10, 11], [3, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9473

theorem s_K5_p_9475 : FcLB (evalCNF [[5, 6], [10, 12], [4, 11, 13], [5, 10, 11], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_559

theorem s_K5_p_9476 : FcLB (evalCNF [[5, 6], [3, 10, 12], [4, 11, 13], [5, 10, 11], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9475

theorem s_K5_p_9477 : FcLB (evalCNF [[5, 6], [3, 10, 12], [4, 11, 13], [5, 10, 11], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9476

theorem s_K5_p_9478 : FcLB (evalCNF [[5, 6], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9477

theorem s_K5_p_9479 : FcLB (evalCNF [[1, 10, 11], [3, 10, 12], [4, 11, 13], [2, 6, 12, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2916

theorem s_K5_p_9480 : FcLB (evalCNF [[3, 10, 12], [4, 11, 13], [1, 5, 10, 11], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9479

theorem s_K5_p_9481 : FcLB (evalCNF [[0, 6], [1, 10, 11], [3, 10, 12], [4, 11, 13], [2, 6, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3144

theorem s_K5_p_9482 : FcLB (evalCNF [[0, 5], [2, 12, 13], [3, 10, 12], [4, 11, 13], [1, 5, 10, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6350

theorem s_K5_p_9483 : FcLB (evalCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [5, 10, 11], [2, 6, 12, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9477

theorem s_K5_p_9484 : FcLB (evalCNF [[3, 12], [4, 13], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_9485 : FcLB (evalCNF [[6], [3, 12], [4, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8616

theorem s_K5_p_9486 : FcLB (evalCNF [[6], [12], [4, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8618

theorem s_K5_p_9487 : FcLB (evalCNF [[0, 6], [3, 12], [4, 13], [6, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_9484 s_K5_p_3086 s_K5_p_9485 s_K5_p_3287 s_K5_p_9486

theorem s_K5_p_9488 : FcLB (evalCNF [[0, 6], [3, 12], [4, 13], [2, 6, 12, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9487

theorem s_K5_p_9489 : FcLB (evalCNF [[0, 6], [3, 12], [4, 11, 13], [2, 6, 12, 13]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9488

theorem s_K5_p_9490 : FcLB (evalCNF [[0, 6], [3, 10, 12], [4, 11, 13], [2, 6, 12, 13]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9489

theorem s_K5_p_9491 : FcLB (evalCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9490

theorem s_K5_p_9492 : FcLB (evalCNF [[3, 12], [5, 6], [1, 5, 11], [4, 11, 13], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9370

theorem s_K5_p_9493 : FcLB (evalCNF [[3, 12], [5, 6], [1, 5, 11], [4, 11, 13], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9492

theorem s_K5_p_9494 : FcLB (evalCNF [[3, 12], [0, 5, 6], [1, 5, 11], [4, 11, 13], [2, 6, 12, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9493

theorem s_K5_p_9495 : FcLB (evalCNF [[4, 13], [5, 6], [1, 5, 10], [3, 10, 12], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9406

theorem s_K5_p_9496 : FcLB (evalCNF [[4, 13], [5, 6], [1, 5, 10], [3, 10, 12], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9495

theorem s_K5_p_9497 : FcLB (evalCNF [[4, 13], [0, 5, 6], [1, 5, 10], [3, 10, 12], [2, 6, 12, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9496

theorem s_K5_p_9498 : FcLB (evalCNF [[5, 6], [3, 10, 12], [4, 11, 13], [6, 12, 13], [1, 5, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9476

theorem s_K5_p_9499 : FcLB (evalCNF [[0, 5, 6], [3, 10, 12], [4, 11, 13], [6, 12, 13], [1, 5, 10, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9498

end FcKernel.Certs
