import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c7
import FcKernel.Certs.K5_p_c8
import FcKernel.Certs.K5_p_c10
import FcKernel.Certs.K5_p_c16
import FcKernel.Certs.K5_p_c17
import FcKernel.Certs.K5_p_c18
import FcKernel.Certs.K5_p_c23
import FcKernel.Certs.K5_p_c24
import FcKernel.Certs.K5_p_c25
import FcKernel.Certs.K5_p_c26
import FcKernel.Certs.K5_p_c27
import FcKernel.Certs.K5_p_c29

namespace FcKernel.Certs

theorem s_K5_p_7500 : FcLB (evalCNF [[4, 11], [5, 7], [5, 10, 11], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_663

theorem s_K5_p_7501 : FcLB (evalCNF [[2, 12], [4, 11], [5, 7], [5, 10, 11], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7500

theorem s_K5_p_7502 : FcLB (evalCNF [[2, 12], [4, 11], [5, 10, 11], [7, 10, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7503 : FcLB (evalCNF [[4, 11], [0, 5, 7], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6293

theorem s_K5_p_7504 : FcLB (evalCNF [[12], [4, 11], [0, 5, 7], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7503

theorem s_K5_p_7505 : FcLB (evalCNF [[4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7500

theorem s_K5_p_7506 : FcLB (evalCNF [[4, 11], [5, 7], [7, 10], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6080

theorem s_K5_p_7507 : FcLB (evalCNF [[4, 11], [7, 10], [0, 5, 7], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7506

theorem s_K5_p_7508 : FcLB (evalCNF [[2], [4, 11], [7, 10], [0, 5, 7], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7507

theorem s_K5_p_7509 : FcLB (evalCNF [[2, 12], [0, 5, 7], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1924

theorem s_K5_p_7510 : FcLB (evalCNF [[11], [2, 12], [0, 5, 7], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7509

theorem s_K5_p_7511 : FcLB (evalCNF [[2, 12], [5, 7], [5, 10, 11], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_663

theorem s_K5_p_7512 : FcLB (evalCNF [[2, 12], [0, 5, 7], [5, 10, 11], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7511

theorem s_K5_p_7513 : FcLB (evalCNF [[2, 12], [5, 10], [0, 5, 7], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7410

theorem s_K5_p_7514 : FcLB (evalCNF [[4], [2, 12], [5, 10], [0, 5, 7], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7513

theorem s_K5_p_7515 : FcLB (evalCNF [[4, 11], [5, 7], [5, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7516 : FcLB (evalCNF [[12], [4, 11], [5, 7], [5, 11]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7515

theorem s_K5_p_7517 : FcLB (evalCNF [[4, 11], [5, 7], [5, 11], [7, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7518 : FcLB (evalCNF [[2, 12], [4, 11], [5, 7], [5, 11], [7, 12]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7516 s_K5_p_7517

theorem s_K5_p_7519 : FcLB (evalCNF [[2, 12], [4, 11], [5, 11], [7, 12], [0, 5, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7518

theorem s_K5_p_7520 : FcLB (evalCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]]) 10 :=
  have hn : isNormCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr0_0 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 0 false = [[2, 12], [4, 11], [5, 7], [5, 10, 11], [7, 10, 12]] := rfl
  have hr1_0 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 0 true = [[2, 12], [4, 11], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_0 : isNormCNF [[2, 12], [4, 11], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 2 false = [[12], [4, 11], [0, 5, 7], [5, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[12], [4, 11], [0, 5, 7], [5, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 2 true = [[4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_2 : isNormCNF [[4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr0_4 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 4 false = [[11], [2, 12], [0, 5, 7], [7, 10, 12]] := rfl
  have hn0_4 : isNormCNF [[11], [2, 12], [0, 5, 7], [7, 10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 4 true = [[2, 12], [0, 5, 7], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_4 : isNormCNF [[2, 12], [0, 5, 7], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr0_5 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 5 false = [[0, 7], [2, 12], [4, 11], [10, 11], [7, 10, 12]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [2, 12], [4, 11], [10, 11], [7, 10, 12]] = true := rfl
  have hr1_5 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 5 true = [[2, 12], [4, 11], [7, 10, 12]] := rfl
  have hn1_5 : isNormCNF [[2, 12], [4, 11], [7, 10, 12]] = true := rfl
  have hr0_7 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 7 false = [[0, 5], [2, 12], [4, 11], [10, 12], [5, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [2, 12], [4, 11], [10, 12], [5, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 7 true = [[2, 12], [4, 11], [5, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 12], [4, 11], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 10 false = [[2, 12], [4, 11], [5, 11], [7, 12], [0, 5, 7]] := rfl
  have hn0_10 : isNormCNF [[2, 12], [4, 11], [5, 11], [7, 12], [0, 5, 7]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 10 true = [[2, 12], [4, 11], [0, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[2, 12], [4, 11], [0, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 11 false = [[4], [2, 12], [5, 10], [0, 5, 7], [7, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[4], [2, 12], [5, 10], [0, 5, 7], [7, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 11 true = [[2, 12], [0, 5, 7], [7, 10, 12]] := rfl
  have hn1_11 : isNormCNF [[2, 12], [0, 5, 7], [7, 10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 12 false = [[2], [4, 11], [7, 10], [0, 5, 7], [5, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[2], [4, 11], [7, 10], [0, 5, 7], [5, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] 12 true = [[4, 11], [0, 5, 7], [5, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[4, 11], [0, 5, 7], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 7, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7502) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7502) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7502) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7502) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7502) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7502) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7501) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7502) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7502)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7505) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7505) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7505) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7505) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7505) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7504) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7508) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7505) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_7505)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7510) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7510) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7512) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7510) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7510) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7512) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7510) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7510) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7512) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7510) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7514) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7512) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_7512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7510) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7510) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7512) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7512)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7519) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7514) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7508) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2213)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7519) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7514) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7508) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6322)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7519) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7519) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7514) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7519)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7519) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7519) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7508) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7519)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7514) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7514) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7508) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7514)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7521 : FcLB (evalCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]]) 12 :=
  have hn : isNormCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 0 false = [[2, 12], [5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 0 true = [[2, 12], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 12], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 2 false = [[12], [0, 5, 7], [4, 11, 14], [5, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[12], [0, 5, 7], [4, 11, 14], [5, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 2 true = [[0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 4 false = [[2, 12], [11, 14], [0, 5, 7], [5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[2, 12], [11, 14], [0, 5, 7], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 4 true = [[2, 12], [0, 5, 7], [5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[2, 12], [0, 5, 7], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 5 false = [[0, 7], [2, 12], [10, 11], [4, 11, 14], [7, 10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [2, 12], [10, 11], [4, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 5 true = [[2, 12], [4, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12], [4, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 7 false = [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 7 true = [[2, 12], [4, 11, 14], [5, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 12], [4, 11, 14], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 10 false = [[2, 12], [5, 11], [0, 5, 7], [4, 11, 14], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[2, 12], [5, 11], [0, 5, 7], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 10 true = [[2, 12], [0, 5, 7], [4, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 12], [0, 5, 7], [4, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 11 false = [[2, 12], [4, 14], [5, 10], [0, 5, 7], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[2, 12], [4, 14], [5, 10], [0, 5, 7], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 11 true = [[2, 12], [0, 5, 7], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 12], [0, 5, 7], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 12 false = [[2], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[2], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 12 true = [[0, 5, 7], [4, 11, 14], [5, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7], [4, 11, 14], [5, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 14 false = [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [7, 10, 12, 14]] 14 true = [[2, 12], [0, 5, 7], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 12], [0, 5, 7], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 7, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7474) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7474) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7474) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7474) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7474) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7474) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7474) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7471) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7474) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7474)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7491) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7492)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km3 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7492)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km3 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7492)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7496) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7492)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7497) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7492)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7499) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7499) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_7492)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7492) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7492)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7491) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7491) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7491) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7491) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7491) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7489) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7491) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7520)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7496) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7497) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7499) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2189)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7496) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7497) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7499) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6328) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6328)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7496) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7496) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7497) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7496) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7496) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7499) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7496) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7496) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7520)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7497) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7497) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7499) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7497) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7497) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7497)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7499) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7499) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7499)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7522 : FcLB (evalCNF [[2, 12], [0, 5, 7], [4, 11, 14], [5, 10, 11], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7521

theorem s_K5_p_7523 : FcLB (evalCNF [[2, 12], [0, 5, 7], [4, 11, 14], [1, 5, 10, 11], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7522

theorem s_K5_p_7524 : FcLB (evalCNF [[5, 7], [12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_665

theorem s_K5_p_7525 : FcLB (evalCNF [[5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7524

theorem s_K5_p_7526 : FcLB (evalCNF [[11, 13], [12, 13], [7, 10, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_339

theorem s_K5_p_7527 : FcLB (evalCNF [[11, 13], [12, 13], [5, 10, 11], [7, 10, 12]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1939 s_K5_p_7526

theorem s_K5_p_7528 : FcLB (evalCNF [[12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7527

theorem s_K5_p_7529 : FcLB (evalCNF [[2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7528

theorem s_K5_p_7530 : FcLB (evalCNF [[12, 13], [0, 5, 7], [4, 11, 13], [5, 10, 11], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7524

theorem s_K5_p_7531 : FcLB (evalCNF [[0, 5, 7], [4, 11, 13], [5, 10, 11], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7505

theorem s_K5_p_7532 : FcLB (evalCNF [[2, 13], [5, 7], [7, 10], [4, 11, 13], [5, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7464

theorem s_K5_p_7533 : FcLB (evalCNF [[2, 13], [7, 10], [0, 5, 7], [4, 11, 13], [5, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7532

theorem s_K5_p_7534 : FcLB (evalCNF [[5, 7], [11, 13], [2, 12, 13], [5, 10, 11], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_665

theorem s_K5_p_7535 : FcLB (evalCNF [[11, 13], [0, 5, 7], [2, 12, 13], [5, 10, 11], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7534

theorem s_K5_p_7536 : FcLB (evalCNF [[0, 5, 7], [2, 12, 13], [5, 10, 11], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7512

theorem s_K5_p_7537 : FcLB (evalCNF [[4, 13], [5, 10], [0, 5, 7], [2, 12, 13], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7424

theorem s_K5_p_7538 : FcLB (evalCNF [[5, 7], [5, 11], [7, 12], [12, 13], [4, 11, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_350

theorem s_K5_p_7539 : FcLB (evalCNF [[5, 7], [5, 11], [7, 12], [2, 12, 13], [4, 11, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7538

theorem s_K5_p_7540 : FcLB (evalCNF [[5, 11], [7, 12], [0, 5, 7], [2, 12, 13], [4, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7539

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7541 : FcLB (evalCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]]) 12 :=
  have hn : isNormCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 0 false = [[5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 0 true = [[2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_0 : isNormCNF [[2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 2 false = [[12, 13], [0, 5, 7], [4, 11, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn0_2 : isNormCNF [[12, 13], [0, 5, 7], [4, 11, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 2 true = [[0, 5, 7], [4, 11, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7], [4, 11, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 4 false = [[11, 13], [0, 5, 7], [2, 12, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn0_4 : isNormCNF [[11, 13], [0, 5, 7], [2, 12, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 4 true = [[0, 5, 7], [2, 12, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 7], [2, 12, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 5 false = [[0, 7], [10, 11], [2, 12, 13], [4, 11, 13], [7, 10, 12]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [10, 11], [2, 12, 13], [4, 11, 13], [7, 10, 12]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 5 true = [[2, 12, 13], [4, 11, 13], [7, 10, 12]] := rfl
  have hn1_5 : isNormCNF [[2, 12, 13], [4, 11, 13], [7, 10, 12]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 7 false = [[0, 5], [10, 12], [2, 12, 13], [4, 11, 13], [5, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [10, 12], [2, 12, 13], [4, 11, 13], [5, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 7 true = [[2, 12, 13], [4, 11, 13], [5, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 12, 13], [4, 11, 13], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 10 false = [[5, 11], [7, 12], [0, 5, 7], [2, 12, 13], [4, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [7, 12], [0, 5, 7], [2, 12, 13], [4, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 10 true = [[0, 5, 7], [2, 12, 13], [4, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 11 false = [[4, 13], [5, 10], [0, 5, 7], [2, 12, 13], [7, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[4, 13], [5, 10], [0, 5, 7], [2, 12, 13], [7, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 11 true = [[0, 5, 7], [2, 12, 13], [7, 10, 12]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 7], [2, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 12 false = [[2, 13], [7, 10], [0, 5, 7], [4, 11, 13], [5, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[2, 13], [7, 10], [0, 5, 7], [4, 11, 13], [5, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 12 true = [[0, 5, 7], [4, 11, 13], [5, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7], [4, 11, 13], [5, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 13 false = [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [4, 11], [0, 5, 7], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [7, 10, 12]] 13 true = [[0, 5, 7], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7], [5, 10, 11], [7, 10, 12]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 7, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7529) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7529) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7529) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7529) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6349)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7529) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7529) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7529) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7525) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7529) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7529)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7531) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7531) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7531) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7531) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7531) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7531) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7533)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7530) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7531) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7520)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7536) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7536) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7536) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7536) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7536) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7535) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7536) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7520)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2248) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2248) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6349) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2248) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2248) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7540) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2248) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2248) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7537) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2248) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2248) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7533) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2248) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2248) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2248)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6349) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6349) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7540) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6349)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6349) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6349) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7537) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6349)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6349) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6349) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7533) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6349)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6349) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6349) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6349)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7540) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7540) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7537) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7540) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7540) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7533) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7540) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7540) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7540)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7537) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7537) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7533) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7537) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7537) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7537)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7533) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7533) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7520) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7533)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7542 : FcLB (evalCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [5, 10, 11], [3, 7, 10, 12]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7541

theorem s_K5_p_7543 : FcLB (evalCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [1, 5, 10, 11], [3, 7, 10, 12]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7542

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7544 : FcLB (evalCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]]) 16 :=
  have hn : isNormCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 0 false = [[5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 0 true = [[2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 1 false = [[0, 5, 7], [2, 12, 13], [5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 7], [2, 12, 13], [5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 1 true = [[0, 5, 7], [2, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 2 false = [[12, 13], [0, 5, 7], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[12, 13], [0, 5, 7], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 2 true = [[0, 5, 7], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 3 false = [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 3 true = [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 4 false = [[0, 5, 7], [2, 12, 13], [11, 13, 14], [1, 5, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 5, 7], [2, 12, 13], [11, 13, 14], [1, 5, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 4 true = [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 5 false = [[0, 7], [1, 10, 11], [2, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [1, 10, 11], [2, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 5 true = [[2, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 7 false = [[0, 5], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 7 true = [[2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 10 false = [[0, 5, 7], [1, 5, 11], [2, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 5, 7], [1, 5, 11], [2, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 10 true = [[0, 5, 7], [2, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 11 false = [[0, 5, 7], [1, 5, 10], [2, 12, 13], [4, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5, 7], [1, 5, 10], [2, 12, 13], [4, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 11 true = [[0, 5, 7], [2, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 7], [2, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 12 false = [[2, 13], [0, 5, 7], [1, 5, 10, 11], [3, 7, 10, 14], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 13], [0, 5, 7], [1, 5, 10, 11], [3, 7, 10, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 12 true = [[0, 5, 7], [1, 5, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7], [1, 5, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 13 false = [[2, 12], [0, 5, 7], [4, 11, 14], [1, 5, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [0, 5, 7], [4, 11, 14], [1, 5, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 13 true = [[0, 5, 7], [1, 5, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7], [1, 5, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 14 false = [[0, 5, 7], [2, 12, 13], [4, 11, 13], [1, 5, 10, 11], [3, 7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [1, 5, 10, 11], [3, 7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 14 true = [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7344) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7345) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7345)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7523) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7346)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7354) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7354) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7354) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7354) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7354) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7354) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7354) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7354) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7348) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7354) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7354)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7357) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7357) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7357) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7523) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7357) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7357) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7361) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7361) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7523) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7361) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7361) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7523) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4177)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7523) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6654)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7523) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7396)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7523) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7433) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7433)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7523) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7469) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7469)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7523) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7523) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7523)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7545 : FcLB (evalCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_387

theorem s_K5_p_7546 : FcLB (evalCNF [[5, 7], [5, 9, 11], [9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7545

theorem s_K5_p_7547 : FcLB (evalCNF [[5, 7], [5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7546

theorem s_K5_p_7548 : FcLB (evalCNF [[5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7547

theorem s_K5_p_7549 : FcLB (evalCNF [[1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4392

theorem s_K5_p_7550 : FcLB (evalCNF [[0, 5, 7], [5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7547

theorem s_K5_p_7551 : FcLB (evalCNF [[5, 7], [9, 12, 13], [1, 5, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7546

theorem s_K5_p_7552 : FcLB (evalCNF [[0, 5, 7], [9, 12, 13], [1, 5, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7551

theorem s_K5_p_7553 : FcLB (evalCNF [[5, 7], [5, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7545

theorem s_K5_p_7554 : FcLB (evalCNF [[5, 7], [7, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7553

theorem s_K5_p_7555 : FcLB (evalCNF [[0, 5, 7], [7, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7554

theorem s_K5_p_7556 : FcLB (evalCNF [[5, 7], [5, 9, 11], [9, 12, 13], [11, 13, 14], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_387

theorem s_K5_p_7557 : FcLB (evalCNF [[5, 7], [5, 9, 11], [11, 13, 14], [2, 9, 12, 13], [3, 7, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7556

theorem s_K5_p_7558 : FcLB (evalCNF [[5, 7], [11, 13, 14], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7557

theorem s_K5_p_7559 : FcLB (evalCNF [[0, 5, 7], [11, 13, 14], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7558

theorem s_K5_p_7560 : FcLB (evalCNF [[5, 7], [5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_368

theorem s_K5_p_7561 : FcLB (evalCNF [[5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7560

theorem s_K5_p_7562 : FcLB (evalCNF [[1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1968

theorem s_K5_p_7563 : FcLB (evalCNF [[0, 5], [12, 14], [1, 5, 9], [4, 13, 14], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6370

theorem s_K5_p_7564 : FcLB (evalCNF [[5, 9], [0, 5, 7], [4, 13, 14], [7, 12, 14], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7560

theorem s_K5_p_7565 : FcLB (evalCNF [[0, 5, 7], [4, 13, 14], [7, 12, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1975

theorem s_K5_p_7566 : FcLB (evalCNF [[1, 5], [5, 7], [12, 13], [4, 13, 14], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7370

theorem s_K5_p_7567 : FcLB (evalCNF [[1, 5], [12, 13], [0, 5, 7], [4, 13, 14], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7566

theorem s_K5_p_7568 : FcLB (evalCNF [[5, 7], [13, 14], [1, 5, 9], [7, 12, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_368

theorem s_K5_p_7569 : FcLB (evalCNF [[13, 14], [0, 5, 7], [1, 5, 9], [7, 12, 14], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7568

theorem s_K5_p_7570 : FcLB (evalCNF [[5, 7], [5, 9], [9, 12], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7571 : FcLB (evalCNF [[5, 7], [5, 9], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_411

theorem s_K5_p_7572 : FcLB (evalCNF [[5, 7], [5, 9], [7, 12, 14], [9, 12, 13]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7570 s_K5_p_7571

theorem s_K5_p_7573 : FcLB (evalCNF [[5, 7], [1, 5, 9], [7, 12, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7572

theorem s_K5_p_7574 : FcLB (evalCNF [[0, 5, 7], [1, 5, 9], [7, 12, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7573

theorem s_K5_p_7575 : FcLB (evalCNF [[4, 14], [5, 7], [5, 9], [9, 12], [7, 12, 14]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_380 s_K5_p_7570

theorem s_K5_p_7576 : FcLB (evalCNF [[5], [9, 12]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_256

theorem s_K5_p_7577 : FcLB (evalCNF [[5, 7], [9, 12]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7576

theorem s_K5_p_7578 : FcLB (evalCNF [[14], [5, 7], [9, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7577

theorem s_K5_p_7579 : FcLB (evalCNF [[4, 14], [5, 7], [9, 12], [7, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_381 s_K5_p_1981 s_K5_p_7578 s_K5_p_1987 s_K5_p_1991

theorem s_K5_p_7580 : FcLB (evalCNF [[4, 14], [5, 7], [9, 12], [1, 5, 9], [7, 12, 14]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7575 s_K5_p_7579

theorem s_K5_p_7581 : FcLB (evalCNF [[4, 14], [9, 12], [0, 5, 7], [1, 5, 9], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7580

theorem s_K5_p_7582 : FcLB (evalCNF [[5, 7], [5, 9], [7, 12], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7583 : FcLB (evalCNF [[4, 13], [5, 7], [5, 9], [7, 12], [9, 12, 13]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_412 s_K5_p_7582

theorem s_K5_p_7584 : FcLB (evalCNF [[5], [7, 12]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_262

theorem s_K5_p_7585 : FcLB (evalCNF [[5, 9], [7, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7584

theorem s_K5_p_7586 : FcLB (evalCNF [[13], [5, 9], [7, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7585

theorem s_K5_p_7587 : FcLB (evalCNF [[4, 13], [5, 9], [7, 12], [9, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_413 s_K5_p_1994 s_K5_p_7586 s_K5_p_2000 s_K5_p_2004

theorem s_K5_p_7588 : FcLB (evalCNF [[4, 13], [5, 9], [7, 12], [0, 5, 7], [9, 12, 13]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7583 s_K5_p_7587

theorem s_K5_p_7589 : FcLB (evalCNF [[4, 13], [7, 12], [0, 5, 7], [1, 5, 9], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7588

theorem s_K5_p_7590 : FcLB (evalCNF [[5, 7], [5, 9], [7, 14], [9, 13], [4, 13, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_367

theorem s_K5_p_7591 : FcLB (evalCNF [[5, 7], [7, 14], [9, 13], [1, 5, 9], [4, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7590

theorem s_K5_p_7592 : FcLB (evalCNF [[7, 14], [9, 13], [0, 5, 7], [1, 5, 9], [4, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7591

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7593 : FcLB (evalCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]]) 12 :=
  have hn : isNormCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 0 false = [[5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 0 true = [[1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 1 false = [[5, 9], [0, 5, 7], [4, 13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[5, 9], [0, 5, 7], [4, 13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 1 true = [[0, 5, 7], [4, 13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 7], [4, 13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 4 false = [[13, 14], [0, 5, 7], [1, 5, 9], [7, 12, 14], [9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[13, 14], [0, 5, 7], [1, 5, 9], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 4 true = [[0, 5, 7], [1, 5, 9], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 7], [1, 5, 9], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 5 false = [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 5 true = [[4, 13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[4, 13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 7 false = [[0, 5], [12, 14], [1, 5, 9], [4, 13, 14], [9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [12, 14], [1, 5, 9], [4, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 7 true = [[1, 5, 9], [4, 13, 14], [9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 9], [4, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 9 false = [[1, 5], [12, 13], [0, 5, 7], [4, 13, 14], [7, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 5], [12, 13], [0, 5, 7], [4, 13, 14], [7, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 9 true = [[0, 5, 7], [4, 13, 14], [7, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 7], [4, 13, 14], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 12 false = [[7, 14], [9, 13], [0, 5, 7], [1, 5, 9], [4, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[7, 14], [9, 13], [0, 5, 7], [1, 5, 9], [4, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 12 true = [[0, 5, 7], [1, 5, 9], [4, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 13 false = [[4, 14], [9, 12], [0, 5, 7], [1, 5, 9], [7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[4, 14], [9, 12], [0, 5, 7], [1, 5, 9], [7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 13 true = [[0, 5, 7], [1, 5, 9], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7], [1, 5, 9], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 14 false = [[4, 13], [7, 12], [0, 5, 7], [1, 5, 9], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[4, 13], [7, 12], [0, 5, 7], [1, 5, 9], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 14 true = [[0, 5, 7], [1, 5, 9], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 7], [1, 5, 9], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 7, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7562) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7562) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7562) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7562) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7563)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7562) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7562) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7562) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7561) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7562) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7562)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7565) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7565) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7565) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7565) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7567)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7565) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7565) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7564) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7565) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7565)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7574) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7574) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7574) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7574) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7574) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7569) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7574) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7589)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7563) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7567) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7592) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7581) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7589) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2012)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7563) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7563) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7567) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7563)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7563) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7563) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7592) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7563)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7563) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7563) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7581) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7563)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7563) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7563) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7589) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7563)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7567) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7567) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7592) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7567)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7567) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7567) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7581) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7567)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7567) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7567) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7589) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7567)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7592) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7592) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7581) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7592) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7592) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7589) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7592)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7581) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7581) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7589) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7581)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7594 : FcLB (evalCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [9, 12, 13], [3, 7, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7593

theorem s_K5_p_7595 : FcLB (evalCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [2, 9, 12, 13], [3, 7, 12, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7594

theorem s_K5_p_7596 : FcLB (evalCNF [[5, 7], [9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_369

theorem s_K5_p_7597 : FcLB (evalCNF [[5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7596

theorem s_K5_p_7598 : FcLB (evalCNF [[2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6377

theorem s_K5_p_7599 : FcLB (evalCNF [[0, 7], [9, 11], [2, 9, 13], [3, 7, 14], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4477

theorem s_K5_p_7600 : FcLB (evalCNF [[9, 13], [0, 5, 7], [3, 7, 14], [5, 9, 11], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7596

theorem s_K5_p_7601 : FcLB (evalCNF [[5, 7], [7, 14], [11, 13, 14]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_382

theorem s_K5_p_7602 : FcLB (evalCNF [[5, 7], [7, 14], [5, 9, 11], [11, 13, 14]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7375 s_K5_p_7601

theorem s_K5_p_7603 : FcLB (evalCNF [[5, 7], [3, 7, 14], [5, 9, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7602

theorem s_K5_p_7604 : FcLB (evalCNF [[0, 5, 7], [3, 7, 14], [5, 9, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7603

theorem s_K5_p_7605 : FcLB (evalCNF [[5, 7], [7, 14], [11, 14], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7606 : FcLB (evalCNF [[2, 9], [5, 7], [7, 14], [11, 14], [5, 9, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_383 s_K5_p_7605

theorem s_K5_p_7607 : FcLB (evalCNF [[9], [5, 7], [11, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6037

theorem s_K5_p_7608 : FcLB (evalCNF [[2, 9], [5, 7], [11, 14], [5, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_384 s_K5_p_6382 s_K5_p_7607 s_K5_p_6385 s_K5_p_6388

theorem s_K5_p_7609 : FcLB (evalCNF [[2, 9], [5, 7], [11, 14], [3, 7, 14], [5, 9, 11]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7606 s_K5_p_7608

theorem s_K5_p_7610 : FcLB (evalCNF [[2, 9], [11, 14], [0, 5, 7], [3, 7, 14], [5, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7609

theorem s_K5_p_7611 : FcLB (evalCNF [[5, 7], [7, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_369

theorem s_K5_p_7612 : FcLB (evalCNF [[7, 14], [0, 5, 7], [2, 9, 13], [5, 9, 11], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7611

theorem s_K5_p_7613 : FcLB (evalCNF [[0, 5, 7], [2, 9, 13], [5, 9, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6395

theorem s_K5_p_7614 : FcLB (evalCNF [[5, 7], [9, 13], [11, 13], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4491

theorem s_K5_p_7615 : FcLB (evalCNF [[3, 7], [5, 7], [9, 13], [11, 13], [5, 9, 11]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6152 s_K5_p_7614

theorem s_K5_p_7616 : FcLB (evalCNF [[3, 7], [5, 7], [11, 13], [2, 9, 13], [5, 9, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7615

theorem s_K5_p_7617 : FcLB (evalCNF [[3, 7], [11, 13], [0, 5, 7], [2, 9, 13], [5, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7616

theorem s_K5_p_7618 : FcLB (evalCNF [[5, 7], [5, 9], [9, 13], [13, 14], [3, 7, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_367

theorem s_K5_p_7619 : FcLB (evalCNF [[5, 7], [5, 9], [13, 14], [2, 9, 13], [3, 7, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7618

theorem s_K5_p_7620 : FcLB (evalCNF [[5, 9], [13, 14], [0, 5, 7], [2, 9, 13], [3, 7, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7619

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7621 : FcLB (evalCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]]) 12 :=
  have hn : isNormCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 0 false = [[5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 0 true = [[2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 2 false = [[9, 13], [0, 5, 7], [3, 7, 14], [5, 9, 11], [11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[9, 13], [0, 5, 7], [3, 7, 14], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 2 true = [[0, 5, 7], [3, 7, 14], [5, 9, 11], [11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7], [3, 7, 14], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 3 false = [[7, 14], [0, 5, 7], [2, 9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[7, 14], [0, 5, 7], [2, 9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 3 true = [[0, 5, 7], [2, 9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 7], [2, 9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 5 false = [[0, 7], [9, 11], [2, 9, 13], [3, 7, 14], [11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [9, 11], [2, 9, 13], [3, 7, 14], [11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 5 true = [[2, 9, 13], [3, 7, 14], [11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 13], [3, 7, 14], [11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 7 false = [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 7 true = [[2, 9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 9 false = [[2, 13], [5, 11], [0, 5, 7], [3, 7, 14], [11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[2, 13], [5, 11], [0, 5, 7], [3, 7, 14], [11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 9 true = [[0, 5, 7], [3, 7, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 7], [3, 7, 14], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 11 false = [[5, 9], [13, 14], [0, 5, 7], [2, 9, 13], [3, 7, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 9], [13, 14], [0, 5, 7], [2, 9, 13], [3, 7, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 11 true = [[0, 5, 7], [2, 9, 13], [3, 7, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 13 false = [[2, 9], [11, 14], [0, 5, 7], [3, 7, 14], [5, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[2, 9], [11, 14], [0, 5, 7], [3, 7, 14], [5, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 13 true = [[0, 5, 7], [3, 7, 14], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7], [3, 7, 14], [5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 14 false = [[3, 7], [11, 13], [0, 5, 7], [2, 9, 13], [5, 9, 11]] := rfl
  have hn0_14 : isNormCNF [[3, 7], [11, 13], [0, 5, 7], [2, 9, 13], [5, 9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [11, 13, 14]] 14 true = [[0, 5, 7], [2, 9, 13], [5, 9, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 7], [2, 9, 13], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 7, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7598) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7598) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7598) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7598) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7598) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7598) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7598) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7597) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7598) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7598)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7604) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7604) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7604) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7604) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7454)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7604) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7604) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7600) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7604) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7604)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7613) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7613) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7613) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7613) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7613) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7612) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7613) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7617)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7599) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7599) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7599) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7599) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7454) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7599) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7599) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7620) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7599) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7599) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7610) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7599) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7599) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7617) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7599)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7454) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7620) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7610) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7617) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6404)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7454) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7454) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7620) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7454)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7454) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7454) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7610) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7454)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7454) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7454) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7617) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7454)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7620) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7620) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7610) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7620) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7620) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7617) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7620)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7610) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7610) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7617) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7610)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7622 : FcLB (evalCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [5, 9, 11], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7621

theorem s_K5_p_7623 : FcLB (evalCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [1, 5, 9, 11], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7622

theorem s_K5_p_7624 : FcLB (evalCNF [[5, 7], [9, 12], [4, 11, 14], [5, 9, 11], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_385

theorem s_K5_p_7625 : FcLB (evalCNF [[5, 7], [9, 12], [4, 11, 14], [5, 9, 11], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7624

theorem s_K5_p_7626 : FcLB (evalCNF [[5, 7], [2, 9, 12], [4, 11, 14], [5, 9, 11], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7625

theorem s_K5_p_7627 : FcLB (evalCNF [[5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7626

theorem s_K5_p_7628 : FcLB (evalCNF [[1, 9, 11], [2, 9, 12], [4, 11, 14], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4045

theorem s_K5_p_7629 : FcLB (evalCNF [[2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7628

theorem s_K5_p_7630 : FcLB (evalCNF [[0, 7], [9, 12], [1, 9, 11], [4, 11, 14], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2028

theorem s_K5_p_7631 : FcLB (evalCNF [[0, 7], [1, 9, 11], [2, 9, 12], [4, 11, 14], [3, 7, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7630

theorem s_K5_p_7632 : FcLB (evalCNF [[0, 5], [2, 9, 12], [3, 12, 14], [4, 11, 14], [1, 5, 9, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6412

theorem s_K5_p_7633 : FcLB (evalCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [5, 9, 11], [3, 7, 12, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7626

theorem s_K5_p_7634 : FcLB (evalCNF [[7], [2, 12], [4, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7413

theorem s_K5_p_7635 : FcLB (evalCNF [[12], [4, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1984

theorem s_K5_p_7636 : FcLB (evalCNF [[7], [12], [4, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7635

theorem s_K5_p_7637 : FcLB (evalCNF [[0, 7], [2, 12], [4, 14], [7, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_7404 s_K5_p_1972 s_K5_p_7634 s_K5_p_2065 s_K5_p_7636

theorem s_K5_p_7638 : FcLB (evalCNF [[0, 7], [2, 12], [4, 14], [3, 7, 12, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7637

theorem s_K5_p_7639 : FcLB (evalCNF [[0, 7], [2, 12], [4, 11, 14], [3, 7, 12, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7638

theorem s_K5_p_7640 : FcLB (evalCNF [[0, 7], [2, 9, 12], [4, 11, 14], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7639

theorem s_K5_p_7641 : FcLB (evalCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7640

theorem s_K5_p_7642 : FcLB (evalCNF [[2, 12], [5, 7], [1, 5, 11], [4, 11, 14], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7389

theorem s_K5_p_7643 : FcLB (evalCNF [[2, 12], [5, 7], [1, 5, 11], [4, 11, 14], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7642

theorem s_K5_p_7644 : FcLB (evalCNF [[2, 12], [0, 5, 7], [1, 5, 11], [4, 11, 14], [3, 7, 12, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7643

theorem s_K5_p_7645 : FcLB (evalCNF [[4, 14], [5, 7], [9, 12], [1, 5, 9], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7580

theorem s_K5_p_7646 : FcLB (evalCNF [[4, 14], [5, 7], [1, 5, 9], [2, 9, 12], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7645

theorem s_K5_p_7647 : FcLB (evalCNF [[4, 14], [0, 5, 7], [1, 5, 9], [2, 9, 12], [3, 7, 12, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7646

theorem s_K5_p_7648 : FcLB (evalCNF [[5, 7], [9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7625

theorem s_K5_p_7649 : FcLB (evalCNF [[9, 12], [0, 5, 7], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7648

theorem s_K5_p_7650 : FcLB (evalCNF [[5, 7], [5, 11], [7, 14], [4, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7651 : FcLB (evalCNF [[5, 7], [5, 11], [4, 11, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7515

theorem s_K5_p_7652 : FcLB (evalCNF [[5, 7], [5, 11], [3, 7, 14], [4, 11, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7650 s_K5_p_7651

theorem s_K5_p_7653 : FcLB (evalCNF [[5, 7], [1, 5, 11], [3, 7, 14], [4, 11, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7652

theorem s_K5_p_7654 : FcLB (evalCNF [[0, 5, 7], [1, 5, 11], [3, 7, 14], [4, 11, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7653

theorem s_K5_p_7655 : FcLB (evalCNF [[0, 5, 7], [1, 5, 11], [4, 11, 14], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7654

theorem s_K5_p_7656 : FcLB (evalCNF [[0, 5, 7], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7655

theorem s_K5_p_7657 : FcLB (evalCNF [[2, 9], [5, 7], [3, 7, 14], [4, 11, 14], [5, 9, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7609

theorem s_K5_p_7658 : FcLB (evalCNF [[2, 9], [5, 7], [3, 7, 14], [4, 11, 14], [1, 5, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7657

theorem s_K5_p_7659 : FcLB (evalCNF [[2, 9], [0, 5, 7], [3, 7, 14], [4, 11, 14], [1, 5, 9, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7658

theorem s_K5_p_7660 : FcLB (evalCNF [[5, 7], [2, 9, 12], [4, 11, 14], [5, 9, 11], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7624

theorem s_K5_p_7661 : FcLB (evalCNF [[5, 7], [2, 9, 12], [4, 11, 14], [7, 12, 14], [1, 5, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7660

theorem s_K5_p_7662 : FcLB (evalCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [7, 12, 14], [1, 5, 9, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7661

theorem s_K5_p_7663 : FcLB (evalCNF [[2, 9], [4, 11], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7664 : FcLB (evalCNF [[5], [2, 9], [4, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5862

theorem s_K5_p_7665 : FcLB (evalCNF [[0], [4, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2155

theorem s_K5_p_7666 : FcLB (evalCNF [[0, 5], [4, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7665

theorem s_K5_p_7667 : FcLB (evalCNF [[9], [0, 5], [4, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7666

theorem s_K5_p_7668 : FcLB (evalCNF [[9], [4, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2155

theorem s_K5_p_7669 : FcLB (evalCNF [[5], [9], [4, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7668

theorem s_K5_p_7670 : FcLB (evalCNF [[0, 5], [2, 9], [4, 11], [5, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_7663 s_K5_p_6420 s_K5_p_7664 s_K5_p_7667 s_K5_p_7669

theorem s_K5_p_7671 : FcLB (evalCNF [[0, 5], [2, 9], [4, 11], [1, 5, 9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7670

theorem s_K5_p_7672 : FcLB (evalCNF [[0, 5], [2, 9], [4, 11, 14], [1, 5, 9, 11]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7671

theorem s_K5_p_7673 : FcLB (evalCNF [[0, 5], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7672

theorem s_K5_p_7674 : FcLB (evalCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7673

theorem s_K5_p_7675 : FcLB (evalCNF [[5, 7], [7, 12], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7676 : FcLB (evalCNF [[11], [5, 7], [7, 12], [9, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7675

theorem s_K5_p_7677 : FcLB (evalCNF [[5, 7], [7, 12], [9, 12], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7678 : FcLB (evalCNF [[4, 11], [5, 7], [7, 12], [9, 12], [5, 9, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7676 s_K5_p_7677

theorem s_K5_p_7679 : FcLB (evalCNF [[5, 7], [9, 12], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7680 : FcLB (evalCNF [[11], [5, 7], [9, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7577

theorem s_K5_p_7681 : FcLB (evalCNF [[4, 11], [5, 7], [9, 12], [5, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_7679 s_K5_p_6443 s_K5_p_7680 s_K5_p_6447 s_K5_p_6450

theorem s_K5_p_7682 : FcLB (evalCNF [[4, 11], [5, 7], [9, 12], [3, 7, 12], [5, 9, 11]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7678 s_K5_p_7681

theorem s_K5_p_7683 : FcLB (evalCNF [[4, 11], [5, 7], [2, 9, 12], [3, 7, 12], [5, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7682

theorem s_K5_p_7684 : FcLB (evalCNF [[4, 11], [5, 7], [2, 9, 12], [3, 7, 12], [1, 5, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7683

theorem s_K5_p_7685 : FcLB (evalCNF [[4, 11], [0, 5, 7], [2, 9, 12], [3, 7, 12], [1, 5, 9, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7684

theorem s_K5_p_7686 : FcLB (evalCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [3, 7, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_385

theorem s_K5_p_7687 : FcLB (evalCNF [[5, 7], [11, 14], [2, 9, 12], [5, 9, 11], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7686

theorem s_K5_p_7688 : FcLB (evalCNF [[5, 7], [11, 14], [2, 9, 12], [1, 5, 9, 11], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7687

theorem s_K5_p_7689 : FcLB (evalCNF [[11, 14], [0, 5, 7], [2, 9, 12], [1, 5, 9, 11], [3, 7, 12, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7688

theorem s_K5_p_7690 : FcLB (evalCNF [[5, 7], [5, 9], [9, 12], [3, 7, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7691 : FcLB (evalCNF [[3, 7], [5, 7], [5, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7692 : FcLB (evalCNF [[5, 7], [5, 9], [3, 7, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7691

theorem s_K5_p_7693 : FcLB (evalCNF [[5, 7], [5, 9], [2, 9, 12], [3, 7, 12]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7690 s_K5_p_7692

theorem s_K5_p_7694 : FcLB (evalCNF [[5, 7], [1, 5, 9], [2, 9, 12], [3, 7, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7693

theorem s_K5_p_7695 : FcLB (evalCNF [[0, 5, 7], [1, 5, 9], [2, 9, 12], [3, 7, 12]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7694

theorem s_K5_p_7696 : FcLB (evalCNF [[0, 5, 7], [1, 5, 9], [2, 9, 12], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7695

theorem s_K5_p_7697 : FcLB (evalCNF [[0, 5, 7], [2, 9, 12], [1, 5, 9, 11], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7696

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7698 : FcLB (evalCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]]) 14 :=
  have hn : isNormCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 0 false = [[5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 0 true = [[2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 1 false = [[0, 5, 7], [2, 9, 12], [4, 11, 14], [5, 9, 11], [3, 7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [5, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 1 true = [[0, 5, 7], [2, 9, 12], [4, 11, 14], [3, 7, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [3, 7, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 2 false = [[9, 12], [0, 5, 7], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[9, 12], [0, 5, 7], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 2 true = [[0, 5, 7], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 3 false = [[0, 5, 7], [2, 9, 12], [4, 11, 14], [7, 12, 14], [1, 5, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [7, 12, 14], [1, 5, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 3 true = [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 4 false = [[11, 14], [0, 5, 7], [2, 9, 12], [1, 5, 9, 11], [3, 7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[11, 14], [0, 5, 7], [2, 9, 12], [1, 5, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 4 true = [[0, 5, 7], [2, 9, 12], [1, 5, 9, 11], [3, 7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 7], [2, 9, 12], [1, 5, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 5 false = [[0, 7], [1, 9, 11], [2, 9, 12], [4, 11, 14], [3, 7, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [1, 9, 11], [2, 9, 12], [4, 11, 14], [3, 7, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 5 true = [[2, 9, 12], [4, 11, 14], [3, 7, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12], [4, 11, 14], [3, 7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 7 false = [[0, 5], [2, 9, 12], [3, 12, 14], [4, 11, 14], [1, 5, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [2, 9, 12], [3, 12, 14], [4, 11, 14], [1, 5, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 7 true = [[2, 9, 12], [4, 11, 14], [1, 5, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 9, 12], [4, 11, 14], [1, 5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 9 false = [[2, 12], [0, 5, 7], [1, 5, 11], [4, 11, 14], [3, 7, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[2, 12], [0, 5, 7], [1, 5, 11], [4, 11, 14], [3, 7, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 9 true = [[0, 5, 7], [4, 11, 14], [3, 7, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 7], [4, 11, 14], [3, 7, 12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 11 false = [[4, 14], [0, 5, 7], [1, 5, 9], [2, 9, 12], [3, 7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[4, 14], [0, 5, 7], [1, 5, 9], [2, 9, 12], [3, 7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 11 true = [[0, 5, 7], [2, 9, 12], [3, 7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 7], [2, 9, 12], [3, 7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 12 false = [[2, 9], [0, 5, 7], [3, 7, 14], [4, 11, 14], [1, 5, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[2, 9], [0, 5, 7], [3, 7, 14], [4, 11, 14], [1, 5, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 12 true = [[0, 5, 7], [4, 11, 14], [1, 5, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7], [4, 11, 14], [1, 5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 14 false = [[4, 11], [0, 5, 7], [2, 9, 12], [3, 7, 12], [1, 5, 9, 11]] := rfl
  have hn0_14 : isNormCNF [[4, 11], [0, 5, 7], [2, 9, 12], [3, 7, 12], [1, 5, 9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] 14 true = [[0, 5, 7], [2, 9, 12], [1, 5, 9, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 7], [2, 9, 12], [1, 5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7629) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7629) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7629) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7629) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7629) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7629) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7629) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7629) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7629) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7627) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7629) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7629)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7641) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7641) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7641) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7641) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7641) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7641) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7641) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7641) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7633) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7641) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7641)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7656) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7656)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7656) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7656)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7656) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7656)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7656) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7656)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7656) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7656) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7656)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7656) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7649) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7656) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7656)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7674) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7674) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7674) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7674) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7674) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7674) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7662) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7674) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7685)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7697) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7697) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7697) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7697) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7697) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7689) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7697) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7685)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7631) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7631) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7632) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7631) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7631) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7644) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7631) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7631) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7647) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7631) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7631) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7659) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7631) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7631) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7685) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7631)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7632) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7632) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7644) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7632) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7632) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7647) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7632) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7632) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7659) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7632) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7632) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7685) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7632)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7644) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7644) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7647) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7644) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7644) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7659) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7644) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7644) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7685) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7644)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7647) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7647) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7659) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7647) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7647) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7685) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7647)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7659) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7659) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7685) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7659)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7699 : FcLB (evalCNF [[5, 7], [7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_386

theorem s_K5_p_7700 : FcLB (evalCNF [[5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7699

theorem s_K5_p_7701 : FcLB (evalCNF [[3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6417

theorem s_K5_p_7702 : FcLB (evalCNF [[0, 7], [9, 11], [3, 7, 12], [4, 11, 13], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2032

theorem s_K5_p_7703 : FcLB (evalCNF [[7, 12], [0, 5, 7], [4, 11, 13], [5, 9, 11], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7699

theorem s_K5_p_7704 : FcLB (evalCNF [[0, 5, 7], [4, 11, 13], [5, 9, 11], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6423

theorem s_K5_p_7705 : FcLB (evalCNF [[3, 7], [5, 7], [9, 13], [4, 11, 13], [5, 9, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7615

theorem s_K5_p_7706 : FcLB (evalCNF [[3, 7], [9, 13], [0, 5, 7], [4, 11, 13], [5, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7705

theorem s_K5_p_7707 : FcLB (evalCNF [[5, 7], [11, 13], [3, 7, 12], [5, 9, 11], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_386

theorem s_K5_p_7708 : FcLB (evalCNF [[11, 13], [0, 5, 7], [3, 7, 12], [5, 9, 11], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7707

theorem s_K5_p_7709 : FcLB (evalCNF [[5, 7], [7, 12], [9, 12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7675

theorem s_K5_p_7710 : FcLB (evalCNF [[5, 7], [7, 12], [5, 9, 11], [9, 12, 13]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7582 s_K5_p_7709

theorem s_K5_p_7711 : FcLB (evalCNF [[5, 7], [3, 7, 12], [5, 9, 11], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7710

theorem s_K5_p_7712 : FcLB (evalCNF [[0, 5, 7], [3, 7, 12], [5, 9, 11], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7711

theorem s_K5_p_7713 : FcLB (evalCNF [[4, 13], [5, 9], [0, 5, 7], [3, 7, 12], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7588

theorem s_K5_p_7714 : FcLB (evalCNF [[4, 11], [9, 12], [0, 5, 7], [3, 7, 12], [5, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7682

theorem s_K5_p_7715 : FcLB (evalCNF [[5, 7], [5, 11], [12, 13], [3, 7, 12], [4, 11, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7538

theorem s_K5_p_7716 : FcLB (evalCNF [[5, 11], [12, 13], [0, 5, 7], [3, 7, 12], [4, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7715

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7717 : FcLB (evalCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]]) 12 :=
  have hn : isNormCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 0 false = [[5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 0 true = [[3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 3 false = [[7, 12], [0, 5, 7], [4, 11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[7, 12], [0, 5, 7], [4, 11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 3 true = [[0, 5, 7], [4, 11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 7], [4, 11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 4 false = [[11, 13], [0, 5, 7], [3, 7, 12], [5, 9, 11], [9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[11, 13], [0, 5, 7], [3, 7, 12], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 4 true = [[0, 5, 7], [3, 7, 12], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 7], [3, 7, 12], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 5 false = [[0, 7], [9, 11], [3, 7, 12], [4, 11, 13], [9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [9, 11], [3, 7, 12], [4, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 5 true = [[3, 7, 12], [4, 11, 13], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 7, 12], [4, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 7 false = [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 7 true = [[4, 11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[4, 11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 9 false = [[5, 11], [12, 13], [0, 5, 7], [3, 7, 12], [4, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[5, 11], [12, 13], [0, 5, 7], [3, 7, 12], [4, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 9 true = [[0, 5, 7], [3, 7, 12], [4, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 11 false = [[4, 13], [5, 9], [0, 5, 7], [3, 7, 12], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[4, 13], [5, 9], [0, 5, 7], [3, 7, 12], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 11 true = [[0, 5, 7], [3, 7, 12], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 7], [3, 7, 12], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 12 false = [[3, 7], [9, 13], [0, 5, 7], [4, 11, 13], [5, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[3, 7], [9, 13], [0, 5, 7], [4, 11, 13], [5, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 12 true = [[0, 5, 7], [4, 11, 13], [5, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7], [4, 11, 13], [5, 9, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 13 false = [[4, 11], [9, 12], [0, 5, 7], [3, 7, 12], [5, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[4, 11], [9, 12], [0, 5, 7], [3, 7, 12], [5, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 13 true = [[0, 5, 7], [3, 7, 12], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7], [3, 7, 12], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 7, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7701) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7701)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7701) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7701)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7701) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7702)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7701) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7701) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7701)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7701) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7701)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7701) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7701)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7700) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7701) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7701)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7704) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7704)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7704) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7704)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7704) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7704) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7704)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7704) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7704)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7704) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7703) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7704) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7704)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7712) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7712) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7712) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7712) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7712) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7708) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7712) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7714)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7702) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7702) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7702)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7702) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7702) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7716) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7702)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7702) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7702) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7713) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7702)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7702) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7702) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7706) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7702)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7702) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7702) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7714) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7702)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7716) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7713) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7706) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6458) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7714) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6458)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7716) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7716) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7713) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7716)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7716) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7716) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7706) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7716)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7716) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7716) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7714) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7716)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7713) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7713) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7706) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7713) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7713) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7714) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7713)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7706) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7706) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7714) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7706)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7718 : FcLB (evalCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [5, 9, 11], [2, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7717

theorem s_K5_p_7719 : FcLB (evalCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [1, 5, 9, 11], [2, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7718

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7720 : FcLB (evalCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 0 false = [[5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 0 true = [[1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 1 false = [[0, 5, 7], [5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 7], [5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 1 true = [[0, 5, 7], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 2 false = [[0, 5, 7], [9, 12, 13], [1, 5, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 5, 7], [9, 12, 13], [1, 5, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 2 true = [[0, 5, 7], [1, 5, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7], [1, 5, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 3 false = [[0, 5, 7], [7, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 5, 7], [7, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 3 true = [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 4 false = [[0, 5, 7], [11, 13, 14], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 5, 7], [11, 13, 14], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 4 true = [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 5 false = [[0, 7], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 5 true = [[2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 7 false = [[0, 5], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 7 true = [[1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 9 false = [[0, 5, 7], [1, 5, 11], [2, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5, 7], [1, 5, 11], [2, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 9 true = [[0, 5, 7], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 7], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 11 false = [[0, 5, 7], [1, 5, 9], [4, 13, 14], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 11 true = [[0, 5, 7], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 12 false = [[0, 5, 7], [2, 9, 13], [3, 7, 14], [1, 5, 9, 11], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 5, 7], [2, 9, 13], [3, 7, 14], [1, 5, 9, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 12 true = [[0, 5, 7], [1, 5, 9, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7], [1, 5, 9, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 13 false = [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 13 true = [[0, 5, 7], [1, 5, 9, 11], [3, 7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7], [1, 5, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 14 false = [[0, 5, 7], [3, 7, 12], [4, 11, 13], [1, 5, 9, 11], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [1, 5, 9, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 14 true = [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7548) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7549) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7549)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7550) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7550) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7550) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7550) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7550)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7552) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7552) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7552) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7552) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7552)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7555) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7555) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7555) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7555) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7559) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7559) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7559) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7559) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2514)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6860)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7396)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7595)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7623) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7623)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7698) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7698)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7721 : FcLB (evalCNF [[5, 7], [4, 13, 14], [5, 9, 10], [9, 12, 13], [7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_790

theorem s_K5_p_7722 : FcLB (evalCNF [[5, 7], [4, 13, 14], [5, 9, 10], [9, 12, 13], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7721

theorem s_K5_p_7723 : FcLB (evalCNF [[5, 7], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7722

theorem s_K5_p_7724 : FcLB (evalCNF [[5, 7], [4, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7723

theorem s_K5_p_7725 : FcLB (evalCNF [[1, 9, 10], [4, 13, 14], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2652

theorem s_K5_p_7726 : FcLB (evalCNF [[4, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7725

theorem s_K5_p_7727 : FcLB (evalCNF [[0, 5, 7], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7723

theorem s_K5_p_7728 : FcLB (evalCNF [[5, 7], [4, 13, 14], [9, 12, 13], [1, 5, 9, 10], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7722

theorem s_K5_p_7729 : FcLB (evalCNF [[0, 5, 7], [4, 13, 14], [9, 12, 13], [1, 5, 9, 10], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7728

theorem s_K5_p_7730 : FcLB (evalCNF [[5, 7], [4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7721

theorem s_K5_p_7731 : FcLB (evalCNF [[5, 7], [4, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7730

theorem s_K5_p_7732 : FcLB (evalCNF [[0, 5, 7], [4, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7731

theorem s_K5_p_7733 : FcLB (evalCNF [[5, 7], [13, 14], [5, 9, 10], [9, 12, 13], [3, 7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_790

theorem s_K5_p_7734 : FcLB (evalCNF [[5, 7], [13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7733

theorem s_K5_p_7735 : FcLB (evalCNF [[5, 7], [13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7734

theorem s_K5_p_7736 : FcLB (evalCNF [[13, 14], [0, 5, 7], [1, 5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7735

theorem s_K5_p_7737 : FcLB (evalCNF [[7, 12], [9, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_7738 : FcLB (evalCNF [[9, 12], [7, 10, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7737

theorem s_K5_p_7739 : FcLB (evalCNF [[5], [9, 12], [10, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1057

theorem s_K5_p_7740 : FcLB (evalCNF [[5, 9], [9, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_7741 : FcLB (evalCNF [[9, 12], [5, 9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7740

theorem s_K5_p_7742 : FcLB (evalCNF [[12], [5, 7], [5, 10]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6038

theorem s_K5_p_7743 : FcLB (evalCNF [[5, 7], [7, 10, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6040

theorem s_K5_p_7744 : FcLB (evalCNF [[5, 7], [5, 9], [7, 12], [9, 12]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_7745 : FcLB (evalCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]]) 6 :=
  have hn : isNormCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] 5 false = [[7], [9, 10], [9, 12]] := rfl
  have hr1_5 : restrictCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] 5 true = [[9, 12], [7, 10, 12]] := rfl
  have hr0_7 : restrictCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] 7 false = [[5], [9, 12], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[5], [9, 12], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] 7 true = [[9, 12], [5, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[9, 12], [5, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] 9 false = [[12], [5, 7], [5, 10]] := rfl
  have hn0_9 : isNormCNF [[12], [5, 7], [5, 10]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] 9 true = [[5, 7], [7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] 10 false = [[5, 7], [5, 9], [7, 12], [9, 12]] := rfl
  have hn0_10 : isNormCNF [[5, 7], [5, 9], [7, 12], [9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] 10 true = [[5, 7], [9, 12]] := rfl
  have hn1_10 : isNormCNF [[5, 7], [9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] 12 false = [[9], [5, 7], [7, 10]] := rfl
  have hn0_12 : isNormCNF [[9], [5, 7], [7, 10]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7], [9, 12], [5, 9, 10], [7, 10, 12]] 12 true = [[5, 7], [5, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[5, 7], [5, 9, 10]] = true := rfl
  cnf_first_gate (vs := [5, 7, 9, 10, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7738) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7738)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7738) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7738)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7738) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7738)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4552) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7738) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7738)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7741) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7741)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7741) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7741)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7739) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7741) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7741)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7742) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7742) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7743) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7742) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7742) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7743) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7743)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7744) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7744) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7577) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7577)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_7746 : FcLB (evalCNF [[5, 7], [2, 9, 12], [5, 9, 10], [7, 10, 12]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7745 s_K5_p_783

theorem s_K5_p_7747 : FcLB (evalCNF [[5, 7], [2, 9, 12], [5, 9, 10], [3, 7, 10, 12]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7746

theorem s_K5_p_7748 : FcLB (evalCNF [[5, 7], [2, 9, 12], [1, 5, 9, 10], [3, 7, 10, 12]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7747

theorem s_K5_p_7749 : FcLB (evalCNF [[0, 5, 7], [2, 9, 12], [1, 5, 9, 10], [3, 7, 10, 12]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7748

end FcKernel.Certs
