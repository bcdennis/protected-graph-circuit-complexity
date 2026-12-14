import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c5
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c10
import FcKernel.Certs.K5_p_c13
import FcKernel.Certs.K5_p_c15
import FcKernel.Certs.K5_p_c18
import FcKernel.Certs.K5_p_c24
import FcKernel.Certs.K5_p_c25
import FcKernel.Certs.K5_p_c26
import FcKernel.Certs.K5_p_c27

namespace FcKernel.Certs

theorem s_K5_p_7000 : FcLB (evalCNF [[3, 12], [1, 9, 11], [4, 11, 13], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6418

theorem s_K5_p_7001 : FcLB (evalCNF [[3, 12], [1, 9, 11], [9, 12, 13], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7000

theorem s_K5_p_7002 : FcLB (evalCNF [[3, 12], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7001

theorem s_K5_p_7003 : FcLB (evalCNF [[0, 8], [3, 12], [1, 9, 11], [9, 12, 13], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1583

theorem s_K5_p_7004 : FcLB (evalCNF [[0, 5], [3, 12], [4, 11, 13], [9, 12, 13], [1, 5, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6458

theorem s_K5_p_7005 : FcLB (evalCNF [[3, 12], [0, 5, 8], [5, 9, 11], [9, 12, 13], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6998

theorem s_K5_p_7006 : FcLB (evalCNF [[0, 5, 8], [1, 5, 11], [4, 8, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6807

theorem s_K5_p_7007 : FcLB (evalCNF [[0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7006

theorem s_K5_p_7008 : FcLB (evalCNF [[12], [0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7007

theorem s_K5_p_7009 : FcLB (evalCNF [[5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6997

theorem s_K5_p_7010 : FcLB (evalCNF [[0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7009

theorem s_K5_p_7011 : FcLB (evalCNF [[3, 12], [5, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6996

theorem s_K5_p_7012 : FcLB (evalCNF [[3, 12], [5, 8], [8, 11, 13], [9, 12, 13], [1, 5, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7011

theorem s_K5_p_7013 : FcLB (evalCNF [[3, 12], [0, 5, 8], [8, 11, 13], [9, 12, 13], [1, 5, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7012

theorem s_K5_p_7014 : FcLB (evalCNF [[3, 12], [5, 8], [5, 11], [12, 13], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6696

theorem s_K5_p_7015 : FcLB (evalCNF [[3, 12], [5, 8], [12, 13], [1, 5, 11], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7014

theorem s_K5_p_7016 : FcLB (evalCNF [[3, 12], [12, 13], [0, 5, 8], [1, 5, 11], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7015

theorem s_K5_p_7017 : FcLB (evalCNF [[3, 12], [5, 9], [0, 5, 8], [4, 8, 13], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6915

theorem s_K5_p_7018 : FcLB (evalCNF [[3, 12], [0, 5, 8], [1, 5, 9], [4, 8, 13], [9, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7017

theorem s_K5_p_7019 : FcLB (evalCNF [[9, 13], [0, 5, 8], [5, 9, 11], [8, 11, 13]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6877 s_K5_p_422

theorem s_K5_p_7020 : FcLB (evalCNF [[9, 13], [0, 5, 8], [5, 9, 11], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7019

theorem s_K5_p_7021 : FcLB (evalCNF [[9, 13], [0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7020

theorem s_K5_p_7022 : FcLB (evalCNF [[3], [9, 13], [0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7021

theorem s_K5_p_7023 : FcLB (evalCNF [[3, 12], [5, 8], [9, 12], [4, 8, 11], [5, 9, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6988

theorem s_K5_p_7024 : FcLB (evalCNF [[3, 12], [5, 8], [9, 12], [4, 8, 11], [1, 5, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7023

theorem s_K5_p_7025 : FcLB (evalCNF [[3, 12], [9, 12], [0, 5, 8], [4, 8, 11], [1, 5, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7024

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7026 : FcLB (evalCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]]) 13 :=
  have hn : isNormCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] = true := rfl
  have hr0_0 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 0 false = [[3, 12], [5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] := rfl
  have hr1_0 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 0 true = [[3, 12], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] := rfl
  have hn1_0 : isNormCNF [[3, 12], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 1 false = [[3, 12], [0, 5, 8], [5, 9, 11], [9, 12, 13], [4, 8, 11, 13]] := rfl
  have hn0_1 : isNormCNF [[3, 12], [0, 5, 8], [5, 9, 11], [9, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr1_1 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 1 true = [[3, 12], [0, 5, 8], [9, 12, 13], [4, 8, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 12], [0, 5, 8], [9, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 3 false = [[12], [0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[12], [0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 3 true = [[0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] = true := rfl
  have hr0_4 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 4 false = [[3, 12], [0, 5, 8], [8, 11, 13], [9, 12, 13], [1, 5, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[3, 12], [0, 5, 8], [8, 11, 13], [9, 12, 13], [1, 5, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 4 true = [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 5 false = [[0, 8], [3, 12], [1, 9, 11], [9, 12, 13], [4, 8, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [3, 12], [1, 9, 11], [9, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 5 true = [[3, 12], [9, 12, 13], [4, 8, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 12], [9, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 8 false = [[0, 5], [3, 12], [4, 11, 13], [9, 12, 13], [1, 5, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [3, 12], [4, 11, 13], [9, 12, 13], [1, 5, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 8 true = [[3, 12], [9, 12, 13], [1, 5, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 12], [9, 12, 13], [1, 5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 9 false = [[3, 12], [12, 13], [0, 5, 8], [1, 5, 11], [4, 8, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3, 12], [12, 13], [0, 5, 8], [1, 5, 11], [4, 8, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 9 true = [[3, 12], [0, 5, 8], [4, 8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[3, 12], [0, 5, 8], [4, 8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 11 false = [[3, 12], [0, 5, 8], [1, 5, 9], [4, 8, 13], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[3, 12], [0, 5, 8], [1, 5, 9], [4, 8, 13], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 11 true = [[3, 12], [0, 5, 8], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 12], [0, 5, 8], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 12 false = [[3], [9, 13], [0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [9, 13], [0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 12 true = [[0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 13 false = [[3, 12], [9, 12], [0, 5, 8], [4, 8, 11], [1, 5, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[3, 12], [9, 12], [0, 5, 8], [4, 8, 11], [1, 5, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[3, 12], [0, 5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]] 13 true = [[3, 12], [0, 5, 8], [1, 5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 12], [0, 5, 8], [1, 5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7002) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7002) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7002) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7002) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7002) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7002) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7002) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7002) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6999) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7002) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7002)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7013) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7005) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7005) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7005) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7018) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7022) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7005) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7025) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7005)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7010) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7010) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7010) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7010) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7010) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7022) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7010) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_7010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7008) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7010) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7010)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7013) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7013) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7013) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7013) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7013) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7013) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7013) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7013) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7018) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7013) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7013) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7022) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7013) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7013) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7025) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7025)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7018) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7022) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7003) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7025) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7003)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7018) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7022) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7004) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7025) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7004)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7018) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7022) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7025) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7016)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7018) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7018) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7022) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7018) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7018) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7025) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7018)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7022) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7022) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7025) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7022)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7027 : FcLB (evalCNF [[3, 12], [0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7026

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7028 : FcLB (evalCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 0 false = [[5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 0 true = [[3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 1 false = [[0, 5, 8], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 8], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 1 true = [[0, 5, 8], [3, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 8], [3, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 2 false = [[0, 5, 8], [3, 12, 14], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 5, 8], [3, 12, 14], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 2 true = [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [4, 8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 3 false = [[12, 14], [0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[12, 14], [0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 3 true = [[0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 4 false = [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 4 true = [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 5 false = [[0, 8], [1, 9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [1, 9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 5 true = [[3, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 8 false = [[0, 5], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 8 true = [[3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 9 false = [[0, 5, 8], [1, 5, 11], [2, 12, 13], [3, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5, 8], [1, 5, 11], [2, 12, 13], [3, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 9 true = [[0, 5, 8], [3, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 8], [3, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 11 false = [[0, 5, 8], [1, 5, 9], [3, 12, 14], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 11 true = [[0, 5, 8], [3, 12, 14], [2, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 8], [3, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 12 false = [[3, 14], [0, 5, 8], [2, 9, 13], [1, 5, 9, 11], [4, 8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[3, 14], [0, 5, 8], [2, 9, 13], [1, 5, 9, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 12 true = [[0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [1, 5, 9, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 13 false = [[0, 5, 8], [2, 9, 12], [3, 12, 14], [1, 5, 9, 11], [4, 8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [1, 5, 9, 11], [4, 8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 13 true = [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 14 false = [[3, 12], [0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] 14 true = [[0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6858) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6859) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6859)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6995) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6861)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6863) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6863) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6863) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6995) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6863) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6863)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6883) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6883) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6883) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6883) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6883) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6883) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6883) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6866) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6883) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6887) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6887) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6887) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6995) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6887) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6887) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6995) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2513)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6995) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6860)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6860) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6860)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6995) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6707)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6995) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6922)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6995) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6973) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6973)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6995) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6995) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7027) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6995)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7029 : FcLB (evalCNF [[5, 8], [5, 9, 10], [9, 12, 13], [10, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_779

theorem s_K5_p_7030 : FcLB (evalCNF [[5, 8], [5, 9, 10], [9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7029

theorem s_K5_p_7031 : FcLB (evalCNF [[5, 8], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7030

theorem s_K5_p_7032 : FcLB (evalCNF [[5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7031

theorem s_K5_p_7033 : FcLB (evalCNF [[1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2653

theorem s_K5_p_7034 : FcLB (evalCNF [[0, 5], [4, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6549

theorem s_K5_p_7035 : FcLB (evalCNF [[0, 5, 8], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7031

theorem s_K5_p_7036 : FcLB (evalCNF [[5, 8], [9, 12, 13], [1, 5, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7030

theorem s_K5_p_7037 : FcLB (evalCNF [[0, 5, 8], [9, 12, 13], [1, 5, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7036

theorem s_K5_p_7038 : FcLB (evalCNF [[5, 8], [5, 9, 10], [10, 12, 14], [2, 9, 12, 13], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7029

theorem s_K5_p_7039 : FcLB (evalCNF [[5, 8], [10, 12, 14], [1, 5, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7038

theorem s_K5_p_7040 : FcLB (evalCNF [[0, 5, 8], [10, 12, 14], [1, 5, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7039

theorem s_K5_p_7041 : FcLB (evalCNF [[5, 8], [5, 9, 10], [8, 13, 14], [9, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_779

theorem s_K5_p_7042 : FcLB (evalCNF [[5, 8], [5, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7041

theorem s_K5_p_7043 : FcLB (evalCNF [[5, 8], [8, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7042

theorem s_K5_p_7044 : FcLB (evalCNF [[0, 5, 8], [8, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7043

theorem s_K5_p_7045 : FcLB (evalCNF [[5, 8], [9, 13], [10, 14], [5, 9, 10], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_776

theorem s_K5_p_7046 : FcLB (evalCNF [[5, 8], [9, 13], [3, 10, 14], [5, 9, 10], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7045

theorem s_K5_p_7047 : FcLB (evalCNF [[5, 8], [2, 9, 13], [3, 10, 14], [5, 9, 10], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7046

theorem s_K5_p_7048 : FcLB (evalCNF [[5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7047

theorem s_K5_p_7049 : FcLB (evalCNF [[1, 9, 10], [2, 9, 13], [3, 10, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4664

theorem s_K5_p_7050 : FcLB (evalCNF [[2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7049

theorem s_K5_p_7051 : FcLB (evalCNF [[0, 8], [9, 13], [10, 14], [1, 9, 10], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1613

theorem s_K5_p_7052 : FcLB (evalCNF [[0, 8], [9, 13], [1, 9, 10], [3, 10, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7051

theorem s_K5_p_7053 : FcLB (evalCNF [[0, 8], [1, 9, 10], [2, 9, 13], [3, 10, 14], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7052

theorem s_K5_p_7054 : FcLB (evalCNF [[0, 5], [2, 9, 13], [3, 10, 14], [4, 13, 14], [1, 5, 9, 10]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6487

theorem s_K5_p_7055 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [5, 9, 10], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7047

theorem s_K5_p_7056 : FcLB (evalCNF [[8], [2, 13], [3, 14]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6684

theorem s_K5_p_7057 : FcLB (evalCNF [[13], [3, 14]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1502

theorem s_K5_p_7058 : FcLB (evalCNF [[8], [13], [3, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7057

theorem s_K5_p_7059 : FcLB (evalCNF [[0, 8], [2, 13], [3, 14], [8, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6675 s_K5_p_1489 s_K5_p_7056 s_K5_p_1541 s_K5_p_7058

theorem s_K5_p_7060 : FcLB (evalCNF [[0, 8], [2, 13], [3, 14], [4, 8, 13, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7059

theorem s_K5_p_7061 : FcLB (evalCNF [[0, 8], [2, 13], [3, 10, 14], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7060

theorem s_K5_p_7062 : FcLB (evalCNF [[0, 8], [2, 9, 13], [3, 10, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7061

theorem s_K5_p_7063 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7062

theorem s_K5_p_7064 : FcLB (evalCNF [[2, 13], [5, 8], [10, 14], [1, 5, 10], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6729

theorem s_K5_p_7065 : FcLB (evalCNF [[2, 13], [5, 8], [1, 5, 10], [3, 10, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7064

theorem s_K5_p_7066 : FcLB (evalCNF [[2, 13], [0, 5, 8], [1, 5, 10], [3, 10, 14], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7065

theorem s_K5_p_7067 : FcLB (evalCNF [[3, 14], [5, 8], [9, 13], [1, 5, 9], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6907

theorem s_K5_p_7068 : FcLB (evalCNF [[3, 14], [5, 8], [1, 5, 9], [2, 9, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7067

theorem s_K5_p_7069 : FcLB (evalCNF [[3, 14], [0, 5, 8], [1, 5, 9], [2, 9, 13], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7068

theorem s_K5_p_7070 : FcLB (evalCNF [[5, 8], [9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7046

theorem s_K5_p_7071 : FcLB (evalCNF [[9, 13], [0, 5, 8], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7070

theorem s_K5_p_7072 : FcLB (evalCNF [[5, 8], [5, 10], [10, 14], [4, 8, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7073 : FcLB (evalCNF [[4, 8], [5, 8], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7074 : FcLB (evalCNF [[5, 8], [5, 10], [4, 8, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7073

theorem s_K5_p_7075 : FcLB (evalCNF [[5, 8], [5, 10], [3, 10, 14], [4, 8, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7072 s_K5_p_7074

theorem s_K5_p_7076 : FcLB (evalCNF [[5, 8], [1, 5, 10], [3, 10, 14], [4, 8, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7075

theorem s_K5_p_7077 : FcLB (evalCNF [[0, 5, 8], [1, 5, 10], [3, 10, 14], [4, 8, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7076

theorem s_K5_p_7078 : FcLB (evalCNF [[0, 5, 8], [1, 5, 10], [3, 10, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7077

theorem s_K5_p_7079 : FcLB (evalCNF [[0, 5, 8], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7078

theorem s_K5_p_7080 : FcLB (evalCNF [[5, 8], [8, 14], [10, 14], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7081 : FcLB (evalCNF [[2, 9], [5, 8], [8, 14], [10, 14], [5, 9, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_774 s_K5_p_7080

theorem s_K5_p_7082 : FcLB (evalCNF [[9], [5, 8], [10, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6027

theorem s_K5_p_7083 : FcLB (evalCNF [[2, 9], [5, 8], [10, 14], [5, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_775 s_K5_p_6497 s_K5_p_7082 s_K5_p_6499 s_K5_p_6483

theorem s_K5_p_7084 : FcLB (evalCNF [[2, 9], [5, 8], [10, 14], [4, 8, 14], [5, 9, 10]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7081 s_K5_p_7083

theorem s_K5_p_7085 : FcLB (evalCNF [[2, 9], [5, 8], [3, 10, 14], [4, 8, 14], [5, 9, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7084

theorem s_K5_p_7086 : FcLB (evalCNF [[2, 9], [5, 8], [3, 10, 14], [4, 8, 14], [1, 5, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7085

theorem s_K5_p_7087 : FcLB (evalCNF [[2, 9], [0, 5, 8], [3, 10, 14], [4, 8, 14], [1, 5, 9, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7086

theorem s_K5_p_7088 : FcLB (evalCNF [[5, 8], [10, 14], [2, 9, 13], [5, 9, 10], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7045

theorem s_K5_p_7089 : FcLB (evalCNF [[5, 8], [10, 14], [2, 9, 13], [1, 5, 9, 10], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7088

theorem s_K5_p_7090 : FcLB (evalCNF [[10, 14], [0, 5, 8], [2, 9, 13], [1, 5, 9, 10], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7089

theorem s_K5_p_7091 : FcLB (evalCNF [[5, 8], [5, 9], [9, 13], [4, 8, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7092 : FcLB (evalCNF [[4, 8], [5, 8], [5, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7093 : FcLB (evalCNF [[5, 8], [5, 9], [4, 8, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7092

theorem s_K5_p_7094 : FcLB (evalCNF [[5, 8], [5, 9], [2, 9, 13], [4, 8, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7091 s_K5_p_7093

theorem s_K5_p_7095 : FcLB (evalCNF [[5, 8], [1, 5, 9], [2, 9, 13], [4, 8, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7094

theorem s_K5_p_7096 : FcLB (evalCNF [[0, 5, 8], [1, 5, 9], [2, 9, 13], [4, 8, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7095

theorem s_K5_p_7097 : FcLB (evalCNF [[0, 5, 8], [1, 5, 9], [2, 9, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7096

theorem s_K5_p_7098 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [1, 5, 9, 10], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7097

theorem s_K5_p_7099 : FcLB (evalCNF [[5, 8], [8, 13], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7100 : FcLB (evalCNF [[10], [5, 8], [8, 13], [9, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7099

theorem s_K5_p_7101 : FcLB (evalCNF [[5, 8], [8, 13], [9, 13], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7102 : FcLB (evalCNF [[3, 10], [5, 8], [8, 13], [9, 13], [5, 9, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7100 s_K5_p_7101

theorem s_K5_p_7103 : FcLB (evalCNF [[5, 8], [9, 13], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7104 : FcLB (evalCNF [[10], [5, 8], [9, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6876

theorem s_K5_p_7105 : FcLB (evalCNF [[3, 10], [5, 8], [9, 13], [5, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_7103 s_K5_p_6525 s_K5_p_7104 s_K5_p_6529 s_K5_p_6532

theorem s_K5_p_7106 : FcLB (evalCNF [[3, 10], [5, 8], [9, 13], [4, 8, 13], [5, 9, 10]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7102 s_K5_p_7105

theorem s_K5_p_7107 : FcLB (evalCNF [[3, 10], [5, 8], [2, 9, 13], [4, 8, 13], [5, 9, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7106

theorem s_K5_p_7108 : FcLB (evalCNF [[3, 10], [5, 8], [2, 9, 13], [4, 8, 13], [1, 5, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7107

theorem s_K5_p_7109 : FcLB (evalCNF [[3, 10], [0, 5, 8], [2, 9, 13], [4, 8, 13], [1, 5, 9, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7108

theorem s_K5_p_7110 : FcLB (evalCNF [[5, 8], [9, 13], [3, 10, 14], [5, 9, 10], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_776

theorem s_K5_p_7111 : FcLB (evalCNF [[5, 8], [2, 9, 13], [3, 10, 14], [5, 9, 10], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7110

theorem s_K5_p_7112 : FcLB (evalCNF [[5, 8], [2, 9, 13], [3, 10, 14], [8, 13, 14], [1, 5, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7111

theorem s_K5_p_7113 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [8, 13, 14], [1, 5, 9, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7112

theorem s_K5_p_7114 : FcLB (evalCNF [[2, 9], [3, 10], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7115 : FcLB (evalCNF [[2], [3, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3354

theorem s_K5_p_7116 : FcLB (evalCNF [[2, 9], [3, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7115

theorem s_K5_p_7117 : FcLB (evalCNF [[5], [2, 9], [3, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7116

theorem s_K5_p_7118 : FcLB (evalCNF [[0], [3, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3354

theorem s_K5_p_7119 : FcLB (evalCNF [[0, 5], [3, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7118

theorem s_K5_p_7120 : FcLB (evalCNF [[9], [0, 5], [3, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7119

theorem s_K5_p_7121 : FcLB (evalCNF [[9], [3, 10]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3354

theorem s_K5_p_7122 : FcLB (evalCNF [[5], [9], [3, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7121

theorem s_K5_p_7123 : FcLB (evalCNF [[0, 5], [2, 9], [3, 10], [5, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_7114 s_K5_p_6535 s_K5_p_7117 s_K5_p_7120 s_K5_p_7122

theorem s_K5_p_7124 : FcLB (evalCNF [[0, 5], [2, 9], [3, 10], [1, 5, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7123

theorem s_K5_p_7125 : FcLB (evalCNF [[0, 5], [2, 9], [3, 10, 14], [1, 5, 9, 10]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7124

theorem s_K5_p_7126 : FcLB (evalCNF [[0, 5], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7125

theorem s_K5_p_7127 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7126

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7128 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]]) 14 :=
  have hn : isNormCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 0 false = [[5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 0 true = [[2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 1 false = [[0, 5, 8], [2, 9, 13], [3, 10, 14], [5, 9, 10], [4, 8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [5, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 1 true = [[0, 5, 8], [2, 9, 13], [3, 10, 14], [4, 8, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 2 false = [[9, 13], [0, 5, 8], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[9, 13], [0, 5, 8], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 2 true = [[0, 5, 8], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 3 false = [[10, 14], [0, 5, 8], [2, 9, 13], [1, 5, 9, 10], [4, 8, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[10, 14], [0, 5, 8], [2, 9, 13], [1, 5, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 3 true = [[0, 5, 8], [2, 9, 13], [1, 5, 9, 10], [4, 8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 8], [2, 9, 13], [1, 5, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 4 false = [[0, 5, 8], [2, 9, 13], [3, 10, 14], [8, 13, 14], [1, 5, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [8, 13, 14], [1, 5, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 4 true = [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 5 false = [[0, 8], [1, 9, 10], [2, 9, 13], [3, 10, 14], [4, 8, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [1, 9, 10], [2, 9, 13], [3, 10, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 5 true = [[2, 9, 13], [3, 10, 14], [4, 8, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 13], [3, 10, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 8 false = [[0, 5], [2, 9, 13], [3, 10, 14], [4, 13, 14], [1, 5, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [2, 9, 13], [3, 10, 14], [4, 13, 14], [1, 5, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 8 true = [[2, 9, 13], [3, 10, 14], [1, 5, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[2, 9, 13], [3, 10, 14], [1, 5, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 9 false = [[2, 13], [0, 5, 8], [1, 5, 10], [3, 10, 14], [4, 8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[2, 13], [0, 5, 8], [1, 5, 10], [3, 10, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 9 true = [[0, 5, 8], [3, 10, 14], [4, 8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 8], [3, 10, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 10 false = [[3, 14], [0, 5, 8], [1, 5, 9], [2, 9, 13], [4, 8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[3, 14], [0, 5, 8], [1, 5, 9], [2, 9, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 10 true = [[0, 5, 8], [2, 9, 13], [4, 8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 8], [2, 9, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 13 false = [[2, 9], [0, 5, 8], [3, 10, 14], [4, 8, 14], [1, 5, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[2, 9], [0, 5, 8], [3, 10, 14], [4, 8, 14], [1, 5, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 13 true = [[0, 5, 8], [3, 10, 14], [1, 5, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 8], [3, 10, 14], [1, 5, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 14 false = [[3, 10], [0, 5, 8], [2, 9, 13], [4, 8, 13], [1, 5, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[3, 10], [0, 5, 8], [2, 9, 13], [4, 8, 13], [1, 5, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] 14 true = [[0, 5, 8], [2, 9, 13], [1, 5, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 8], [2, 9, 13], [1, 5, 9, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 8, 9, 10, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7050) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7050) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7050) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7050) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7050) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7050) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7054)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7050) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7050) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7050) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7048) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7050) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7050)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7063) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7063) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7063) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7063) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7063) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7063) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7063) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7063) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7055) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7063) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7063)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7079) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7079)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7079) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7079)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7079) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7079)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7079) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7079)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7079) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7079) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7079)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7079) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7087)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7071) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7079) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7079)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7098) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7098) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7098) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7098) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7098) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7098) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7090) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7098) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7109)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7127) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7127) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7054)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7127) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7127) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7127) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7087)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7113) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7127) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7109)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7053) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7053) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7054) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7053) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7053) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7066) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7053) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7053) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7069) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7053) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7053) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7087) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7053) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7053) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7109) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7053)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7054) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7054) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7066) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7054)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7054) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7054) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7069) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7054)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7054) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7054) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7087) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7054)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7054) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7054) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7109) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7054)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7066) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7066) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7069) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7066) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7066) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7087) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7066) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7066) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7109) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7066)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7069) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7069) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7087) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7069) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7069) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7109) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7069)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7087) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7087) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7109) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7087)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7129 : FcLB (evalCNF [[5, 8], [9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_777

theorem s_K5_p_7130 : FcLB (evalCNF [[5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7129

theorem s_K5_p_7131 : FcLB (evalCNF [[2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6492

theorem s_K5_p_7132 : FcLB (evalCNF [[0, 8], [9, 10], [2, 9, 12], [4, 8, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3891

theorem s_K5_p_7133 : FcLB (evalCNF [[9, 12], [0, 5, 8], [4, 8, 14], [5, 9, 10], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7129

theorem s_K5_p_7134 : FcLB (evalCNF [[5, 8], [8, 14], [10, 12, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_773

theorem s_K5_p_7135 : FcLB (evalCNF [[5, 8], [8, 14], [5, 9, 10], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6731 s_K5_p_7134

theorem s_K5_p_7136 : FcLB (evalCNF [[5, 8], [4, 8, 14], [5, 9, 10], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7135

theorem s_K5_p_7137 : FcLB (evalCNF [[0, 5, 8], [4, 8, 14], [5, 9, 10], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7136

theorem s_K5_p_7138 : FcLB (evalCNF [[2, 9], [10, 14], [0, 5, 8], [4, 8, 14], [5, 9, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7084

theorem s_K5_p_7139 : FcLB (evalCNF [[5, 8], [8, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_777

theorem s_K5_p_7140 : FcLB (evalCNF [[8, 14], [0, 5, 8], [2, 9, 12], [5, 9, 10], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7139

theorem s_K5_p_7141 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12], [5, 9, 10], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6506

theorem s_K5_p_7142 : FcLB (evalCNF [[5, 8], [9, 12], [10, 12], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2727

theorem s_K5_p_7143 : FcLB (evalCNF [[4, 8], [5, 8], [9, 12], [10, 12], [5, 9, 10]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6137 s_K5_p_7142

theorem s_K5_p_7144 : FcLB (evalCNF [[4, 8], [5, 8], [10, 12], [2, 9, 12], [5, 9, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7143

theorem s_K5_p_7145 : FcLB (evalCNF [[4, 8], [10, 12], [0, 5, 8], [2, 9, 12], [5, 9, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7144

theorem s_K5_p_7146 : FcLB (evalCNF [[5, 8], [5, 9], [9, 12], [12, 14], [4, 8, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_322

theorem s_K5_p_7147 : FcLB (evalCNF [[5, 8], [5, 9], [12, 14], [2, 9, 12], [4, 8, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7146

theorem s_K5_p_7148 : FcLB (evalCNF [[5, 9], [12, 14], [0, 5, 8], [2, 9, 12], [4, 8, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7147

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7149 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]]) 12 :=
  have hn : isNormCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 0 false = [[5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 0 true = [[2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 2 false = [[9, 12], [0, 5, 8], [4, 8, 14], [5, 9, 10], [10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[9, 12], [0, 5, 8], [4, 8, 14], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 2 true = [[0, 5, 8], [4, 8, 14], [5, 9, 10], [10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [4, 8, 14], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 4 false = [[8, 14], [0, 5, 8], [2, 9, 12], [5, 9, 10], [10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[8, 14], [0, 5, 8], [2, 9, 12], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 4 true = [[0, 5, 8], [2, 9, 12], [5, 9, 10], [10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 8], [2, 9, 12], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 5 false = [[0, 8], [9, 10], [2, 9, 12], [4, 8, 14], [10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [9, 10], [2, 9, 12], [4, 8, 14], [10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 5 true = [[2, 9, 12], [4, 8, 14], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12], [4, 8, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 8 false = [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 8 true = [[2, 9, 12], [5, 9, 10], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 9, 12], [5, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 9 false = [[2, 12], [5, 10], [0, 5, 8], [4, 8, 14], [10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[2, 12], [5, 10], [0, 5, 8], [4, 8, 14], [10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 9 true = [[0, 5, 8], [4, 8, 14], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 8], [4, 8, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 10 false = [[5, 9], [12, 14], [0, 5, 8], [2, 9, 12], [4, 8, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 9], [12, 14], [0, 5, 8], [2, 9, 12], [4, 8, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 10 true = [[0, 5, 8], [2, 9, 12], [4, 8, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 12 false = [[2, 9], [10, 14], [0, 5, 8], [4, 8, 14], [5, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[2, 9], [10, 14], [0, 5, 8], [4, 8, 14], [5, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 12 true = [[0, 5, 8], [4, 8, 14], [5, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [4, 8, 14], [5, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 14 false = [[4, 8], [10, 12], [0, 5, 8], [2, 9, 12], [5, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[4, 8], [10, 12], [0, 5, 8], [2, 9, 12], [5, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [10, 12, 14]] 14 true = [[0, 5, 8], [2, 9, 12], [5, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 8], [2, 9, 12], [5, 9, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 8, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7131) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7131) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7131) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7131) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7131) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7131) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7131) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7130) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7131) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7131)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7137) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7137) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7137) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7137) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7137) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7137) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7133) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7137) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7137)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7141) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7141) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7141) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7141) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7141) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7140) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7141) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7145)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7132) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7132) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7132) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7132) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6819) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7132) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7132) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7148) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7132) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7132) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7138) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7132) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7132) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7145) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7132)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6819) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7148) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7138) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6515) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7145) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6515)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6819) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6819) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7148) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6819) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6819) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7138) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6819) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6819) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7145) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6819)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7148) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7148) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7138) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7148) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7148) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7145) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7148)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7138) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7138) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7145) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7138)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7150 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [5, 9, 10], [3, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7149

theorem s_K5_p_7151 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [1, 5, 9, 10], [3, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7150

theorem s_K5_p_7152 : FcLB (evalCNF [[5, 8], [10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_778

theorem s_K5_p_7153 : FcLB (evalCNF [[5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7152

theorem s_K5_p_7154 : FcLB (evalCNF [[3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6520

theorem s_K5_p_7155 : FcLB (evalCNF [[0, 8], [9, 10], [3, 10, 12], [4, 8, 13], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2714

theorem s_K5_p_7156 : FcLB (evalCNF [[10, 12], [0, 5, 8], [4, 8, 13], [5, 9, 10], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7152

theorem s_K5_p_7157 : FcLB (evalCNF [[5, 8], [8, 13], [9, 12, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7099

theorem s_K5_p_7158 : FcLB (evalCNF [[5, 8], [8, 13], [5, 9, 10], [9, 12, 13]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6909 s_K5_p_7157

theorem s_K5_p_7159 : FcLB (evalCNF [[5, 8], [4, 8, 13], [5, 9, 10], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7158

theorem s_K5_p_7160 : FcLB (evalCNF [[0, 5, 8], [4, 8, 13], [5, 9, 10], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7159

theorem s_K5_p_7161 : FcLB (evalCNF [[3, 10], [9, 13], [0, 5, 8], [4, 8, 13], [5, 9, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7106

theorem s_K5_p_7162 : FcLB (evalCNF [[5, 8], [8, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_778

theorem s_K5_p_7163 : FcLB (evalCNF [[8, 13], [0, 5, 8], [3, 10, 12], [5, 9, 10], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7162

theorem s_K5_p_7164 : FcLB (evalCNF [[0, 5, 8], [3, 10, 12], [5, 9, 10], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6539

theorem s_K5_p_7165 : FcLB (evalCNF [[4, 8], [5, 8], [9, 12], [3, 10, 12], [5, 9, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7143

theorem s_K5_p_7166 : FcLB (evalCNF [[4, 8], [9, 12], [0, 5, 8], [3, 10, 12], [5, 9, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7165

theorem s_K5_p_7167 : FcLB (evalCNF [[5, 8], [5, 10], [10, 12], [12, 13], [4, 8, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_496

theorem s_K5_p_7168 : FcLB (evalCNF [[5, 8], [5, 10], [12, 13], [3, 10, 12], [4, 8, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7167

theorem s_K5_p_7169 : FcLB (evalCNF [[5, 10], [12, 13], [0, 5, 8], [3, 10, 12], [4, 8, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7168

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7170 : FcLB (evalCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]]) 12 :=
  have hn : isNormCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 0 false = [[5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 0 true = [[3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 3 false = [[10, 12], [0, 5, 8], [4, 8, 13], [5, 9, 10], [9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[10, 12], [0, 5, 8], [4, 8, 13], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 3 true = [[0, 5, 8], [4, 8, 13], [5, 9, 10], [9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 8], [4, 8, 13], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 4 false = [[8, 13], [0, 5, 8], [3, 10, 12], [5, 9, 10], [9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[8, 13], [0, 5, 8], [3, 10, 12], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 4 true = [[0, 5, 8], [3, 10, 12], [5, 9, 10], [9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 8], [3, 10, 12], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 5 false = [[0, 8], [9, 10], [3, 10, 12], [4, 8, 13], [9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [9, 10], [3, 10, 12], [4, 8, 13], [9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 5 true = [[3, 10, 12], [4, 8, 13], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 10, 12], [4, 8, 13], [9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 8 false = [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [4, 13], [3, 10, 12], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 8 true = [[3, 10, 12], [5, 9, 10], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 10, 12], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 9 false = [[5, 10], [12, 13], [0, 5, 8], [3, 10, 12], [4, 8, 13]] := rfl
  have hn0_9 : isNormCNF [[5, 10], [12, 13], [0, 5, 8], [3, 10, 12], [4, 8, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 9 true = [[0, 5, 8], [3, 10, 12], [4, 8, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 10 false = [[3, 12], [5, 9], [0, 5, 8], [4, 8, 13], [9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[3, 12], [5, 9], [0, 5, 8], [4, 8, 13], [9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 10 true = [[0, 5, 8], [4, 8, 13], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 8], [4, 8, 13], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 12 false = [[3, 10], [9, 13], [0, 5, 8], [4, 8, 13], [5, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[3, 10], [9, 13], [0, 5, 8], [4, 8, 13], [5, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 12 true = [[0, 5, 8], [4, 8, 13], [5, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [4, 8, 13], [5, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 13 false = [[4, 8], [9, 12], [0, 5, 8], [3, 10, 12], [5, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[4, 8], [9, 12], [0, 5, 8], [3, 10, 12], [5, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [9, 12, 13]] 13 true = [[0, 5, 8], [3, 10, 12], [5, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 8], [3, 10, 12], [5, 9, 10]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 8, 9, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7154) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7154) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7154) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7154) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7154) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7154) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7154) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7153) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7154) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7154)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7160) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7160) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7160) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7160) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7160) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7017)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7160) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7156) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7160) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7160)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7164) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7164) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7164) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7164) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7164) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7163) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7164) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7166)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7155) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7155) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7155) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7155) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7169) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7155) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7155) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7017) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7155) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7155) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7161) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7155) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7155) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7166) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7155)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7169) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7017) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7161) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6547) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7166) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6547)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7169) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7169) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7017) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7169) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7169) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7161) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7169) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7169) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7166) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7169)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7017) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7017) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7161) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7017)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7017) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7017) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7166) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7017)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7161) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7161) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7166) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7161)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7171 : FcLB (evalCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [5, 9, 10], [2, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7170

theorem s_K5_p_7172 : FcLB (evalCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [1, 5, 9, 10], [2, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7171

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7173 : FcLB (evalCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 16 :=
  have hn : isNormCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 0 false = [[5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 0 true = [[1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 1 false = [[0, 5, 8], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 8], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 1 true = [[0, 5, 8], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 8], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 2 false = [[0, 5, 8], [9, 12, 13], [1, 5, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 5, 8], [9, 12, 13], [1, 5, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 2 true = [[0, 5, 8], [1, 5, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [1, 5, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 3 false = [[0, 5, 8], [10, 12, 14], [1, 5, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 5, 8], [10, 12, 14], [1, 5, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 3 true = [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 4 false = [[0, 5, 8], [8, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 5, 8], [8, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 4 true = [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 5 false = [[0, 8], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 5 true = [[2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 8 false = [[0, 5], [4, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [4, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 8 true = [[1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 9 false = [[0, 5, 8], [1, 5, 10], [2, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 9 true = [[0, 5, 8], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 8], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 10 false = [[0, 5, 8], [1, 5, 9], [3, 12, 14], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 10 true = [[0, 5, 8], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 8], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 12 false = [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 5, 8], [2, 9, 13], [3, 10, 14], [1, 5, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 12 true = [[0, 5, 8], [1, 5, 9, 10], [4, 8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [1, 5, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 13 false = [[0, 5, 8], [2, 9, 12], [4, 8, 14], [1, 5, 9, 10], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 5, 8], [2, 9, 12], [4, 8, 14], [1, 5, 9, 10], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 13 true = [[0, 5, 8], [1, 5, 9, 10], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 8], [1, 5, 9, 10], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 14 false = [[0, 5, 8], [3, 10, 12], [4, 8, 13], [1, 5, 9, 10], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 5, 8], [3, 10, 12], [4, 8, 13], [1, 5, 9, 10], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] 14 true = [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 8], [1, 5, 9, 10], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7032) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7033) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7033)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7035) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7035) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7035) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7035) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7035)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7037) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7037) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7037) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7037) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7037)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7040)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7040)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7040)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7040)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7040) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7040) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7040)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7040) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7040) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7044) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2655)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7034) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7034)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6742)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6922)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7128) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7128)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7151) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7172) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7151)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7174 : FcLB (evalCNF [[5, 8], [9, 13], [10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_776

theorem s_K5_p_7175 : FcLB (evalCNF [[5, 8], [9, 13], [3, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7174

theorem s_K5_p_7176 : FcLB (evalCNF [[5, 8], [3, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6743

theorem s_K5_p_7177 : FcLB (evalCNF [[5, 8], [2, 9, 13], [3, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7175 s_K5_p_7176

theorem s_K5_p_7178 : FcLB (evalCNF [[9, 13], [3, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1289

theorem s_K5_p_7179 : FcLB (evalCNF [[2, 9, 13], [3, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7178

theorem s_K5_p_7180 : FcLB (evalCNF [[9, 13], [0, 5, 8], [3, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7175 s_K5_p_7178

theorem s_K5_p_7181 : FcLB (evalCNF [[0, 5, 8], [3, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7176

theorem s_K5_p_7182 : FcLB (evalCNF [[5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6658

theorem s_K5_p_7183 : FcLB (evalCNF [[2, 9], [5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7182

theorem s_K5_p_7184 : FcLB (evalCNF [[3, 10, 14], [8, 11, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6745

theorem s_K5_p_7185 : FcLB (evalCNF [[2, 9], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7184

theorem s_K5_p_7186 : FcLB (evalCNF [[5, 8], [10, 14], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7187 : FcLB (evalCNF [[9], [5, 8], [10, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7186

theorem s_K5_p_7188 : FcLB (evalCNF [[5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6028

theorem s_K5_p_7189 : FcLB (evalCNF [[2, 9], [10, 14], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7190 : FcLB (evalCNF [[8], [2, 9], [10, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7189

theorem s_K5_p_7191 : FcLB (evalCNF [[2], [10, 14], [8, 11, 14]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6017

theorem s_K5_p_7192 : FcLB (evalCNF [[2, 9], [10, 14], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7191

theorem s_K5_p_7193 : FcLB (evalCNF [[2, 9], [10, 14], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6497

theorem s_K5_p_7194 : FcLB (evalCNF [[2, 9], [5, 8], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7195 : FcLB (evalCNF [[14], [2, 9], [5, 8], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7194

theorem s_K5_p_7196 : FcLB (evalCNF [[2, 9], [5, 8], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7197 : FcLB (evalCNF [[2, 9], [5, 8], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7196

theorem s_K5_p_7198 : FcLB (evalCNF [[2], [10, 14], [11, 14]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1046

theorem s_K5_p_7199 : FcLB (evalCNF [[2, 9], [10, 14], [11, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7198

theorem s_K5_p_7200 : FcLB (evalCNF [[5], [2, 9], [10, 14], [11, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7199

theorem s_K5_p_7201 : FcLB (evalCNF [[2], [5, 8], [8, 11, 14]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6024

theorem s_K5_p_7202 : FcLB (evalCNF [[2, 9], [5, 8], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7201

theorem s_K5_p_7203 : FcLB (evalCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]]) 9 :=
  have hn : isNormCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 2 false = [[9], [5, 8], [10, 14], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[9], [5, 8], [10, 14], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 2 true = [[5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hr0_5 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 5 false = [[8], [2, 9], [10, 14], [9, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[8], [2, 9], [10, 14], [9, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 5 true = [[2, 9], [10, 14], [8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9], [10, 14], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 8 false = [[5], [2, 9], [10, 14], [11, 14]] := rfl
  have hn0_8 : isNormCNF [[5], [2, 9], [10, 14], [11, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 8 true = [[2, 9], [10, 14], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 9], [10, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 9 false = [[2], [5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[2], [5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 9 true = [[5, 8], [10, 14], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 8], [10, 14], [8, 11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 10 false = [[14], [2, 9], [5, 8], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[14], [2, 9], [5, 8], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 10 true = [[2, 9], [5, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 9], [5, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 11 false = [[2, 9], [5, 8], [8, 14], [10, 14], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[2, 9], [5, 8], [8, 14], [10, 14], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 11 true = [[2, 9], [5, 8], [10, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 9], [5, 8], [10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 14 false = [[10], [2, 9], [5, 8], [8, 11]] := rfl
  have hn0_14 : isNormCNF [[10], [2, 9], [5, 8], [8, 11]] = true := rfl
  have hr1_14 : restrictCNF [[2, 9], [5, 8], [10, 14], [8, 11, 14], [5, 9, 10, 11]] 14 true = [[2, 9], [5, 8], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 9], [5, 8], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [2, 5, 8, 9, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7188) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7188) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7188) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_7188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7188) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7188) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7187) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7188) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7188)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7190) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7190) (fg_km5 hn hn0_8 hr1_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7192 rfl (le_of_ble rfl) s_K5_p_7190) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7190) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7190) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6748)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7190) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7190) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7195) (fg_km5 hn hn1_10 hr1_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7192 rfl (le_of_ble rfl) s_K5_p_7190)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7190) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7190) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7081) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7190) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7190) (fg_km5 hn hn0_14 hr1_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7192 rfl (le_of_ble rfl) s_K5_p_7190) (fg_km2_d2 hn hn1_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7197)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7193) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7193)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7195) (fg_km5 hn hn1_10 hr0_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7200 rfl (le_of_ble rfl) s_K5_p_7193) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7193) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7193)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7081) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7081) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7193) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7200 rfl (le_of_ble rfl) s_K5_p_7193) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7197) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7193) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7193)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7195) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6748)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7081) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6748)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7197)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7195) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7195) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7081) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7195) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7195) (fg_km5 hn hn0_14 hr1_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7202 rfl (le_of_ble rfl) s_K5_p_7195) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7197)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7081) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7081) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7081) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7197)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7204 : FcLB (evalCNF [[2, 9], [10, 14], [0, 5, 8], [8, 11, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7203

theorem s_K5_p_7205 : FcLB (evalCNF [[5, 8], [8, 11, 14], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_432

theorem s_K5_p_7206 : FcLB (evalCNF [[2, 9], [5, 8], [8, 11, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7205

theorem s_K5_p_7207 : FcLB (evalCNF [[2, 9], [0, 5, 8], [8, 11, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7206

theorem s_K5_p_7208 : FcLB (evalCNF [[0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7182

theorem s_K5_p_7209 : FcLB (evalCNF [[5, 8], [8, 14], [5, 9, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_312

theorem s_K5_p_7210 : FcLB (evalCNF [[5, 8], [8, 14], [3, 10, 14], [5, 9, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7080 s_K5_p_7209

theorem s_K5_p_7211 : FcLB (evalCNF [[2, 9], [5, 8], [8, 14], [3, 10, 14], [5, 9, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7210

theorem s_K5_p_7212 : FcLB (evalCNF [[2, 9], [8, 14], [0, 5, 8], [3, 10, 14], [5, 9, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7211

theorem s_K5_p_7213 : FcLB (evalCNF [[3, 10], [5, 8], [8, 11], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6138

theorem s_K5_p_7214 : FcLB (evalCNF [[2, 9], [5, 8], [8, 11], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6138

theorem s_K5_p_7215 : FcLB (evalCNF [[8], [2, 9], [3, 10], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1643

theorem s_K5_p_7216 : FcLB (evalCNF [[2, 9], [3, 10], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7114

theorem s_K5_p_7217 : FcLB (evalCNF [[2], [3, 10], [5, 8], [8, 11], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6778

theorem s_K5_p_7218 : FcLB (evalCNF [[3], [2, 9], [5, 8], [8, 11], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6956

theorem s_K5_p_7219 : FcLB (evalCNF [[8], [2, 9], [3, 10], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7114

theorem s_K5_p_7220 : FcLB (evalCNF [[2], [3, 10], [8, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1672

theorem s_K5_p_7221 : FcLB (evalCNF [[2, 9], [3, 10], [8, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7220

theorem s_K5_p_7222 : FcLB (evalCNF [[11], [2, 9], [3, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7116

theorem s_K5_p_7223 : FcLB (evalCNF [[5], [11], [2, 9], [3, 10]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7222

theorem s_K5_p_7224 : FcLB (evalCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]]) 9 :=
  have hn : isNormCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 2 false = [[9], [3, 10], [5, 8], [8, 11]] := rfl
  have hn0_2 : isNormCNF [[9], [3, 10], [5, 8], [8, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 2 true = [[3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] := rfl
  have hr0_3 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 3 false = [[10], [2, 9], [5, 8], [8, 11]] := rfl
  have hn0_3 : isNormCNF [[10], [2, 9], [5, 8], [8, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 3 true = [[2, 9], [5, 8], [8, 11], [5, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[2, 9], [5, 8], [8, 11], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 5 false = [[8], [2, 9], [3, 10], [9, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[8], [2, 9], [3, 10], [9, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 5 true = [[2, 9], [3, 10], [8, 11]] := rfl
  have hn1_5 : isNormCNF [[2, 9], [3, 10], [8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 8 false = [[5], [11], [2, 9], [3, 10]] := rfl
  have hn0_8 : isNormCNF [[5], [11], [2, 9], [3, 10]] = true := rfl
  have hr1_8 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 8 true = [[2, 9], [3, 10], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 9], [3, 10], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 9 false = [[2], [3, 10], [5, 8], [8, 11], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[2], [3, 10], [5, 8], [8, 11], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 9 true = [[3, 10], [5, 8], [8, 11]] := rfl
  have hn1_9 : isNormCNF [[3, 10], [5, 8], [8, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 10 false = [[3], [2, 9], [5, 8], [8, 11], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[3], [2, 9], [5, 8], [8, 11], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 10 true = [[2, 9], [5, 8], [8, 11]] := rfl
  have hn1_10 : isNormCNF [[2, 9], [5, 8], [8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 11 false = [[8], [2, 9], [3, 10], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[8], [2, 9], [3, 10], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[2, 9], [3, 10], [5, 8], [8, 11], [5, 9, 10, 11]] 11 true = [[2, 9], [3, 10], [5, 8]] := rfl
  have hn1_11 : isNormCNF [[2, 9], [3, 10], [5, 8]] = true := rfl
  cnf_first_gate (vs := [2, 3, 5, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7214) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7213)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7215) (fg_km3 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7213)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7216) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7213)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7217) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7217) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_7213)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7218) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7213)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7219) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7213) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7213)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7215) (fg_km3 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7214) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7214) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7214)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7214) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7216) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7214) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7217) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7214) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7214) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7218) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7218) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7214) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_7214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7219) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7214) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7214) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7214)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7215) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7215) (fg_km5 hn hn0_8 hr1_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7221 rfl (le_of_ble rfl) s_K5_p_7215) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7215) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7215) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7217) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7215) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7215) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7218) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7215) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7215) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7219) (fg_km5 hn hn1_11 hr1_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7221 rfl (le_of_ble rfl) s_K5_p_7215)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7217) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7217) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7216) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7218) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7218) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7216) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7219) (fg_km5 hn hn1_11 hr0_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7223 rfl (le_of_ble rfl) s_K5_p_7216) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7216) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7216)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7217) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7217) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7218) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7217) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7217) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7219) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7217)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7218) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7218) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7219) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7218)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7225 : FcLB (evalCNF [[2, 9], [3, 10], [8, 11], [0, 5, 8], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7224

set_option maxHeartbeats 4000000 in
theorem s_K5_p_7226 : FcLB (evalCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]]) 12 :=
  have hn : isNormCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 0 false = [[2, 9], [5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 0 true = [[2, 9], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 9], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 2 false = [[9], [0, 5, 8], [3, 10, 14], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[9], [0, 5, 8], [3, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 2 true = [[0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 3 false = [[2, 9], [10, 14], [0, 5, 8], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[2, 9], [10, 14], [0, 5, 8], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 3 true = [[2, 9], [0, 5, 8], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[2, 9], [0, 5, 8], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 5 false = [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 5 true = [[2, 9], [3, 10, 14], [8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9], [3, 10, 14], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 8 false = [[0, 5], [2, 9], [11, 14], [3, 10, 14], [5, 9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [2, 9], [11, 14], [3, 10, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 8 true = [[2, 9], [3, 10, 14], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 9], [3, 10, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 9 false = [[2], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[2], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 9 true = [[0, 5, 8], [3, 10, 14], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 8], [3, 10, 14], [8, 11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 10 false = [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 10 true = [[2, 9], [0, 5, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 9], [0, 5, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 11 false = [[2, 9], [8, 14], [0, 5, 8], [3, 10, 14], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[2, 9], [8, 14], [0, 5, 8], [3, 10, 14], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 11 true = [[2, 9], [0, 5, 8], [3, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 9], [0, 5, 8], [3, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 14 false = [[2, 9], [3, 10], [8, 11], [0, 5, 8], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[2, 9], [3, 10], [8, 11], [0, 5, 8], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[2, 9], [0, 5, 8], [3, 10, 14], [8, 11, 14], [5, 9, 10, 11]] 14 true = [[2, 9], [0, 5, 8], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 9], [0, 5, 8], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 8, 9, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7185) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7185) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7185) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7185) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7185) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7185) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7185) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7183) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7185) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7185)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7207) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km3 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km3 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_7208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7212) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7208)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7225) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7208) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7208)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7207) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7207) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7207) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7207) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7207) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7204) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7207) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7225)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7212) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7225) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1686)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7212) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6577) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7225) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6577)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6771)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7212) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6771)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7225) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6771)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7212) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7225) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6964)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7212) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7212) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7225) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7225)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7227 : FcLB (evalCNF [[5, 8], [10, 14], [2, 9, 13], [5, 9, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7174

theorem s_K5_p_7228 : FcLB (evalCNF [[10, 14], [2, 9, 13], [5, 9, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1303

theorem s_K5_p_7229 : FcLB (evalCNF [[10, 14], [0, 5, 8], [2, 9, 13], [5, 9, 10, 11], [8, 11, 13, 14]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7227 s_K5_p_7228

theorem s_K5_p_7230 : FcLB (evalCNF [[5, 8], [2, 9, 13], [5, 9, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6965

theorem s_K5_p_7231 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [5, 9, 10, 11], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7230

theorem s_K5_p_7232 : FcLB (evalCNF [[5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6877

theorem s_K5_p_7233 : FcLB (evalCNF [[3, 10], [9, 13], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7234 : FcLB (evalCNF [[8], [3, 10], [9, 13], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7233

theorem s_K5_p_7235 : FcLB (evalCNF [[3], [9, 13], [8, 11, 13]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6868

theorem s_K5_p_7236 : FcLB (evalCNF [[3, 10], [9, 13], [8, 11, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7235

theorem s_K5_p_7237 : FcLB (evalCNF [[3, 10], [9, 13], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6525

theorem s_K5_p_7238 : FcLB (evalCNF [[3, 10], [5, 8], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7239 : FcLB (evalCNF [[13], [3, 10], [5, 8], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7238

theorem s_K5_p_7240 : FcLB (evalCNF [[3, 10], [5, 8], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_7241 : FcLB (evalCNF [[3, 10], [5, 8], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7240

theorem s_K5_p_7242 : FcLB (evalCNF [[3], [9, 13], [11, 13]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1048

theorem s_K5_p_7243 : FcLB (evalCNF [[3, 10], [9, 13], [11, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7242

theorem s_K5_p_7244 : FcLB (evalCNF [[5], [3, 10], [9, 13], [11, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7243

theorem s_K5_p_7245 : FcLB (evalCNF [[3], [5, 8], [8, 11, 13]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6873

theorem s_K5_p_7246 : FcLB (evalCNF [[3, 10], [5, 8], [8, 11, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7245

theorem s_K5_p_7247 : FcLB (evalCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]]) 9 :=
  have hn : isNormCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 3 false = [[10], [5, 8], [9, 13], [8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[10], [5, 8], [9, 13], [8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 3 true = [[5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] := rfl
  have hr0_5 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 5 false = [[8], [3, 10], [9, 13], [9, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[8], [3, 10], [9, 13], [9, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 5 true = [[3, 10], [9, 13], [8, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 10], [9, 13], [8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 8 false = [[5], [3, 10], [9, 13], [11, 13]] := rfl
  have hn0_8 : isNormCNF [[5], [3, 10], [9, 13], [11, 13]] = true := rfl
  have hr1_8 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 8 true = [[3, 10], [9, 13], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 10], [9, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 9 false = [[13], [3, 10], [5, 8], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[13], [3, 10], [5, 8], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 9 true = [[3, 10], [5, 8], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[3, 10], [5, 8], [8, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 10 false = [[3], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[3], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 10 true = [[5, 8], [9, 13], [8, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[5, 8], [9, 13], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 11 false = [[3, 10], [5, 8], [8, 13], [9, 13], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[3, 10], [5, 8], [8, 13], [9, 13], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 11 true = [[3, 10], [5, 8], [9, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 10], [5, 8], [9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 13 false = [[9], [3, 10], [5, 8], [8, 11]] := rfl
  have hn0_13 : isNormCNF [[9], [3, 10], [5, 8], [8, 11]] = true := rfl
  have hr1_13 : restrictCNF [[3, 10], [5, 8], [9, 13], [8, 11, 13], [5, 9, 10, 11]] 13 true = [[3, 10], [5, 8], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 10], [5, 8], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [3, 5, 8, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7232) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7232) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7232) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7232) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_7232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7232) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6167) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7232) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7232)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7234) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7234) (fg_km5 hn hn0_8 hr1_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7236 rfl (le_of_ble rfl) s_K5_p_7234) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7234) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7234) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7239) (fg_km5 hn hn1_9 hr1_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7236 rfl (le_of_ble rfl) s_K5_p_7234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7234) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7234) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7234) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7234) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7102) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7234) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7234) (fg_km5 hn hn0_13 hr1_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7236 rfl (le_of_ble rfl) s_K5_p_7234) (fg_km2_d2 hn hn1_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7241)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7239) (fg_km5 hn hn1_9 hr0_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7244 rfl (le_of_ble rfl) s_K5_p_7237) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7237) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7237)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7237) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7237)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7102) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7102) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7237) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7237)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7244 rfl (le_of_ble rfl) s_K5_p_7237) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7241) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7237) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7237)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7239) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7239) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7239) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7239) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7102) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7239) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7239) (fg_km5 hn hn0_13 hr1_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7246 rfl (le_of_ble rfl) s_K5_p_7239) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7241)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7102) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km3 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7241)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7102) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7102) (fg_km3 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7102) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7241)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_7248 : FcLB (evalCNF [[3, 10], [5, 8], [2, 9, 13], [8, 11, 13], [5, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7247

theorem s_K5_p_7249 : FcLB (evalCNF [[3, 10], [9, 13], [8, 11, 13], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6164

end FcKernel.Certs
