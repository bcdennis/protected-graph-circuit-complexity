import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c3
import FcKernel.Certs.COVER_M8_c4
import FcKernel.Certs.COVER_M8_c5
import FcKernel.Certs.COVER_M8_c6
import FcKernel.Certs.COVER_M8_c7
import FcKernel.Certs.COVER_M8_c8
import FcKernel.Certs.COVER_M8_c9
import FcKernel.Certs.COVER_M8_c10
import FcKernel.Certs.COVER_M8_c11
import FcKernel.Certs.COVER_M8_c12
import FcKernel.Certs.COVER_M8_c13
import FcKernel.Certs.COVER_M8_c14
import FcKernel.Certs.COVER_M8_c15

namespace FcKernel.Certs

theorem s_COVER_M8_4000 : FcLB (evalCNF [[10], [0, 1], [2, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3999

theorem s_COVER_M8_4001 : FcLB (evalCNF [[2], [10], [0, 1]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2530

theorem s_COVER_M8_4002 : FcLB (evalCNF [[0, 1], [2, 11], [5, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3868 s_COVER_M8_3994 s_COVER_M8_3997 s_COVER_M8_4000 s_COVER_M8_4001

theorem s_COVER_M8_4003 : FcLB (evalCNF [[4], [0, 1], [2, 11], [5, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4002

theorem s_COVER_M8_4004 : FcLB (evalCNF [[0, 1], [2, 11], [4, 5], [5, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4002

theorem s_COVER_M8_4005 : FcLB (evalCNF [[0, 1], [2, 11], [4, 5], [4, 8], [5, 10], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4003 s_COVER_M8_4004

theorem s_COVER_M8_4006 : FcLB (evalCNF [[0, 1], [2, 11], [4, 5], [4, 8], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4005

theorem s_COVER_M8_4007 : FcLB (evalCNF [[2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1199 s_COVER_M8_3643

theorem s_COVER_M8_4008 : FcLB (evalCNF [[0, 1], [6, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2566

theorem s_COVER_M8_4009 : FcLB (evalCNF [[2], [0, 1], [6, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4008

theorem s_COVER_M8_4010 : FcLB (evalCNF [[0, 1], [2, 11], [6, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3877 s_COVER_M8_3994 s_COVER_M8_4009 s_COVER_M8_4000 s_COVER_M8_4001

theorem s_COVER_M8_4011 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4012 : FcLB (evalCNF [[6], [0, 1], [0, 7], [1, 2], [2, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4011

theorem s_COVER_M8_4013 : FcLB (evalCNF [[0, 7], [2, 11], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4014 : FcLB (evalCNF [[0, 7], [2, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1353

theorem s_COVER_M8_4015 : FcLB (evalCNF [[6], [0, 7], [2, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4014

theorem s_COVER_M8_4016 : FcLB (evalCNF [[11], [6, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2565

theorem s_COVER_M8_4017 : FcLB (evalCNF [[2, 11], [6, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4016

theorem s_COVER_M8_4018 : FcLB (evalCNF [[7], [2, 11], [6, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4017

theorem s_COVER_M8_4019 : FcLB (evalCNF [[6], [7], [2, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2347

theorem s_COVER_M8_4020 : FcLB (evalCNF [[0, 7], [2, 11], [6, 10], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4013 s_COVER_M8_839 s_COVER_M8_4015 s_COVER_M8_4018 s_COVER_M8_4019

theorem s_COVER_M8_4021 : FcLB (evalCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  have hn : isNormCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 0 false = [[1], [7], [2, 11], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 11], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 0 true = [[2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 1 false = [[0], [2, 10], [2, 11], [6, 10], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 10], [2, 11], [6, 10], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 1 true = [[0, 7], [2, 11], [6, 10], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 11], [6, 10], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 2 false = [[11], [0, 1], [0, 7], [1, 10], [6, 10]] := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 2 true = [[0, 1], [0, 7], [6, 10], [6, 7, 11]] := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 6 false = [[10], [0, 1], [0, 7], [2, 11], [7, 11]] := rfl
  have hn0_6 : isNormCNF [[10], [0, 1], [0, 7], [2, 11], [7, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 6 true = [[0, 1], [0, 7], [2, 11], [1, 2, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [2, 11], [1, 2, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 7 false = [[0], [2, 11], [6, 10], [6, 11], [1, 2, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [2, 11], [6, 10], [6, 11], [1, 2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 7 true = [[0, 1], [2, 11], [6, 10], [1, 2, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [2, 11], [6, 10], [1, 2, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 10 false = [[6], [0, 1], [0, 7], [1, 2], [2, 11]] := rfl
  have hn0_10 : isNormCNF [[6], [0, 1], [0, 7], [1, 2], [2, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 10 true = [[0, 1], [0, 7], [2, 11], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [2, 11], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 11 false = [[2], [0, 1], [0, 7], [6, 7], [6, 10]] := rfl
  have hn0_11 : isNormCNF [[2], [0, 1], [0, 7], [6, 7], [6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 11 true = [[0, 1], [0, 7], [6, 10], [1, 2, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [6, 10], [1, 2, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 6, 7, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3637) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4020) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4007) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4007)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4007) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4007)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3651) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4010) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4007) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4007)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4012) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4007) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4007)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4007) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4007)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3651) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4010) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3651) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4010)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4012) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4012) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4012) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4012) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4022 : FcLB (evalCNF [[0, 1], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3198 s_COVER_M8_3650

theorem s_COVER_M8_4023 : FcLB (evalCNF [[0, 1], [2, 11], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4021 s_COVER_M8_4022

theorem s_COVER_M8_4024 : FcLB (evalCNF [[0, 1], [2, 11], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4023

theorem s_COVER_M8_4025 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 false = [[1], [8], [4, 5], [5, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [4, 5], [5, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 true = [[1, 10], [4, 5], [4, 8], [5, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 false = [[0], [10], [4, 5], [4, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [4, 5], [4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 true = [[0, 8], [4, 5], [4, 8], [5, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 4 false = [[5], [8], [0, 1], [1, 10]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 4 true = [[0, 1], [0, 8], [1, 10], [5, 10]] := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 false = [[4], [10], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 true = [[0, 1], [0, 8], [1, 10], [4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 false = [[0], [4], [1, 10], [5, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 10], [5, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 true = [[0, 1], [1, 10], [4, 5], [5, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 false = [[1], [5], [0, 8], [4, 8]] := rfl
  have hn0_10 : isNormCNF [[1], [5], [0, 8], [4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 true = [[0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3384 rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3384 rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4026 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [4, 8], [5, 10], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4025

theorem s_COVER_M8_4027 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4026

theorem s_COVER_M8_4028 : FcLB (evalCNF [[0, 1], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4027

theorem s_COVER_M8_4029 : FcLB (evalCNF [[4, 5], [4, 8], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3897

theorem s_COVER_M8_4030 : FcLB (evalCNF [[0, 1], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4029

theorem s_COVER_M8_4031 : FcLB (evalCNF [[4], [2, 11], [6, 11], [1, 2, 10], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3293

theorem s_COVER_M8_4032 : FcLB (evalCNF [[2, 11], [4, 5], [6, 11], [1, 2, 10], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3289

theorem s_COVER_M8_4033 : FcLB (evalCNF [[2, 11], [4, 5], [4, 8], [6, 11], [1, 2, 10], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4031 s_COVER_M8_4032

theorem s_COVER_M8_4034 : FcLB (evalCNF [[2, 11], [4, 5], [4, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4033

theorem s_COVER_M8_4035 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  have hn : isNormCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 false = [[5], [8], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 true = [[5, 6], [6, 7], [7, 8]] := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 false = [[4], [6], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 true = [[4, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[4, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 false = [[5], [7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 true = [[4, 5], [4, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [4, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 false = [[6], [8], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 true = [[4, 5], [4, 8], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[4, 5], [4, 8], [5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 false = [[4], [7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 true = [[4, 5], [5, 6], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 5], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1459 rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1050)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1459 rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1050)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1459 rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1050)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1459 rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1050)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2472 rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2471 rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1458 rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2472 rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2247)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2472 rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2247)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1458 rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_4036 : FcLB (evalCNF [[4, 5], [4, 8], [6, 7], [7, 8], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4035

theorem s_COVER_M8_4037 : FcLB (evalCNF [[4, 5], [4, 8], [6, 7], [0, 7, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4036

theorem s_COVER_M8_4038 : FcLB (evalCNF [[4, 5], [4, 8], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4037

theorem s_COVER_M8_4039 : FcLB (evalCNF [[2, 11], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4038

theorem s_COVER_M8_4040 : FcLB (evalCNF [[0, 1], [2, 11], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4022

theorem s_COVER_M8_4041 : FcLB (evalCNF [[0, 1], [2, 11], [4, 5], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4040

theorem s_COVER_M8_4042 : FcLB (evalCNF [[11], [0, 1], [1, 10], [4, 5], [4, 8], [5, 10], [0, 7, 8]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4026

theorem s_COVER_M8_4043 : FcLB (evalCNF [[4, 8], [7, 11], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4044 : FcLB (evalCNF [[4, 8], [7, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1456

theorem s_COVER_M8_4045 : FcLB (evalCNF [[0], [4, 8], [7, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4044

theorem s_COVER_M8_4046 : FcLB (evalCNF [[7], [0, 1]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_410

theorem s_COVER_M8_4047 : FcLB (evalCNF [[0, 1], [7, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4046

theorem s_COVER_M8_4048 : FcLB (evalCNF [[8], [0, 1], [7, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4047

theorem s_COVER_M8_4049 : FcLB (evalCNF [[8], [7, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_44

theorem s_COVER_M8_4050 : FcLB (evalCNF [[0], [8], [7, 11]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4049

theorem s_COVER_M8_4051 : FcLB (evalCNF [[0, 1], [4, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4043 s_COVER_M8_77 s_COVER_M8_4045 s_COVER_M8_4048 s_COVER_M8_4050

theorem s_COVER_M8_4052 : FcLB (evalCNF [[5], [0, 1], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4051

theorem s_COVER_M8_4053 : FcLB (evalCNF [[0, 1], [4, 5], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4051

theorem s_COVER_M8_4054 : FcLB (evalCNF [[0, 1], [4, 5], [4, 8], [5, 10], [7, 11], [0, 7, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4052 s_COVER_M8_4053

theorem s_COVER_M8_4055 : FcLB (evalCNF [[0, 1], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4042 s_COVER_M8_4054

theorem s_COVER_M8_4056 : FcLB (evalCNF [[4], [2, 10], [2, 11], [5, 6, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1292

theorem s_COVER_M8_4057 : FcLB (evalCNF [[2, 10], [2, 11], [4, 5], [5, 6, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1295

theorem s_COVER_M8_4058 : FcLB (evalCNF [[2, 10], [2, 11], [4, 5], [4, 8], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4056 s_COVER_M8_4057

theorem s_COVER_M8_4059 : FcLB (evalCNF [[0], [2, 10], [2, 11], [4, 5], [4, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4058

theorem s_COVER_M8_4060 : FcLB (evalCNF [[4, 5], [4, 8], [7, 8], [5, 6, 10], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2251

theorem s_COVER_M8_4061 : FcLB (evalCNF [[2, 11], [4, 5], [4, 8], [7, 8], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4060

theorem s_COVER_M8_4062 : FcLB (evalCNF [[1], [2, 11], [4, 5], [4, 8], [7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4061

theorem s_COVER_M8_4063 : FcLB (evalCNF [[1], [2, 11], [4, 5], [4, 8], [7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4061

theorem s_COVER_M8_4064 : FcLB (evalCNF [[2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3197 s_COVER_M8_3932

theorem s_COVER_M8_4065 : FcLB (evalCNF [[0, 1], [2, 11]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2091

theorem s_COVER_M8_4066 : FcLB (evalCNF [[10], [0, 1], [2, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4065

theorem s_COVER_M8_4067 : FcLB (evalCNF [[0, 1], [2, 11], [6, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3994 s_COVER_M8_3877 s_COVER_M8_4066 s_COVER_M8_3880 s_COVER_M8_3873

theorem s_COVER_M8_4068 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4069 : FcLB (evalCNF [[11], [0, 1], [0, 7], [1, 10], [6, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4068

theorem s_COVER_M8_4070 : FcLB (evalCNF [[0, 7], [6, 10], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4071 : FcLB (evalCNF [[0, 7], [6, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_262

theorem s_COVER_M8_4072 : FcLB (evalCNF [[11], [0, 7], [6, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4071

theorem s_COVER_M8_4073 : FcLB (evalCNF [[6], [2, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2090

theorem s_COVER_M8_4074 : FcLB (evalCNF [[2, 11], [6, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4073

theorem s_COVER_M8_4075 : FcLB (evalCNF [[7], [2, 11], [6, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4074

theorem s_COVER_M8_4076 : FcLB (evalCNF [[7], [11], [6, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2534

theorem s_COVER_M8_4077 : FcLB (evalCNF [[0, 7], [2, 11], [6, 10], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4070 s_COVER_M8_891 s_COVER_M8_4072 s_COVER_M8_4075 s_COVER_M8_4076

theorem s_COVER_M8_4078 : FcLB (evalCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  have hn : isNormCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 0 false = [[1], [7], [2, 11], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 11], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 0 true = [[2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 1 false = [[0], [2, 10], [2, 11], [6, 10], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 10], [2, 11], [6, 10], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 1 true = [[0, 7], [2, 11], [6, 10], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 11], [6, 10], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 2 false = [[11], [0, 1], [0, 7], [1, 10], [6, 10]] := rfl
  have hn0_2 : isNormCNF [[11], [0, 1], [0, 7], [1, 10], [6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 2 true = [[0, 1], [0, 7], [6, 10], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [6, 10], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 6 false = [[10], [0, 1], [0, 7], [2, 11], [7, 11]] := rfl
  have hn0_6 : isNormCNF [[10], [0, 1], [0, 7], [2, 11], [7, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 6 true = [[0, 1], [0, 7], [2, 11], [1, 2, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [2, 11], [1, 2, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 7 false = [[0], [2, 11], [6, 10], [6, 11], [1, 2, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [2, 11], [6, 10], [6, 11], [1, 2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 7 true = [[0, 1], [2, 11], [6, 10], [1, 2, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [2, 11], [6, 10], [1, 2, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 10 false = [[6], [0, 1], [0, 7], [1, 2], [2, 11]] := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 10 true = [[0, 1], [0, 7], [2, 11], [6, 7, 11]] := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 11 false = [[2], [0, 1], [0, 7], [6, 7], [6, 10]] := rfl
  have hn0_11 : isNormCNF [[2], [0, 1], [0, 7], [6, 7], [6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 11 true = [[0, 1], [0, 7], [6, 10], [1, 2, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [6, 10], [1, 2, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 6, 7, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3927) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4077) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4064) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4064)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4069) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4064) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4064)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4064) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4064)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3939) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4067) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4064) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4064)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4064) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4064)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4069) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4069) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3939) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4067) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3939) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4067)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4069) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4069) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3931) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4079 : FcLB (evalCNF [[1], [2, 11], [6, 10], [6, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3291

theorem s_COVER_M8_4080 : FcLB (evalCNF [[0, 1], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4079 s_COVER_M8_1199

theorem s_COVER_M8_4081 : FcLB (evalCNF [[0, 1], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4080 s_COVER_M8_3938

theorem s_COVER_M8_4082 : FcLB (evalCNF [[0, 1], [2, 11], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4078 s_COVER_M8_4081

theorem s_COVER_M8_4083 : FcLB (evalCNF [[4], [0, 1], [2, 11], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4082

theorem s_COVER_M8_4084 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 false = [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 true = [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 false = [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 true = [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 false = [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 true = [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 false = [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 true = [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 false = [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 false = [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 false = [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 true = [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 false = [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 true = [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2399 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2399 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2397 rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4085 : FcLB (evalCNF [[0, 1], [0, 8], [2, 11], [4, 5], [4, 8], [6, 11], [1, 2, 10], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4084

theorem s_COVER_M8_4086 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3394

theorem s_COVER_M8_4087 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4086

theorem s_COVER_M8_4088 : FcLB (evalCNF [[11], [0, 1], [1, 10], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4087

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4089 : FcLB (evalCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 0 false = [[1], [2, 11], [4, 5], [4, 8], [7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [2, 11], [4, 5], [4, 8], [7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 0 true = [[2, 11], [4, 5], [4, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 11], [4, 5], [4, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 1 false = [[0], [2, 10], [2, 11], [4, 5], [4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 10], [2, 11], [4, 5], [4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 1 true = [[2, 11], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 2 false = [[11], [0, 1], [1, 10], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_2 : isNormCNF [[11], [0, 1], [1, 10], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 2 true = [[0, 1], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 4 false = [[5], [8], [0, 1], [2, 11], [1, 2, 10], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [2, 11], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 4 true = [[0, 1], [2, 11], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [2, 11], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 5 false = [[4], [0, 1], [2, 11], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [0, 1], [2, 11], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 5 true = [[0, 1], [2, 11], [4, 8], [0, 7, 8], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [2, 11], [4, 8], [0, 7, 8], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 6 false = [[0, 1], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 6 true = [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 7 false = [[0, 1], [0, 8], [2, 11], [4, 5], [4, 8], [6, 11], [1, 2, 10], [5, 6, 10]] := rfl
  have hr1_7 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 7 true = [[0, 1], [2, 11], [4, 5], [4, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hr0_8 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 8 false = [[4], [0, 1], [0, 7], [2, 11], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 1], [0, 7], [2, 11], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 8 true = [[0, 1], [2, 11], [4, 5], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [2, 11], [4, 5], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 10 false = [[0, 1], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 10 true = [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 11 false = [[2], [0, 1], [4, 5], [4, 8], [6, 7], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_11 : isNormCNF [[2], [0, 1], [4, 5], [4, 8], [6, 7], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] 11 true = [[0, 1], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4063) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4063) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4034) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4034)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4030) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4063) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4063) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4034) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4063) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4063) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4034) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4034)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4062) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4034)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4041) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4063) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4063) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4034) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4063) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4063) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4034) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4034)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4030) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4059) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4024) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4039) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4024)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4059) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4059) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4039) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4059) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4041) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4041)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4059) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3899) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4028) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3899) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4028)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4030) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4030) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4030) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4030)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4030) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4030) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4088) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4030) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4030)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4083) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3993) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4024) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4024)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km4 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4024)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4041) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4041)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km4 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4024)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3899) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4028) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3899) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4028)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4083) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3993)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4041) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4041)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4083) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3993)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3899) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4028) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3899) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4028)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4006)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4041) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4055)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4055) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3899) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4028)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4006) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4006) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4085) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4006) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4006)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4041) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3961) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4041) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4041)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3899) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4028)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4090 : FcLB (evalCNF [[2, 10], [4, 5], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3355

theorem s_COVER_M8_4091 : FcLB (evalCNF [[0], [2, 10], [4, 5], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4090

theorem s_COVER_M8_4092 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6, 10], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3547

theorem s_COVER_M8_4093 : FcLB (evalCNF [[3, 11], [4, 5], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4092

theorem s_COVER_M8_4094 : FcLB (evalCNF [[1, 10], [3, 11], [4, 5], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4093

theorem s_COVER_M8_4095 : FcLB (evalCNF [[4], [0, 8]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_937

theorem s_COVER_M8_4096 : FcLB (evalCNF [[0, 8], [4, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4095

theorem s_COVER_M8_4097 : FcLB (evalCNF [[3], [0, 8], [4, 5]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4096

theorem s_COVER_M8_4098 : FcLB (evalCNF [[0, 8], [3, 11], [4, 5], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3847 s_COVER_M8_1889 s_COVER_M8_4097 s_COVER_M8_1895 s_COVER_M8_1897

theorem s_COVER_M8_4099 : FcLB (evalCNF [[1], [0, 8], [3, 11], [4, 5], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4098

theorem s_COVER_M8_4100 : FcLB (evalCNF [[0, 1], [0, 8], [3, 11], [4, 5], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4098

theorem s_COVER_M8_4101 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [3, 11], [4, 5], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4099 s_COVER_M8_4100

theorem s_COVER_M8_4102 : FcLB (evalCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4101

theorem s_COVER_M8_4103 : FcLB (evalCNF [[4], [3, 11], [7, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2014

theorem s_COVER_M8_4104 : FcLB (evalCNF [[3, 11], [4, 5], [7, 8], [7, 11], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4103 s_COVER_M8_1904

theorem s_COVER_M8_4105 : FcLB (evalCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4104 s_COVER_M8_1964

theorem s_COVER_M8_4106 : FcLB (evalCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1921 s_COVER_M8_4105

theorem s_COVER_M8_4107 : FcLB (evalCNF [[3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4106

theorem s_COVER_M8_4108 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 false = [[1], [8], [4, 5], [5, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [4, 5], [5, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 true = [[1, 10], [4, 5], [4, 8], [5, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 false = [[0], [10], [4, 5], [4, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [4, 5], [4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 true = [[0, 8], [4, 5], [4, 8], [5, 10]] := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 4 false = [[5], [8], [0, 1], [1, 10]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 4 true = [[0, 1], [0, 8], [1, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [1, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 false = [[4], [10], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 true = [[0, 1], [0, 8], [1, 10], [4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 false = [[0], [4], [1, 10], [5, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 10], [5, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 true = [[0, 1], [1, 10], [4, 5], [5, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 false = [[1], [5], [0, 8], [4, 8]] := rfl
  have hn0_10 : isNormCNF [[1], [5], [0, 8], [4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 true = [[0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3393 rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3393 rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3381)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4109 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4108

theorem s_COVER_M8_4110 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4109

theorem s_COVER_M8_4111 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4110

theorem s_COVER_M8_4112 : FcLB (evalCNF [[0, 1], [1, 10], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2797

theorem s_COVER_M8_4113 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4112

theorem s_COVER_M8_4114 : FcLB (evalCNF [[1], [3, 11], [7, 11], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3710

theorem s_COVER_M8_4115 : FcLB (evalCNF [[0, 1], [3, 11], [7, 11], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3706

theorem s_COVER_M8_4116 : FcLB (evalCNF [[0, 1], [1, 10], [3, 11], [7, 11], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4114 s_COVER_M8_4115

theorem s_COVER_M8_4117 : FcLB (evalCNF [[0, 1], [1, 10], [3, 11], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4116

theorem s_COVER_M8_4118 : FcLB (evalCNF [[1, 10], [6, 7], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4119 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 false = [[1], [7], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 true = [[1, 10], [6, 7], [6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 false = [[0], [10], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 true = [[0, 7], [6, 7], [6, 10]] := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 1]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 1]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 true = [[0, 1], [0, 7], [1, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 false = [[0], [6], [1, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 true = [[0, 1], [1, 10], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 10], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 false = [[1], [6], [0, 7]] := rfl
  have hn0_10 : isNormCNF [[1], [6], [0, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 true = [[0, 1], [0, 7], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 6, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2639 rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2592)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2531 rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2529 rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2640 rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2639 rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2592)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2639 rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2592)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2639 rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2592)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2529 rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2640 rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2529 rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2528)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_4120 : FcLB (evalCNF [[0, 1], [1, 10], [6, 7], [6, 10], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4119

theorem s_COVER_M8_4121 : FcLB (evalCNF [[0, 1], [1, 10], [6, 7], [0, 7, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4120

theorem s_COVER_M8_4122 : FcLB (evalCNF [[0, 1], [1, 10], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4121

theorem s_COVER_M8_4123 : FcLB (evalCNF [[0, 1], [1, 10], [3, 11], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4122

theorem s_COVER_M8_4124 : FcLB (evalCNF [[3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4105

theorem s_COVER_M8_4125 : FcLB (evalCNF [[0, 1], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4124

theorem s_COVER_M8_4126 : FcLB (evalCNF [[11], [0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4109

theorem s_COVER_M8_4127 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [3, 11], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]]) 12 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4126 s_COVER_M8_3461

theorem s_COVER_M8_4128 : FcLB (evalCNF [[3], [0, 1], [1, 10], [4, 5], [5, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3266

theorem s_COVER_M8_4129 : FcLB (evalCNF [[3], [7], [0, 1], [1, 10], [4, 5], [5, 10]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4128

theorem s_COVER_M8_4130 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 0 false = [[1], [7], [3, 4], [3, 11], [4, 5], [5, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [3, 4], [3, 11], [4, 5], [5, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 0 true = [[1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 1 false = [[0], [10], [3, 4], [3, 11], [4, 5], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [3, 4], [3, 11], [4, 5], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 1 true = [[0, 7], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 3 false = [[4], [11], [0, 1], [0, 7], [1, 10], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [0, 1], [0, 7], [1, 10], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 3 true = [[0, 1], [0, 7], [1, 10], [4, 5], [5, 10], [7, 11]] := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 4 false = [[3], [5], [0, 1], [0, 7], [1, 10], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [0, 1], [0, 7], [1, 10], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 4 true = [[0, 1], [0, 7], [1, 10], [3, 11], [5, 10], [7, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 7], [1, 10], [3, 11], [5, 10], [7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 5 false = [[4], [10], [0, 1], [0, 7], [3, 11], [7, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [0, 1], [0, 7], [3, 11], [7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 5 true = [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [7, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 7 false = [[0], [11], [1, 10], [3, 4], [4, 5], [5, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [1, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 7 true = [[0, 1], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 10 false = [[1], [5], [0, 7], [3, 4], [3, 11], [7, 11]] := rfl
  have hn0_10 : isNormCNF [[1], [5], [0, 7], [3, 4], [3, 11], [7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 10 true = [[0, 1], [0, 7], [3, 4], [3, 11], [4, 5], [7, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [3, 4], [3, 11], [4, 5], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 11 false = [[3], [7], [0, 1], [1, 10], [4, 5], [5, 10]] := rfl
  have hn0_11 : isNormCNF [[3], [7], [0, 1], [1, 10], [4, 5], [5, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 11 true = [[0, 1], [0, 7], [1, 10], [3, 4], [4, 5], [5, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [1, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 7, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3787 rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3979)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3780 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3949 rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3767)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3773 rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3946 rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3762)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3780 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3787 rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3979)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3787 rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3979)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3787 rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3979)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3780 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3780 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3780 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3780 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3780 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3773 rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3949 rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3767)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3773 rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3968)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4131 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4130

theorem s_COVER_M8_4132 : FcLB (evalCNF [[0, 1], [1, 10], [6, 10], [0, 7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3654

theorem s_COVER_M8_4133 : FcLB (evalCNF [[0, 1], [1, 10], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4132

theorem s_COVER_M8_4134 : FcLB (evalCNF [[4], [0, 1], [1, 10], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4133

theorem s_COVER_M8_4135 : FcLB (evalCNF [[4], [0, 1], [1, 10], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4133

theorem s_COVER_M8_4136 : FcLB (evalCNF [[4], [3, 11], [7, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3708

theorem s_COVER_M8_4137 : FcLB (evalCNF [[3, 11], [4, 5], [7, 8], [7, 11], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4136 s_COVER_M8_1883

theorem s_COVER_M8_4138 : FcLB (evalCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4137 s_COVER_M8_2074

theorem s_COVER_M8_4139 : FcLB (evalCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2050 s_COVER_M8_4138

theorem s_COVER_M8_4140 : FcLB (evalCNF [[1], [3, 11], [4, 5], [7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4139

theorem s_COVER_M8_4141 : FcLB (evalCNF [[4], [0, 1], [0, 7], [3, 11], [7, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3807

theorem s_COVER_M8_4142 : FcLB (evalCNF [[4], [10], [0, 1], [0, 7], [3, 11], [7, 11]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4141

theorem s_COVER_M8_4143 : FcLB (evalCNF [[0], [1, 10], [3, 4], [4, 5], [5, 10]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3760

theorem s_COVER_M8_4144 : FcLB (evalCNF [[0], [11], [1, 10], [3, 4], [4, 5], [5, 10]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4143

theorem s_COVER_M8_4145 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 0 false = [[1], [7], [3, 4], [3, 11], [4, 5], [5, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [3, 4], [3, 11], [4, 5], [5, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 0 true = [[1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 1 false = [[0], [10], [3, 4], [3, 11], [4, 5], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [3, 4], [3, 11], [4, 5], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 1 true = [[0, 7], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 3 false = [[4], [11], [0, 1], [0, 7], [1, 10], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [0, 1], [0, 7], [1, 10], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 3 true = [[0, 1], [0, 7], [1, 10], [4, 5], [5, 10], [7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 7], [1, 10], [4, 5], [5, 10], [7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 4 false = [[3], [5], [0, 1], [0, 7], [1, 10], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [0, 1], [0, 7], [1, 10], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 4 true = [[0, 1], [0, 7], [1, 10], [3, 11], [5, 10], [7, 11]] := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 5 false = [[4], [10], [0, 1], [0, 7], [3, 11], [7, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [0, 1], [0, 7], [3, 11], [7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 5 true = [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [7, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 7 false = [[0], [11], [1, 10], [3, 4], [4, 5], [5, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [1, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 7 true = [[0, 1], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 10 false = [[1], [5], [0, 7], [3, 4], [3, 11], [7, 11]] := rfl
  have hn0_10 : isNormCNF [[1], [5], [0, 7], [3, 4], [3, 11], [7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 10 true = [[0, 1], [0, 7], [3, 4], [3, 11], [4, 5], [7, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [3, 4], [3, 11], [4, 5], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 11 false = [[3], [7], [0, 1], [1, 10], [4, 5], [5, 10]] := rfl
  have hn0_11 : isNormCNF [[3], [7], [0, 1], [1, 10], [4, 5], [5, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]] 11 true = [[0, 1], [0, 7], [1, 10], [3, 4], [4, 5], [5, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [1, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 7, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3811 rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3804)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3954 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3819 rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3809)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3811 rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3804)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3811 rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3804)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3984 rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3811 rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3804) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3804)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3954 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3819 rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3809)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4142 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4144 rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3984 rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3819 rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3809)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3954 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3954 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3984 rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3954 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3819 rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3809)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3819 rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3809)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3819 rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3809)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3819 rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3809) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3809)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4142 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3984 rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3984 rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3984 rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3974)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4146 : FcLB (evalCNF [[0, 1], [1, 10], [3, 11], [4, 5], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4145

theorem s_COVER_M8_4147 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [4, 8], [5, 10], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3614

theorem s_COVER_M8_4148 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4147

theorem s_COVER_M8_4149 : FcLB (evalCNF [[11], [0, 1], [1, 10], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4148

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4150 : FcLB (evalCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 0 false = [[1], [3, 11], [4, 5], [7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [3, 11], [4, 5], [7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 0 true = [[1, 10], [3, 11], [4, 5], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 11], [4, 5], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 1 false = [[0], [10], [3, 11], [4, 5], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [3, 11], [4, 5], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 1 true = [[3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 3 false = [[11], [0, 1], [1, 10], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[11], [0, 1], [1, 10], [4, 5], [4, 8], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 3 true = [[0, 1], [1, 10], [4, 5], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 10], [4, 5], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 4 false = [[5], [0, 1], [1, 10], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [0, 1], [1, 10], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 4 true = [[0, 1], [1, 10], [3, 11], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 10], [3, 11], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 5 false = [[4], [0, 1], [1, 10], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [0, 1], [1, 10], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 5 true = [[0, 1], [1, 10], [3, 11], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [1, 10], [3, 11], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 6 false = [[0, 1], [1, 10], [3, 11], [4, 5], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8]] := rfl
  have hr1_6 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 6 true = [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8]] := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 7 false = [[0, 1], [0, 8], [1, 10], [3, 11], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [0, 8], [1, 10], [3, 11], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 7 true = [[0, 1], [1, 10], [3, 11], [4, 5], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 10], [3, 11], [4, 5], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 8 false = [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 8 true = [[0, 1], [1, 10], [3, 11], [4, 5], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 10], [3, 11], [4, 5], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 10 false = [[1], [3, 11], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_10 : isNormCNF [[1], [3, 11], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 10 true = [[0, 1], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 11 false = [[3], [0, 1], [1, 10], [4, 5], [6, 7], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_11 : isNormCNF [[3], [0, 1], [1, 10], [4, 5], [6, 7], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 11 true = [[0, 1], [1, 10], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [1, 10], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4140) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4107) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4094) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4113) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4113)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_777) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4123) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_777) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4123)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4117) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4102) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4140) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4094)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4131) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4140) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4131) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4094)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4111) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4111)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4113) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4113)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_777) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4123) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4107) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4117) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4102) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4131) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4131) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4131) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4111) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4111)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4113) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4113) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4113)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4102) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4113) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4113) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4113) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4149) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4113) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4113)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4117) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4102) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_777) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4123)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4131) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_777) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4131) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4123)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4111) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4111)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4102) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4134) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4117) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4117) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4117)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4102) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4102) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4102) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4146) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4102) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4102)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4131) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4127)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4127) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4111)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4131) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4131) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4111)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4125) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4125)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4151 : FcLB (evalCNF [[0, 1], [6, 10], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4082

theorem s_COVER_M8_4152 : FcLB (evalCNF [[4], [0, 1], [6, 10], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4151

theorem s_COVER_M8_4153 : FcLB (evalCNF [[4, 5], [7, 8], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4139

theorem s_COVER_M8_4154 : FcLB (evalCNF [[1], [4, 5], [7, 8], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4153

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4155 : FcLB (evalCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]]) 16 :=
  have hn : isNormCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 0 false = [[1], [4, 5], [7, 8], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 0 true = [[4, 5], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 1 false = [[0], [2, 10], [4, 5], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 10], [4, 5], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 1 true = [[4, 5], [0, 7, 8], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[4, 5], [0, 7, 8], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 2 false = [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 2 true = [[0, 1], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 3 false = [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [2, 11], [4, 5], [4, 8], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 3 true = [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 4 false = [[5], [0, 1], [3, 8], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [0, 1], [3, 8], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 4 true = [[0, 1], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 5 false = [[4], [0, 1], [6, 10], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [0, 1], [6, 10], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 5 true = [[0, 1], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 6 false = [[0, 1], [4, 5], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [4, 5], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 6 true = [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 7 false = [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 7 true = [[0, 1], [4, 5], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [4, 5], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 8 false = [[0, 1], [0, 7], [3, 4], [4, 5], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 1], [0, 7], [3, 4], [4, 5], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 8 true = [[0, 1], [4, 5], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [4, 5], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 10 false = [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 10 true = [[0, 1], [4, 5], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [4, 5], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 11 false = [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10], [6, 7, 11]] 11 true = [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [4, 5], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3842) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3842) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3842) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3842) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3842) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3842) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3842) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3842) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3842) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4154) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3842) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3842)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4091) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3828)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4091) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3828)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3658) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3662) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4091) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3828)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4091) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3828)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3988) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4091) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3988) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3828)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4091) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3828)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4091) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3828)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km4 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4089)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3658) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3662) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km4 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3988) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3988) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km4 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km4 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3658) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km4 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3988) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4089)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4089) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km4 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3658) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3658) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3658)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3658)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3662)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3662) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4152) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3662)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3988) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3827)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3827) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3988) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3378)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3988) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3988) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3681) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3900) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3681)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4156 : FcLB (evalCNF [[1, 2], [1, 9], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_36

theorem s_COVER_M8_4157 : FcLB (evalCNF [[5], [1, 2], [1, 9], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4156

theorem s_COVER_M8_4158 : FcLB (evalCNF [[3, 8], [5, 9], [5, 10], [7, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4159 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4160 : FcLB (evalCNF [[9], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_135

theorem s_COVER_M8_4161 : FcLB (evalCNF [[3, 8], [5, 9], [7, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4160

theorem s_COVER_M8_4162 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 10) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_201 s_COVER_M8_4157 s_COVER_M8_4158 s_COVER_M8_4159 s_COVER_M8_4161

theorem s_COVER_M8_4163 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [5, 10], [0, 1, 9]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_705 s_COVER_M8_332

theorem s_COVER_M8_4164 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [5, 10], [7, 11], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4163

theorem s_COVER_M8_4165 : FcLB (evalCNF [[3], [0, 7], [1, 10], [5, 9], [5, 10], [7, 11], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4164

theorem s_COVER_M8_4166 : FcLB (evalCNF [[1, 10], [3, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4167 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 9], [5, 10], [0, 1, 9]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4168 : FcLB (evalCNF [[3], [1, 10], [5, 9], [5, 10], [0, 1, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_0

theorem s_COVER_M8_4169 : FcLB (evalCNF [[1, 10], [3, 11], [5, 9], [5, 10], [0, 1, 9]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4168

theorem s_COVER_M8_4170 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 7) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4165 s_COVER_M8_3540 s_COVER_M8_4166 s_COVER_M8_4167 s_COVER_M8_4169

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4171 : FcLB (evalCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]]) 14 :=
  have hn : isNormCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_0 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 0 false = [[1, 9], [3, 8], [5, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [3, 8], [5, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 0 true = [[3, 8], [5, 9], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_0 : isNormCNF [[3, 8], [5, 9], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_1 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 1 false = [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr1_1 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 1 true = [[3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_2 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 2 false = [[1, 10], [3, 8], [3, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8]] := rfl
  have hr1_2 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 2 true = [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8]] := rfl
  have hr0_3 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 3 false = [[8], [2, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_3 : isNormCNF [[8], [2, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_3 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 3 true = [[5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_3 : isNormCNF [[5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr0_5 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 5 false = [[9], [10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 5 true = [[3, 8], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 8], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_7 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 7 false = [[11], [0, 8], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 8], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 7 true = [[3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_7 : isNormCNF [[3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_8 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 8 false = [[3], [0, 7], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 7], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_8 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 8 true = [[5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 9 false = [[5], [0, 1], [3, 8], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [3, 8], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_9 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 9 true = [[3, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_9 : isNormCNF [[3, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_10 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 10 false = [[5], [1, 2], [3, 8], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11]] := rfl
  have hn0_10 : isNormCNF [[5], [1, 2], [3, 8], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr1_10 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 10 true = [[3, 8], [5, 9], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_10 : isNormCNF [[3, 8], [5, 9], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 11 false = [[7], [2, 3], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_11 : isNormCNF [[7], [2, 3], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_11 : restrictCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] 11 true = [[3, 8], [5, 9], [5, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_11 : isNormCNF [[3, 8], [5, 9], [5, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4162) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_32)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_72) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_72)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_11) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_11)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4162) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4162) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_32) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_32)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_99) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_99)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4162) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4162) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_32) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_32)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4162) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4162) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_32) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_32)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_103) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_103)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_72) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_72)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_11) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_11)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km4 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_800) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_800)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_99) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_99)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_216) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_95)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_254) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_91)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_103) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_103)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_72) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_72)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_72) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_72)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_72) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_72)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_72) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_72)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_72) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_72)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_72) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_72)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4170) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_72) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_72)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_11) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_11)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_11) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_11)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_11) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_11)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_11) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_11)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_132) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_11) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_11)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_99) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_99)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_216) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_95) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_216) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_95)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_254) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_91) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_254) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_91)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_103) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_103)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_99) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_99)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_99) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_99)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_99) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_99)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_55)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_254) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_91) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_254) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_91)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_103) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_103)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_55) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_55)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_213) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_55) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_55)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_103) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_214) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_103)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4172 : FcLB (evalCNF [[2], [4], [5, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2446

theorem s_COVER_M8_4173 : FcLB (evalCNF [[3], [5], [2, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_822

theorem s_COVER_M8_4174 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]]) 7 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 false = [[3], [10], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 true = [[3, 4], [4, 5], [5, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 false = [[2], [4], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 true = [[2, 10], [4, 5], [5, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 false = [[3], [5], [2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 true = [[2, 3], [2, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [2, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 false = [[4], [10], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 true = [[2, 3], [2, 10], [3, 4]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [2, 10], [3, 4]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 false = [[2], [5], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 true = [[2, 3], [3, 4], [4, 5]] := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4172 rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3033)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4173 rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2460 rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2461 rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4172 rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3033)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4172 rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3033)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2461 rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2460 rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2461 rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2461 rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_4175 : FcLB (evalCNF [[2, 10], [3, 4], [4, 5], [5, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4174

theorem s_COVER_M8_4176 : FcLB (evalCNF [[3, 4], [4, 5], [5, 10], [1, 2, 10], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4175

theorem s_COVER_M8_4177 : FcLB (evalCNF [[3, 4], [5, 10], [1, 2, 10], [2, 3, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4176

theorem s_COVER_M8_4178 : FcLB (evalCNF [[3, 4], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4177

theorem s_COVER_M8_4179 : FcLB (evalCNF [[0, 9], [3, 4], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4180 : FcLB (evalCNF [[4], [0, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_271

theorem s_COVER_M8_4181 : FcLB (evalCNF [[0, 9], [3, 4]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4180

theorem s_COVER_M8_4182 : FcLB (evalCNF [[5], [0, 9], [3, 4]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4181

theorem s_COVER_M8_4183 : FcLB (evalCNF [[0, 9], [3, 4], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4179 s_COVER_M8_2418 s_COVER_M8_4182 s_COVER_M8_2424 s_COVER_M8_2425

theorem s_COVER_M8_4184 : FcLB (evalCNF [[7], [0, 9], [3, 4], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4183

theorem s_COVER_M8_4185 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4183

theorem s_COVER_M8_4186 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [5, 10], [7, 11], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4184 s_COVER_M8_4185

theorem s_COVER_M8_4187 : FcLB (evalCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4186

theorem s_COVER_M8_4188 : FcLB (evalCNF [[4], [1, 9], [1, 10], [5, 10]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2964

theorem s_COVER_M8_4189 : FcLB (evalCNF [[1, 9], [1, 10], [3, 4], [5, 10], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4188 s_COVER_M8_2432

theorem s_COVER_M8_4190 : FcLB (evalCNF [[1, 9], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4189 s_COVER_M8_2926

theorem s_COVER_M8_4191 : FcLB (evalCNF [[1, 9], [3, 4], [5, 10], [1, 2, 10], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2450 s_COVER_M8_4190

theorem s_COVER_M8_4192 : FcLB (evalCNF [[3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4191

theorem s_COVER_M8_4193 : FcLB (evalCNF [[0, 9], [3, 4], [3, 11], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4194 : FcLB (evalCNF [[0, 7], [0, 9], [3, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4195 : FcLB (evalCNF [[0, 7], [0, 9], [4, 9], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4196 : FcLB (evalCNF [[3, 4], [3, 11], [4, 9], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4197 : FcLB (evalCNF [[0, 7], [0, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4198 : FcLB (evalCNF [[4], [0, 7], [0, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4197

theorem s_COVER_M8_4199 : FcLB (evalCNF [[4], [11], [0, 7], [0, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4198

theorem s_COVER_M8_4200 : FcLB (evalCNF [[3, 4], [4, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4201 : FcLB (evalCNF [[0], [3, 4], [4, 9]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4200

theorem s_COVER_M8_4202 : FcLB (evalCNF [[0], [11], [3, 4], [4, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4201

theorem s_COVER_M8_4203 : FcLB (evalCNF [[0, 7], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4204 : FcLB (evalCNF [[3], [0, 7], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4203

theorem s_COVER_M8_4205 : FcLB (evalCNF [[3], [9], [0, 7], [7, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4204

theorem s_COVER_M8_4206 : FcLB (evalCNF [[3, 4], [3, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4207 : FcLB (evalCNF [[7], [3, 4], [3, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4206

theorem s_COVER_M8_4208 : FcLB (evalCNF [[7], [9], [3, 4], [3, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4207

theorem s_COVER_M8_4209 : FcLB (evalCNF [[3, 11], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4210 : FcLB (evalCNF [[4], [3, 11], [7, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4209

theorem s_COVER_M8_4211 : FcLB (evalCNF [[0], [4], [3, 11], [7, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4210

theorem s_COVER_M8_4212 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]]) 8 :=
  have hn : isNormCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 0 false = [[7], [9], [3, 4], [3, 11]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [3, 4], [3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 0 true = [[3, 4], [3, 11], [4, 9], [7, 11]] := rfl
  have hn1_0 : isNormCNF [[3, 4], [3, 11], [4, 9], [7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 3 false = [[4], [11], [0, 7], [0, 9]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [0, 7], [0, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 3 true = [[0, 7], [0, 9], [4, 9], [7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [0, 9], [4, 9], [7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 4 false = [[3], [9], [0, 7], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 4 true = [[0, 7], [0, 9], [3, 11], [7, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [0, 9], [3, 11], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 7 false = [[0], [11], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 7 true = [[0, 9], [3, 4], [3, 11], [4, 9]] := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 9 false = [[0], [4], [3, 11], [7, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [3, 11], [7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 9 true = [[0, 7], [3, 4], [3, 11], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [3, 4], [3, 11], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 11 false = [[3], [7], [0, 9], [4, 9]] := rfl
  have hn0_11 : isNormCNF [[3], [7], [0, 9], [4, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 11 true = [[0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 7, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4199 rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4195)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4211 rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4208 rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4196)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4199 rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4195)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4199 rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4195)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4211 rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3743)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4213 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [4, 9], [7, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4212

theorem s_COVER_M8_4214 : FcLB (evalCNF [[0, 7], [3, 4], [4, 9], [7, 11], [0, 1, 9], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4213

theorem s_COVER_M8_4215 : FcLB (evalCNF [[0, 7], [3, 4], [7, 11], [0, 1, 9], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4214

theorem s_COVER_M8_4216 : FcLB (evalCNF [[0, 7], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2183

theorem s_COVER_M8_4217 : FcLB (evalCNF [[0, 7], [3, 4], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4216

theorem s_COVER_M8_4218 : FcLB (evalCNF [[1, 9], [1, 10], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4219 : FcLB (evalCNF [[1, 10], [5, 10], [0, 1, 9]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4218

theorem s_COVER_M8_4220 : FcLB (evalCNF [[1, 10], [5, 10], [0, 1, 9], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_332 s_COVER_M8_4219

theorem s_COVER_M8_4221 : FcLB (evalCNF [[7], [1, 10], [5, 10], [0, 1, 9], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4220

theorem s_COVER_M8_4222 : FcLB (evalCNF [[1, 10], [5, 10], [4, 5, 9]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_680

theorem s_COVER_M8_4223 : FcLB (evalCNF [[1, 10], [5, 10], [0, 1, 9], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2432 s_COVER_M8_4222

theorem s_COVER_M8_4224 : FcLB (evalCNF [[0, 7], [1, 10], [5, 10], [0, 1, 9], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4223

theorem s_COVER_M8_4225 : FcLB (evalCNF [[0, 7], [1, 10], [5, 10], [7, 11], [0, 1, 9], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4221 s_COVER_M8_4224

theorem s_COVER_M8_4226 : FcLB (evalCNF [[0, 7], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4225

theorem s_COVER_M8_4227 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 0 false = [[1], [7], [2, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 0 true = [[1, 2], [2, 11], [7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 11], [7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 1 false = [[0], [2], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 1 true = [[0, 7], [2, 11], [7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 11], [7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 2 false = [[1], [11], [0, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 2 true = [[0, 1], [0, 7], [7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 false = [[0], [11], [1, 2]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [1, 2]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 true = [[0, 1], [1, 2], [2, 11]] := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 false = [[2], [7], [0, 1]] := rfl
  have hn0_11 : isNormCNF [[2], [7], [0, 1]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 true = [[0, 1], [0, 7], [1, 2]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [1, 2]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1355 rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1349)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1354 rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1356 rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1357 rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1355 rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1349)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1356 rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1355 rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1349)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1356 rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1357 rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1356 rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1350)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_4228 : FcLB (evalCNF [[0, 7], [1, 2], [2, 11], [7, 11], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4227

theorem s_COVER_M8_4229 : FcLB (evalCNF [[0, 7], [1, 2], [7, 11], [0, 1, 9], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4228

theorem s_COVER_M8_4230 : FcLB (evalCNF [[0, 7], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4229

theorem s_COVER_M8_4231 : FcLB (evalCNF [[0, 7], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4230

theorem s_COVER_M8_4232 : FcLB (evalCNF [[3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4190

theorem s_COVER_M8_4233 : FcLB (evalCNF [[0, 7], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4232

theorem s_COVER_M8_4234 : FcLB (evalCNF [[10], [0, 7], [0, 9], [3, 4], [4, 9], [7, 11], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4213

theorem s_COVER_M8_4235 : FcLB (evalCNF [[2], [3, 4]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1410

theorem s_COVER_M8_4236 : FcLB (evalCNF [[2, 10], [3, 4]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4235

theorem s_COVER_M8_4237 : FcLB (evalCNF [[11], [2, 10], [3, 4]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4236

theorem s_COVER_M8_4238 : FcLB (evalCNF [[2, 10], [3, 4], [7, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1273 s_COVER_M8_3348 s_COVER_M8_1275 s_COVER_M8_4237 s_COVER_M8_1278

theorem s_COVER_M8_4239 : FcLB (evalCNF [[0], [2, 10], [3, 4], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4238

theorem s_COVER_M8_4240 : FcLB (evalCNF [[0, 7], [2, 10], [3, 4], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4238

theorem s_COVER_M8_4241 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [3, 4], [7, 11], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4239 s_COVER_M8_4240

theorem s_COVER_M8_4242 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [3, 4], [5, 10], [7, 11], [2, 3, 11], [4, 5, 9]]) 12 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4234 s_COVER_M8_4241

theorem s_COVER_M8_4243 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 0 false = [[1], [7], [2, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 0 true = [[1, 2], [2, 11], [7, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 1 false = [[0], [2], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 1 true = [[0, 7], [2, 11], [7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 11], [7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 2 false = [[1], [11], [0, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 2 true = [[0, 1], [0, 7], [7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 false = [[0], [11], [1, 2]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [1, 2]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 true = [[0, 1], [1, 2], [2, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 false = [[2], [7], [0, 1]] := rfl
  have hn0_11 : isNormCNF [[2], [7], [0, 1]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 true = [[0, 1], [0, 7], [1, 2]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [1, 2]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2092 rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1352)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2092 rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1352)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2092 rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1352)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2092 rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1352)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2337 rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2334)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2089 rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2336 rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2337 rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2334)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2337 rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2334)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2089 rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2088)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_4244 : FcLB (evalCNF [[0, 1], [0, 7], [2, 11], [7, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4243

theorem s_COVER_M8_4245 : FcLB (evalCNF [[0, 7], [2, 11], [7, 11], [0, 1, 9], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4244

theorem s_COVER_M8_4246 : FcLB (evalCNF [[0, 7], [2, 11], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4245

theorem s_COVER_M8_4247 : FcLB (evalCNF [[4], [0, 7], [2, 11], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4246

theorem s_COVER_M8_4248 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]]) 7 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 false = [[3], [10], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 true = [[3, 4], [4, 5], [5, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 false = [[2], [4], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 true = [[2, 10], [4, 5], [5, 10]] := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 false = [[3], [5], [2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 true = [[2, 3], [2, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [2, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 false = [[4], [10], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 true = [[2, 3], [2, 10], [3, 4]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [2, 10], [3, 4]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 false = [[2], [5], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 true = [[2, 3], [3, 4], [4, 5]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 4], [4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4172 rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3033)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4173 rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2460 rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2461 rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4172 rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3033)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4172 rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3033)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4172 rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3033)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4173 rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3714)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2461 rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2461 rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_4249 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5], [5, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4248

end FcKernel.Certs
