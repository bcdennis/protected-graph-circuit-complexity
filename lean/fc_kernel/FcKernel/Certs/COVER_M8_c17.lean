import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c3
import FcKernel.Certs.COVER_M8_c5
import FcKernel.Certs.COVER_M8_c6
import FcKernel.Certs.COVER_M8_c7
import FcKernel.Certs.COVER_M8_c8
import FcKernel.Certs.COVER_M8_c9
import FcKernel.Certs.COVER_M8_c10
import FcKernel.Certs.COVER_M8_c11
import FcKernel.Certs.COVER_M8_c12
import FcKernel.Certs.COVER_M8_c14
import FcKernel.Certs.COVER_M8_c15
import FcKernel.Certs.COVER_M8_c16

namespace FcKernel.Certs

theorem s_COVER_M8_4250 : FcLB (evalCNF [[2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4249

theorem s_COVER_M8_4251 : FcLB (evalCNF [[2, 3], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2990 s_COVER_M8_4250

theorem s_COVER_M8_4252 : FcLB (evalCNF [[7], [2, 3], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4251

theorem s_COVER_M8_4253 : FcLB (evalCNF [[4], [0, 7], [2, 11], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4246

theorem s_COVER_M8_4254 : FcLB (evalCNF [[4], [1, 9], [1, 10], [5, 10]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4218

theorem s_COVER_M8_4255 : FcLB (evalCNF [[1, 9], [1, 10], [3, 4], [5, 10], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4254 s_COVER_M8_2412

theorem s_COVER_M8_4256 : FcLB (evalCNF [[1, 9], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4255 s_COVER_M8_2989

theorem s_COVER_M8_4257 : FcLB (evalCNF [[1, 9], [3, 4], [5, 10], [1, 2, 10], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2846 s_COVER_M8_4256

theorem s_COVER_M8_4258 : FcLB (evalCNF [[7], [1, 9], [3, 4], [5, 10], [1, 2, 10], [2, 3, 11], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4257

theorem s_COVER_M8_4259 : FcLB (evalCNF [[5], [0, 1], [0, 7], [1, 10], [7, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3947

theorem s_COVER_M8_4260 : FcLB (evalCNF [[3], [5], [0, 1], [0, 7], [1, 10], [7, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4259

theorem s_COVER_M8_4261 : FcLB (evalCNF [[1], [3, 4], [3, 11], [4, 5], [5, 10]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3738

theorem s_COVER_M8_4262 : FcLB (evalCNF [[1], [7], [3, 4], [3, 11], [4, 5], [5, 10]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4261

theorem s_COVER_M8_4263 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]]) 11 :=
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
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 7, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4262 rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3762)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4262 rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3762)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4260 rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3767)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4262 rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3762)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4262 rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3762)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3762) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3815 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4260 rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3767)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3813 rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3979)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3984 rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4260 rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3767)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3815 rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3971)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3984 rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3971) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4260 rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3767)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4260 rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3767)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4260 rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3767)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4260 rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3767) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3767)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3785 rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3964)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3964) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3984 rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3974)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3968) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4129 rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3974) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3982)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4264 : FcLB (evalCNF [[0, 7], [1, 10], [3, 4], [3, 11], [5, 10], [7, 11], [0, 1, 9], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4263

theorem s_COVER_M8_4265 : FcLB (evalCNF [[0, 9], [3, 4], [3, 11], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4266 : FcLB (evalCNF [[0, 7], [0, 9], [3, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4267 : FcLB (evalCNF [[3, 4], [4, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4268 : FcLB (evalCNF [[11], [3, 4], [4, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4267

theorem s_COVER_M8_4269 : FcLB (evalCNF [[0], [11], [3, 4], [4, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4268

theorem s_COVER_M8_4270 : FcLB (evalCNF [[0, 7], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4271 : FcLB (evalCNF [[9], [0, 7], [7, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4270

theorem s_COVER_M8_4272 : FcLB (evalCNF [[3], [9], [0, 7], [7, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4271

theorem s_COVER_M8_4273 : FcLB (evalCNF [[0, 9], [4, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4274 : FcLB (evalCNF [[7], [0, 9], [4, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4273

theorem s_COVER_M8_4275 : FcLB (evalCNF [[3], [7], [0, 9], [4, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4274

theorem s_COVER_M8_4276 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]]) 8 :=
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
  cnf_first_gate (vs := [0, 3, 4, 7, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4199 rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4195)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4272 rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4266)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4269 rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4211 rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4275 rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4272 rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4266)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4269 rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4211 rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4199 rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4195)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4269 rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4272 rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4266)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4272 rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4266) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4266)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4269 rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4269 rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4265) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4265)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4211 rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3743)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4277 : FcLB (evalCNF [[0, 7], [3, 4], [3, 11], [4, 9], [7, 11], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4276

theorem s_COVER_M8_4278 : FcLB (evalCNF [[0, 7], [3, 4], [4, 9], [7, 11], [0, 1, 9], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4277

theorem s_COVER_M8_4279 : FcLB (evalCNF [[10], [0, 7], [3, 4], [4, 9], [7, 11], [0, 1, 9], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4278

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4280 : FcLB (evalCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]]) 14 :=
  have hn : isNormCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 0 false = [[7], [1, 9], [3, 4], [5, 10], [1, 2, 10], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 9], [3, 4], [5, 10], [1, 2, 10], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 0 true = [[3, 4], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[3, 4], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 1 false = [[0, 7], [0, 9], [2, 10], [3, 4], [5, 10], [7, 11], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [0, 9], [2, 10], [3, 4], [5, 10], [7, 11], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 1 true = [[0, 7], [3, 4], [5, 10], [7, 11], [2, 3, 11], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [3, 4], [5, 10], [7, 11], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 2 false = [[0, 7], [1, 10], [3, 4], [3, 11], [5, 10], [7, 11], [0, 1, 9], [4, 5, 9]] := rfl
  have hr1_2 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 2 true = [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [4, 5, 9]] := rfl
  have hr0_3 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 3 false = [[4], [0, 7], [2, 11], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_3 : isNormCNF [[4], [0, 7], [2, 11], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 3 true = [[0, 7], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 4 false = [[3], [0, 7], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [0, 7], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 4 true = [[0, 7], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 5 false = [[10], [0, 7], [3, 4], [4, 9], [7, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[10], [0, 7], [3, 4], [4, 9], [7, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 5 true = [[0, 7], [3, 4], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [3, 4], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 7 false = [[0], [11], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 7 true = [[3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 9 false = [[0, 1], [0, 7], [3, 4], [4, 5], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [0, 7], [3, 4], [4, 5], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 9 true = [[0, 7], [3, 4], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [3, 4], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 10 false = [[5], [0, 7], [1, 2], [3, 4], [7, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn0_10 : isNormCNF [[5], [0, 7], [1, 2], [3, 4], [7, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 10 true = [[0, 7], [3, 4], [7, 11], [0, 1, 9], [2, 3, 11], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [3, 4], [7, 11], [0, 1, 9], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 11 false = [[7], [2, 3], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [2, 3], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9]] 11 true = [[0, 7], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4258) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4187) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4187)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4226) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4226)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_216) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4231) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_216) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4231)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4217) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4258) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4192) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4178) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4192)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3986) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4258) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3986) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2185) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4215) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2185) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4215)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4187) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4247) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_216) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4231)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4217) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km3 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4192)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3986) (fg_km3 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4242) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2185) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4215)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4187) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4187) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4187) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4187) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4187) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4187) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4264) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4187) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4187)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4226) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4226)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4217) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4226) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4226) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4253) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4226) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4226)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4217) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_216) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4192) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4231) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4192)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3986) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_216) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3986) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4231)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2185) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4215) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2185) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4215)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4217) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4217) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4217) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4279) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4217) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4217)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3986) (fg_km4 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3986) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3986) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4192)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2185) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4215) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2185) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4215)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3986) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3986) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2185) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4215)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4252) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4233)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4281 : FcLB (evalCNF [[0, 7], [0, 9], [4, 9], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4282 : FcLB (evalCNF [[3, 4], [3, 11], [4, 9], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4283 : FcLB (evalCNF [[3, 11], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4284 : FcLB (evalCNF [[0], [3, 11], [7, 11]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4283

theorem s_COVER_M8_4285 : FcLB (evalCNF [[0], [4], [3, 11], [7, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4284

theorem s_COVER_M8_4286 : FcLB (evalCNF [[0, 7], [0, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4287 : FcLB (evalCNF [[11], [0, 7], [0, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4286

theorem s_COVER_M8_4288 : FcLB (evalCNF [[4], [11], [0, 7], [0, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4287

theorem s_COVER_M8_4289 : FcLB (evalCNF [[3, 4], [3, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4290 : FcLB (evalCNF [[9], [3, 4], [3, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4289

theorem s_COVER_M8_4291 : FcLB (evalCNF [[7], [9], [3, 4], [3, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4290

theorem s_COVER_M8_4292 : FcLB (evalCNF [[0, 9], [4, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_4293 : FcLB (evalCNF [[3], [0, 9], [4, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4292

theorem s_COVER_M8_4294 : FcLB (evalCNF [[3], [7], [0, 9], [4, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4293

theorem s_COVER_M8_4295 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]]) 8 :=
  have hn : isNormCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 0 false = [[7], [9], [3, 4], [3, 11]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [3, 4], [3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 0 true = [[3, 4], [3, 11], [4, 9], [7, 11]] := rfl
  have hn1_0 : isNormCNF [[3, 4], [3, 11], [4, 9], [7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 3 false = [[4], [11], [0, 7], [0, 9]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [0, 7], [0, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 3 true = [[0, 7], [0, 9], [4, 9], [7, 11]] := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 4 false = [[3], [9], [0, 7], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 4 true = [[0, 7], [0, 9], [3, 11], [7, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [0, 9], [3, 11], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 7 false = [[0], [11], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 7 true = [[0, 9], [3, 4], [3, 11], [4, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [3, 4], [3, 11], [4, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 9 false = [[0], [4], [3, 11], [7, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [3, 11], [7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 9 true = [[0, 7], [3, 4], [3, 11], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [3, 4], [3, 11], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 11 false = [[3], [7], [0, 9], [4, 9]] := rfl
  have hn0_11 : isNormCNF [[3], [7], [0, 9], [4, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 11 true = [[0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 7, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4288 rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4281)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4291 rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4282)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4291 rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4282)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4291 rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4282)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4291 rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4282) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4282)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4288 rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4281)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4288 rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4281)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4288 rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4281)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4288 rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4281) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4281)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4285 rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4294 rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4285 rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3977)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4285 rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2883) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3977) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3977)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4296 : FcLB (evalCNF [[0, 9], [3, 11], [4, 9], [7, 11], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4295

theorem s_COVER_M8_4297 : FcLB (evalCNF [[0, 9], [4, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4296

theorem s_COVER_M8_4298 : FcLB (evalCNF [[0, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1260

theorem s_COVER_M8_4299 : FcLB (evalCNF [[0, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4297 s_COVER_M8_4298

theorem s_COVER_M8_4300 : FcLB (evalCNF [[7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4299

theorem s_COVER_M8_4301 : FcLB (evalCNF [[1, 9], [5, 10], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4257

theorem s_COVER_M8_4302 : FcLB (evalCNF [[5, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4301

theorem s_COVER_M8_4303 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4188 s_COVER_M8_2432

theorem s_COVER_M8_4304 : FcLB (evalCNF [[1, 9], [4, 8], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4305 : FcLB (evalCNF [[1, 9], [4, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2005

theorem s_COVER_M8_4306 : FcLB (evalCNF [[5], [1, 9], [4, 8]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4305

theorem s_COVER_M8_4307 : FcLB (evalCNF [[1, 9], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4304 s_COVER_M8_2413 s_COVER_M8_4306 s_COVER_M8_2924 s_COVER_M8_2925

theorem s_COVER_M8_4308 : FcLB (evalCNF [[1, 9], [4, 8], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4303 s_COVER_M8_4307

theorem s_COVER_M8_4309 : FcLB (evalCNF [[4, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4308

theorem s_COVER_M8_4310 : FcLB (evalCNF [[4, 8], [5, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9]]) 12 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3616 s_COVER_M8_4309

theorem s_COVER_M8_4311 : FcLB (evalCNF [[5, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4310

theorem s_COVER_M8_4312 : FcLB (evalCNF [[5, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3792

theorem s_COVER_M8_4313 : FcLB (evalCNF [[2, 11], [5, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4314 : FcLB (evalCNF [[2, 11], [5, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3730

theorem s_COVER_M8_4315 : FcLB (evalCNF [[1], [2, 11], [5, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4314

theorem s_COVER_M8_4316 : FcLB (evalCNF [[1, 9], [2, 11], [5, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4313 s_COVER_M8_2439 s_COVER_M8_4315 s_COVER_M8_2445 s_COVER_M8_2447

theorem s_COVER_M8_4317 : FcLB (evalCNF [[7], [1, 9], [2, 11], [5, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4316

theorem s_COVER_M8_4318 : FcLB (evalCNF [[1, 9], [2, 11], [5, 10], [7, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4316

theorem s_COVER_M8_4319 : FcLB (evalCNF [[1, 9], [2, 11], [5, 10], [7, 8], [7, 11], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4317 s_COVER_M8_4318

theorem s_COVER_M8_4320 : FcLB (evalCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4319

theorem s_COVER_M8_4321 : FcLB (evalCNF [[1, 9], [5, 10], [1, 2, 10], [2, 3, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2993

theorem s_COVER_M8_4322 : FcLB (evalCNF [[1, 9], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4321

theorem s_COVER_M8_4323 : FcLB (evalCNF [[7], [1, 9], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4307

theorem s_COVER_M8_4324 : FcLB (evalCNF [[1, 9], [4, 8], [5, 10], [7, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4307

theorem s_COVER_M8_4325 : FcLB (evalCNF [[1, 9], [4, 8], [5, 10], [7, 8], [7, 11], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4323 s_COVER_M8_4324

theorem s_COVER_M8_4326 : FcLB (evalCNF [[1, 9], [5, 10], [7, 8], [7, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4325

theorem s_COVER_M8_4327 : FcLB (evalCNF [[1, 9], [5, 10], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4256

theorem s_COVER_M8_4328 : FcLB (evalCNF [[1, 9], [5, 10], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4327

theorem s_COVER_M8_4329 : FcLB (evalCNF [[10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2016

theorem s_COVER_M8_4330 : FcLB (evalCNF [[2, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2019

theorem s_COVER_M8_4331 : FcLB (evalCNF [[2, 10], [5, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4329 s_COVER_M8_4330

theorem s_COVER_M8_4332 : FcLB (evalCNF [[5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4331

theorem s_COVER_M8_4333 : FcLB (evalCNF [[1, 9], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2021

theorem s_COVER_M8_4334 : FcLB (evalCNF [[9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2019

theorem s_COVER_M8_4335 : FcLB (evalCNF [[4, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2016

theorem s_COVER_M8_4336 : FcLB (evalCNF [[1, 9], [4, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4334 s_COVER_M8_4335

theorem s_COVER_M8_4337 : FcLB (evalCNF [[1, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4336

theorem s_COVER_M8_4338 : FcLB (evalCNF [[9], [2, 10], [5, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4331

theorem s_COVER_M8_4339 : FcLB (evalCNF [[1, 9], [2, 11], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_231 s_COVER_M8_4316

theorem s_COVER_M8_4340 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [5, 10], [1, 2, 10], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4339

theorem s_COVER_M8_4341 : FcLB (evalCNF [[4, 8], [7, 8], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4342 : FcLB (evalCNF [[5], [4, 8], [7, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4341

theorem s_COVER_M8_4343 : FcLB (evalCNF [[4, 5], [4, 8], [7, 8], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4344 : FcLB (evalCNF [[4, 5], [4, 8], [5, 10], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4342 s_COVER_M8_4343

theorem s_COVER_M8_4345 : FcLB (evalCNF [[4, 8], [5, 10], [7, 8], [7, 11], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4344

theorem s_COVER_M8_4346 : FcLB (evalCNF [[2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4345

theorem s_COVER_M8_4347 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4254 s_COVER_M8_2412

theorem s_COVER_M8_4348 : FcLB (evalCNF [[4, 8], [5, 10], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4349 : FcLB (evalCNF [[4, 8], [5, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1614

theorem s_COVER_M8_4350 : FcLB (evalCNF [[9], [4, 8], [5, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4349

theorem s_COVER_M8_4351 : FcLB (evalCNF [[1, 9], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4348 s_COVER_M8_2823 s_COVER_M8_4350 s_COVER_M8_2987 s_COVER_M8_2988

theorem s_COVER_M8_4352 : FcLB (evalCNF [[1, 9], [4, 8], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4347 s_COVER_M8_4351

theorem s_COVER_M8_4353 : FcLB (evalCNF [[1, 9], [4, 8], [5, 10], [7, 8], [1, 2, 10], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4352

theorem s_COVER_M8_4354 : FcLB (evalCNF [[1, 9], [2, 11], [5, 10], [7, 11], [1, 2, 10], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4339

theorem s_COVER_M8_4355 : FcLB (evalCNF [[2, 11], [7, 8], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4356 : FcLB (evalCNF [[10], [2, 11], [7, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4355

theorem s_COVER_M8_4357 : FcLB (evalCNF [[2, 10], [2, 11], [7, 8], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4358 : FcLB (evalCNF [[2, 10], [2, 11], [5, 10], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4356 s_COVER_M8_4357

theorem s_COVER_M8_4359 : FcLB (evalCNF [[2, 11], [5, 10], [7, 8], [7, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4358

theorem s_COVER_M8_4360 : FcLB (evalCNF [[2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4359

theorem s_COVER_M8_4361 : FcLB (evalCNF [[7], [1, 9], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4351

theorem s_COVER_M8_4362 : FcLB (evalCNF [[1, 9], [4, 8], [5, 10], [7, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4351

theorem s_COVER_M8_4363 : FcLB (evalCNF [[1, 9], [4, 8], [5, 10], [7, 8], [7, 11], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4361 s_COVER_M8_4362

theorem s_COVER_M8_4364 : FcLB (evalCNF [[1], [2, 11], [7, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4355

theorem s_COVER_M8_4365 : FcLB (evalCNF [[1, 2], [2, 11], [7, 8], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4366 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4364 s_COVER_M8_4365

theorem s_COVER_M8_4367 : FcLB (evalCNF [[1, 9], [2, 11], [7, 8], [7, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4366

theorem s_COVER_M8_4368 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [7, 8], [7, 11], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4367

theorem s_COVER_M8_4369 : FcLB (evalCNF [[2, 11], [7, 8], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4370 : FcLB (evalCNF [[4], [2, 11], [7, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4369

theorem s_COVER_M8_4371 : FcLB (evalCNF [[2, 11], [4, 8], [7, 8], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4372 : FcLB (evalCNF [[2, 11], [4, 5], [4, 8], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4370 s_COVER_M8_4371

theorem s_COVER_M8_4373 : FcLB (evalCNF [[2, 11], [4, 5], [4, 8], [5, 10], [7, 8], [7, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4372

theorem s_COVER_M8_4374 : FcLB (evalCNF [[1], [2, 11], [4, 5], [4, 8], [5, 10], [7, 8], [7, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4373

theorem s_COVER_M8_4375 : FcLB (evalCNF [[4, 8], [5, 10], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4376 : FcLB (evalCNF [[4, 8], [5, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2422

theorem s_COVER_M8_4377 : FcLB (evalCNF [[9], [4, 8], [5, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4376

theorem s_COVER_M8_4378 : FcLB (evalCNF [[1, 9], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1999 s_COVER_M8_4375 s_COVER_M8_2001 s_COVER_M8_4377 s_COVER_M8_2006

theorem s_COVER_M8_4379 : FcLB (evalCNF [[2], [1, 9], [4, 8], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4378

theorem s_COVER_M8_4380 : FcLB (evalCNF [[2], [7], [1, 9], [4, 8], [5, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4379

theorem s_COVER_M8_4381 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [5, 10], [7, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4303

theorem s_COVER_M8_4382 : FcLB (evalCNF [[11], [1, 9], [1, 10], [4, 8], [5, 10], [7, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4381

theorem s_COVER_M8_4383 : FcLB (evalCNF [[4, 8], [7, 8], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4384 : FcLB (evalCNF [[2], [4, 8], [7, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4383

theorem s_COVER_M8_4385 : FcLB (evalCNF [[2, 11], [4, 8], [7, 8], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4386 : FcLB (evalCNF [[2, 10], [2, 11], [4, 8], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4384 s_COVER_M8_4385

theorem s_COVER_M8_4387 : FcLB (evalCNF [[2, 10], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4386

theorem s_COVER_M8_4388 : FcLB (evalCNF [[9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4387

theorem s_COVER_M8_4389 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4370 s_COVER_M8_4371

theorem s_COVER_M8_4390 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4389

theorem s_COVER_M8_4391 : FcLB (evalCNF [[10], [1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [7, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4390

theorem s_COVER_M8_4392 : FcLB (evalCNF [[1, 9], [2, 11], [5, 9], [5, 10], [1, 2, 10]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2991 s_COVER_M8_5

theorem s_COVER_M8_4393 : FcLB (evalCNF [[1, 9], [2, 11], [5, 9], [5, 10], [7, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4392

theorem s_COVER_M8_4394 : FcLB (evalCNF [[8], [1, 9], [2, 11], [5, 9], [5, 10], [7, 11], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4393

theorem s_COVER_M8_4395 : FcLB (evalCNF [[1, 9], [2, 11], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4396 : FcLB (evalCNF [[1, 9], [2, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2091

theorem s_COVER_M8_4397 : FcLB (evalCNF [[10], [1, 9], [2, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4396

theorem s_COVER_M8_4398 : FcLB (evalCNF [[1, 9], [2, 11], [5, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4395 s_COVER_M8_2837 s_COVER_M8_4397 s_COVER_M8_2842 s_COVER_M8_2843

theorem s_COVER_M8_4399 : FcLB (evalCNF [[4], [1, 9], [2, 11], [5, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4398

theorem s_COVER_M8_4400 : FcLB (evalCNF [[4], [7], [1, 9], [2, 11], [5, 10], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4399

theorem s_COVER_M8_4401 : FcLB (evalCNF [[11], [1, 9], [5, 10], [1, 2, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2977

theorem s_COVER_M8_4402 : FcLB (evalCNF [[8], [11], [1, 9], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4401

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4403 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]]) 12 :=
  have hn : isNormCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 1 false = [[9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 10], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 1 true = [[2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 2 false = [[11], [1, 9], [1, 10], [4, 8], [5, 10], [7, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[11], [1, 9], [1, 10], [4, 8], [5, 10], [7, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 2 true = [[1, 9], [4, 8], [5, 10], [7, 8], [7, 11], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [4, 8], [5, 10], [7, 8], [7, 11], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 4 false = [[8], [1, 9], [2, 11], [5, 9], [5, 10], [7, 11], [1, 2, 10]] := rfl
  have hn0_4 : isNormCNF [[8], [1, 9], [2, 11], [5, 9], [5, 10], [7, 11], [1, 2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 4 true = [[1, 9], [2, 11], [5, 10], [7, 8], [7, 11], [1, 2, 10]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [2, 11], [5, 10], [7, 8], [7, 11], [1, 2, 10]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 5 false = [[10], [1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [7, 11]] := rfl
  have hn0_5 : isNormCNF [[10], [1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 5 true = [[1, 9], [2, 11], [4, 8], [7, 8], [7, 11], [1, 2, 10]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 11], [4, 8], [7, 8], [7, 11], [1, 2, 10]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 7 false = [[8], [11], [1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[8], [11], [1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 7 true = [[1, 9], [2, 11], [4, 8], [5, 10], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [2, 11], [4, 8], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 8 false = [[4], [7], [1, 9], [2, 11], [5, 10], [1, 2, 10]] := rfl
  have hn0_8 : isNormCNF [[4], [7], [1, 9], [2, 11], [5, 10], [1, 2, 10]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 8 true = [[1, 9], [2, 11], [5, 10], [7, 11], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [2, 11], [5, 10], [7, 11], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 9 false = [[1], [2, 11], [4, 5], [4, 8], [5, 10], [7, 8], [7, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [2, 11], [4, 5], [4, 8], [5, 10], [7, 8], [7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 9 true = [[2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10]] := rfl
  have hn1_9 : isNormCNF [[2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 10 false = [[5], [1, 2], [1, 9], [2, 11], [4, 8], [7, 8], [7, 11]] := rfl
  have hn0_10 : isNormCNF [[5], [1, 2], [1, 9], [2, 11], [4, 8], [7, 8], [7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 10 true = [[1, 9], [2, 11], [4, 8], [7, 8], [7, 11], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [2, 11], [4, 8], [7, 8], [7, 11], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 11 false = [[2], [7], [1, 9], [4, 8], [5, 10], [4, 5, 9]] := rfl
  have hr1_11 : restrictCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] 11 true = [[1, 9], [4, 8], [5, 10], [7, 8], [1, 2, 10], [4, 5, 9]] := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4363) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4388) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4388) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4346) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4388) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4388) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4346) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4346)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4340) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4340)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4400) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4354) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4400) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4354)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4360) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4374) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4360)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4388) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4388) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4346) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4346)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4363) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4363) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4363)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4340) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4363) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4363) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4382) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4363) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4363)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4394) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4394) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4319) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4319)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4340) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4340)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4400) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4354) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4400) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4354)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4374) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4360) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4374) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4360)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4394) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4394) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4319) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4319)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4340) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4340)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4400) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4354) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4400) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4354)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4374) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4360) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4374) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4360)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4391) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4391) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4368) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4368)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4340) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4340) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4402) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4340) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4340)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4374) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4360) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4374) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4360)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4400) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4400) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4354) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4354)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4374) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4374) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4360) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4360)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4380) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4353)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4404 : FcLB (evalCNF [[10], [1, 9], [4, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4336

theorem s_COVER_M8_4405 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [5, 10], [7, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4347

theorem s_COVER_M8_4406 : FcLB (evalCNF [[11], [1, 9], [1, 10], [4, 8], [5, 10], [7, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4405

theorem s_COVER_M8_4407 : FcLB (evalCNF [[1, 9], [1, 10], [3, 4], [3, 11], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4255

theorem s_COVER_M8_4408 : FcLB (evalCNF [[7], [1, 9], [1, 10], [3, 4], [3, 11], [5, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4407

theorem s_COVER_M8_4409 : FcLB (evalCNF [[1, 9], [1, 10], [5, 10], [7, 8], [7, 11], [4, 5, 9]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4410 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [5, 10], [7, 11], [4, 5, 9]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4411 : FcLB (evalCNF [[11], [1, 9], [1, 10], [5, 10], [4, 5, 9]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2432

theorem s_COVER_M8_4412 : FcLB (evalCNF [[1, 9], [1, 10], [5, 10], [7, 11], [4, 5, 9]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4411

theorem s_COVER_M8_4413 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [5, 10], [7, 8], [7, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4406 s_COVER_M8_4408 s_COVER_M8_4409 s_COVER_M8_4410 s_COVER_M8_4412

theorem s_COVER_M8_4414 : FcLB (evalCNF [[1, 2], [1, 9], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_958

theorem s_COVER_M8_4415 : FcLB (evalCNF [[5], [1, 2], [1, 9], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4414

theorem s_COVER_M8_4416 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4417 : FcLB (evalCNF [[3, 8], [5, 9], [5, 10], [7, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4418 : FcLB (evalCNF [[5], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_35

theorem s_COVER_M8_4419 : FcLB (evalCNF [[3, 8], [5, 9], [7, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4418

theorem s_COVER_M8_4420 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 1) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4415 s_COVER_M8_1283 s_COVER_M8_4416 s_COVER_M8_4417 s_COVER_M8_4419

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4421 : FcLB (evalCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 14 :=
  have hn : isNormCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 1 false = [[9], [2, 10], [5, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 10], [5, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 1 true = [[5, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[5, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 2 false = [[1, 9], [1, 10], [3, 11], [5, 10], [7, 8], [7, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[1, 9], [1, 10], [3, 11], [5, 10], [7, 8], [7, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 2 true = [[1, 9], [5, 10], [7, 8], [7, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [5, 10], [7, 8], [7, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 3 false = [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_3 : isNormCNF [[1, 9], [2, 11], [4, 8], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 3 true = [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 4 false = [[1, 9], [3, 8], [5, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hr1_4 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 4 true = [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hr0_5 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 5 false = [[10], [1, 9], [4, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[10], [1, 9], [4, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 5 true = [[1, 9], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 7 false = [[8], [11], [1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[8], [11], [1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 7 true = [[1, 9], [5, 10], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [5, 10], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 8 false = [[7], [1, 9], [3, 4], [5, 10], [1, 2, 10], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 9], [3, 4], [5, 10], [1, 2, 10], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 8 true = [[1, 9], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 9 false = [[1], [4, 5], [5, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [4, 5], [5, 10], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 9 true = [[5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 10 false = [[5], [1, 2], [1, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[5], [1, 2], [1, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 10 true = [[1, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 11 false = [[7], [1, 9], [2, 3], [5, 10], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [1, 9], [2, 3], [5, 10], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 11 true = [[1, 9], [5, 10], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 9], [5, 10], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4312) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4312) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4312)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4320) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4320)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4333) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4312) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4312) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4312) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4338) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4312) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4312)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4413) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4320) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4320)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4333) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4413) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4413) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4326) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4413) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4413) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4326) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3793) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4332) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3793) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4413) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4413) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4326) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4320) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4320)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4333) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4333)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km4 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4301) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4258) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4322)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3793) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4332) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3793) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4403) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2022) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4337)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4320) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4320) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4320) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4320) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4320) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4420) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4320) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4320)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4333) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4333) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4333) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4404) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4333) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4258) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4322) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4258) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4322)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3793) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4332) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3793) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4332)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2022) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4337) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2022) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4337)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3793) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4332) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3793) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4258) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4258) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4322) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4322)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3793) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3793) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4332) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4332)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4328)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4422 : FcLB (evalCNF [[7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_131

theorem s_COVER_M8_4423 : FcLB (evalCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_162

theorem s_COVER_M8_4424 : FcLB (evalCNF [[0, 9], [5, 10], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4425 : FcLB (evalCNF [[0, 9], [5, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_272

theorem s_COVER_M8_4426 : FcLB (evalCNF [[4], [0, 9], [5, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4425

theorem s_COVER_M8_4427 : FcLB (evalCNF [[5], [3, 4]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1729

theorem s_COVER_M8_4428 : FcLB (evalCNF [[3, 4], [5, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4427

theorem s_COVER_M8_4429 : FcLB (evalCNF [[9], [3, 4], [5, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4428

theorem s_COVER_M8_4430 : FcLB (evalCNF [[9], [5, 10]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2457

theorem s_COVER_M8_4431 : FcLB (evalCNF [[4], [9], [5, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4430

theorem s_COVER_M8_4432 : FcLB (evalCNF [[0, 9], [3, 4], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4424 s_COVER_M8_2983 s_COVER_M8_4426 s_COVER_M8_4429 s_COVER_M8_4431

theorem s_COVER_M8_4433 : FcLB (evalCNF [[7], [0, 9], [3, 4], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4432

theorem s_COVER_M8_4434 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4432

theorem s_COVER_M8_4435 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [5, 10], [7, 11], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4433 s_COVER_M8_4434

theorem s_COVER_M8_4436 : FcLB (evalCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4435

theorem s_COVER_M8_4437 : FcLB (evalCNF [[1, 9], [5, 10], [7, 8], [7, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4363

theorem s_COVER_M8_4438 : FcLB (evalCNF [[3, 4], [5, 10], [0, 1, 9], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2989

theorem s_COVER_M8_4439 : FcLB (evalCNF [[5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4438

theorem s_COVER_M8_4440 : FcLB (evalCNF [[0, 8], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1367

theorem s_COVER_M8_4441 : FcLB (evalCNF [[0, 8], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4440

theorem s_COVER_M8_4442 : FcLB (evalCNF [[11], [0, 8], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4441

theorem s_COVER_M8_4443 : FcLB (evalCNF [[0, 7], [0, 9], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4444 : FcLB (evalCNF [[5], [0, 7], [0, 9], [7, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4443

theorem s_COVER_M8_4445 : FcLB (evalCNF [[0, 7], [0, 9], [5, 9], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4446 : FcLB (evalCNF [[0, 7], [0, 9], [5, 9], [5, 10], [7, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4444 s_COVER_M8_4445

theorem s_COVER_M8_4447 : FcLB (evalCNF [[0, 7], [0, 9], [5, 10], [7, 11], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4446

theorem s_COVER_M8_4448 : FcLB (evalCNF [[0, 9], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4447

theorem s_COVER_M8_4449 : FcLB (evalCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4448

theorem s_COVER_M8_4450 : FcLB (evalCNF [[0, 8], [0, 9], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2319 s_COVER_M8_1532

theorem s_COVER_M8_4451 : FcLB (evalCNF [[0, 9], [5, 10], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4452 : FcLB (evalCNF [[0, 9], [5, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4430

theorem s_COVER_M8_4453 : FcLB (evalCNF [[4], [0, 9], [5, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4452

theorem s_COVER_M8_4454 : FcLB (evalCNF [[0, 9], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4451 s_COVER_M8_1524 s_COVER_M8_4453 s_COVER_M8_1529 s_COVER_M8_1530

theorem s_COVER_M8_4455 : FcLB (evalCNF [[0, 9], [4, 8], [5, 10], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4450 s_COVER_M8_4454

theorem s_COVER_M8_4456 : FcLB (evalCNF [[4, 8], [5, 10], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4455

theorem s_COVER_M8_4457 : FcLB (evalCNF [[5, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4456

theorem s_COVER_M8_4458 : FcLB (evalCNF [[4, 5], [4, 8], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4459 : FcLB (evalCNF [[7], [4, 5], [4, 8], [5, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4458

theorem s_COVER_M8_4460 : FcLB (evalCNF [[4, 5], [4, 8], [5, 10], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_4461 : FcLB (evalCNF [[4, 5], [4, 8], [5, 10], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4459 s_COVER_M8_4460

theorem s_COVER_M8_4462 : FcLB (evalCNF [[4, 5], [4, 8], [5, 10], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4461

theorem s_COVER_M8_4463 : FcLB (evalCNF [[4, 8], [5, 10], [7, 11], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4462

theorem s_COVER_M8_4464 : FcLB (evalCNF [[5, 10], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4463

theorem s_COVER_M8_4465 : FcLB (evalCNF [[0, 9], [4, 8], [4, 9], [7, 11], [0, 7, 8]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3057 s_COVER_M8_1497

theorem s_COVER_M8_4466 : FcLB (evalCNF [[0, 9], [7, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_86

theorem s_COVER_M8_4467 : FcLB (evalCNF [[8], [0, 9], [7, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4466

theorem s_COVER_M8_4468 : FcLB (evalCNF [[0, 9], [4, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_175 s_COVER_M8_1591 s_COVER_M8_4467 s_COVER_M8_2387 s_COVER_M8_2388

theorem s_COVER_M8_4469 : FcLB (evalCNF [[0, 9], [4, 8], [7, 11], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4465 s_COVER_M8_4468

theorem s_COVER_M8_4470 : FcLB (evalCNF [[4, 8], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4469

theorem s_COVER_M8_4471 : FcLB (evalCNF [[7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4470

theorem s_COVER_M8_4472 : FcLB (evalCNF [[4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1622

theorem s_COVER_M8_4473 : FcLB (evalCNF [[4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4472

theorem s_COVER_M8_4474 : FcLB (evalCNF [[10], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4473

theorem s_COVER_M8_4475 : FcLB (evalCNF [[4, 8], [7, 11], [0, 1, 9], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4051

theorem s_COVER_M8_4476 : FcLB (evalCNF [[7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4475

theorem s_COVER_M8_4477 : FcLB (evalCNF [[5], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4476

theorem s_COVER_M8_4478 : FcLB (evalCNF [[4, 8], [5, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2295

theorem s_COVER_M8_4479 : FcLB (evalCNF [[9], [4, 8], [5, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4478

theorem s_COVER_M8_4480 : FcLB (evalCNF [[0, 9], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4424 s_COVER_M8_4348 s_COVER_M8_4426 s_COVER_M8_4479 s_COVER_M8_4431

theorem s_COVER_M8_4481 : FcLB (evalCNF [[0, 9], [5, 10], [3, 4, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4480

theorem s_COVER_M8_4482 : FcLB (evalCNF [[5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4481

theorem s_COVER_M8_4483 : FcLB (evalCNF [[7], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4482

theorem s_COVER_M8_4484 : FcLB (evalCNF [[4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4470

theorem s_COVER_M8_4485 : FcLB (evalCNF [[0, 8], [0, 9], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2391 s_COVER_M8_1617

theorem s_COVER_M8_4486 : FcLB (evalCNF [[4, 8], [5, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2458

theorem s_COVER_M8_4487 : FcLB (evalCNF [[9], [4, 8], [5, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4486

theorem s_COVER_M8_4488 : FcLB (evalCNF [[0, 9], [4, 8], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4375 s_COVER_M8_1607 s_COVER_M8_4487 s_COVER_M8_1613 s_COVER_M8_1615

theorem s_COVER_M8_4489 : FcLB (evalCNF [[0, 9], [4, 8], [5, 10], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4485 s_COVER_M8_4488

theorem s_COVER_M8_4490 : FcLB (evalCNF [[0, 9], [5, 10], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4489

theorem s_COVER_M8_4491 : FcLB (evalCNF [[0, 9], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4490

theorem s_COVER_M8_4492 : FcLB (evalCNF [[0, 9], [7, 11], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_150

theorem s_COVER_M8_4493 : FcLB (evalCNF [[7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4492

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_4494 : FcLB (evalCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 13 :=
  have hn : isNormCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 0 false = [[1, 9], [5, 10], [7, 8], [7, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [5, 10], [7, 8], [7, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_0 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 0 true = [[5, 10], [7, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[5, 10], [7, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 1 false = [[0, 9], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_1 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 1 true = [[5, 10], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[5, 10], [7, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 3 false = [[4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_3 : isNormCNF [[4, 8], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_3 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 3 true = [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 4 false = [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_4 : isNormCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_4 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 4 true = [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 5 false = [[10], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[10], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 5 true = [[7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 7 false = [[11], [0, 8], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 8], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 7 true = [[5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 8 false = [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [4, 5, 9]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [3, 4], [5, 10], [7, 11], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 8 true = [[5, 10], [7, 11], [0, 1, 9], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[5, 10], [7, 11], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 9 false = [[0, 1], [4, 5], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [4, 5], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_9 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 9 true = [[5, 10], [7, 11], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[5, 10], [7, 11], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr0_10 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 10 false = [[5], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[5], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 10 true = [[7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 11 false = [[7], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 11 true = [[5, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4464) (fg_km2_d1 hn hr0_1 rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4449) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4437) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4474) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4437) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4474) (fg_km3 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4442) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4437) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4442) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4437) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4437) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4477) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4471) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4477) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4471)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4449) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4464) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4464) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4464)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4464)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_COVER_M8_4491) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4477) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4471) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4477) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4471)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4449) (fg_km4 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4449) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4449)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4449) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4449)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4449) (fg_km4 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4449) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4449)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4484) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4449) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4474) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4442) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km4 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4423) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4477) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4471)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4442) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4474) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4442) (fg_km6 hn hn1_5 hr1_5 hr1_7 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4439 rfl (le_of_ble rfl) s_COVER_M8_4442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4474) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km4 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4474) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4477) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4471) (fg_km5 hn hn0_10 hr1_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4493 rfl (le_of_ble rfl) s_COVER_M8_4474) (fg_km2_d1 hn hr1_10 rfl (le_of_ble rfl) s_COVER_M8_4471)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4442) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4436)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4442) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4477) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4471) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4477) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4471)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457) (fg_km5 hn hn0_11 hr1_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4439 rfl (le_of_ble rfl) s_COVER_M8_4442) (fg_km2_d1 hn hr1_11 rfl (le_of_ble rfl) s_COVER_M8_4457)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4436) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4477) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4471)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3695) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4477) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4471)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4483) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4457)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_4495 : FcLB (evalCNF [[2, 11], [4, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4309

theorem s_COVER_M8_4496 : FcLB (evalCNF [[0, 1], [2, 11], [7, 11], [0, 7, 8], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3683

theorem s_COVER_M8_4497 : FcLB (evalCNF [[2, 11], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4496

theorem s_COVER_M8_4498 : FcLB (evalCNF [[2, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4497

theorem s_COVER_M8_4499 : FcLB (evalCNF [[1, 9], [2, 11], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4392 s_COVER_M8_4398

end FcKernel.Certs
