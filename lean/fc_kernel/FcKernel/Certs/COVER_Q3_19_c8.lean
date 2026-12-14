import FcKernel.DagDescent
import FcKernel.Certs.COVER_Q3_19_c0
import FcKernel.Certs.COVER_Q3_19_c1
import FcKernel.Certs.COVER_Q3_19_c2
import FcKernel.Certs.COVER_Q3_19_c3
import FcKernel.Certs.COVER_Q3_19_c4
import FcKernel.Certs.COVER_Q3_19_c5
import FcKernel.Certs.COVER_Q3_19_c6
import FcKernel.Certs.COVER_Q3_19_c7

namespace FcKernel.Certs

theorem s_COVER_Q3_19_2000 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [7, 10], [1, 5, 6], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1854

theorem s_COVER_Q3_19_2001 : FcLB (evalCNF [[0, 1], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2000

theorem s_COVER_Q3_19_2002 : FcLB (evalCNF [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1716

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_2003 : FcLB (evalCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 14 :=
  have hn : isNormCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 0 false = [[1], [3, 4], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 0 true = [[6, 9], [7, 10], [8, 9], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 1 false = [[0], [5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 1 true = [[6, 9], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_1 : isNormCNF [[6, 9], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 3 false = [[0, 1], [0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 3 true = [[0, 1], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 4 false = [[0, 1], [0, 3], [6, 9], [7, 10], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 3], [6, 9], [7, 10], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 4 true = [[0, 1], [6, 9], [7, 10], [8, 9], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [6, 9], [7, 10], [8, 9], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 5 false = [[0, 1], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 5 true = [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 6 false = [[9], [0, 1], [1, 5], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[9], [0, 1], [1, 5], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 6 true = [[0, 1], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 7 false = [[10], [0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_7 : isNormCNF [[10], [0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 7 true = [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 8 false = [[9], [0, 1], [4, 10], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 1], [4, 10], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 8 true = [[0, 1], [6, 9], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [6, 9], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 9 false = [[6], [8], [0, 1], [7, 10], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[6], [8], [0, 1], [7, 10], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 9 true = [[0, 1], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 10 false = [[7], [0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_10 : isNormCNF [[7], [0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 10 true = [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1988)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1989)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1993) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1998) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km3 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2001)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1569) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1985) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2002)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1993) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1998) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km3 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2001)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1718) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1985) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2002)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1993) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1998) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km3 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2001)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1985) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2002)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1991)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1993) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1993) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1995) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1993) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1993) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1995) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1993) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1993) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1995) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1995)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1998) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1998) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1999) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1998) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1998) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1999) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1999)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1985) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2002) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2001) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2001)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem s_COVER_Q3_19_2004_hn : isNormCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr0_0 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 false = [[1], [3, 4], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hr1_0 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 true = [[8, 9], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hr0_1 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 false = [[0], [5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn0_1 : isNormCNF [[0], [5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr1_1 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 true = [[8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn1_1 : isNormCNF [[8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr0_3 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 false = [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn0_3 : isNormCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr1_3 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 true = [[0, 1], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn1_3 : isNormCNF [[0, 1], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr0_4 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn0_4 : isNormCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr1_4 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[0, 1], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn1_4 : isNormCNF [[0, 1], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr0_5 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 false = [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn0_5 : isNormCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr1_5 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 1], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn1_5 : isNormCNF [[0, 1], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr0_6 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn0_6 : isNormCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr1_6 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 1], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn1_6 : isNormCNF [[0, 1], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr0_7 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn0_7 : isNormCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr1_7 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn1_7 : isNormCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr0_8 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[9], [0, 1], [4, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn0_8 : isNormCNF [[9], [0, 1], [4, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr1_8 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 1], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn1_8 : isNormCNF [[0, 1], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr0_9 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[8], [0, 1], [6, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn0_9 : isNormCNF [[8], [0, 1], [6, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr1_9 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 1], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn1_9 : isNormCNF [[0, 1], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr0_10 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn0_10 : isNormCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr1_10 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_2004_hn1_10 : isNormCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr0_11 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
private theorem s_COVER_Q3_19_2004_hn0_11 : isNormCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
private theorem s_COVER_Q3_19_2004_hr1_11 : restrictCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
private theorem s_COVER_Q3_19_2004_hn1_11 : isNormCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_0 : ∀ y ∈ ([1, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 0 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_1 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_1 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_1 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_1 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_3 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_3 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_4 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_4 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_5 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_5 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_6 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_6 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_7 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_7 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_8 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_8 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_8 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_8 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_0 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr1_0 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1431)) forall_mem_nil))))))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_1 : ∀ y ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 1 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_3 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_3 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_4 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_4 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_5 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_5 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_6 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_6 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_7 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_7 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_8 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_8 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_8 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_8 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_1 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr1_1 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1432)) forall_mem_nil)))))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_2 : ∀ y ∈ ([4, 5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 3 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_4 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_3 s_COVER_Q3_19_2004_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_5 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_3 s_COVER_Q3_19_2004_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_6 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_3 s_COVER_Q3_19_2004_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_7 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_3 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_8 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_8 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_3 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_3 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_3 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1965) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_3 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_3 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1987) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_3 s_COVER_Q3_19_2004_hr1_3 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2003) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_3 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1570)) forall_mem_nil))))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_3 : ∀ y ∈ ([5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 4 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_5 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_4 s_COVER_Q3_19_2004_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_6 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_4 s_COVER_Q3_19_2004_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_7 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_4 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_8 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_8 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_4 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_4 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_4 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1965) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_4 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_4 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1987) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_4 s_COVER_Q3_19_2004_hr1_4 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2003) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_4 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1749)) forall_mem_nil)))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_4 : ∀ y ∈ ([6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 5 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_6 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr1_5 s_COVER_Q3_19_2004_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_7 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr1_5 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_8 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_8 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr1_5 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr1_5 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr1_5 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1965) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr1_5 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr1_5 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1987) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_5 s_COVER_Q3_19_2004_hr1_5 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2003) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_5 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1794)) forall_mem_nil))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_5 : ∀ y ∈ ([7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 6 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_7 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr1_6 s_COVER_Q3_19_2004_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_8 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_8 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr1_6 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr1_6 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr1_6 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1965) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr1_6 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr1_6 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1987) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_6 s_COVER_Q3_19_2004_hr1_6 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2003) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_6 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1895)) forall_mem_nil)))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_6 : ∀ y ∈ ([8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 7 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_8 s_COVER_Q3_19_2004_hr0_7 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_8 s_COVER_Q3_19_2004_hr0_7 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr1_7 s_COVER_Q3_19_2004_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr1_7 s_COVER_Q3_19_2004_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr0_7 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr0_7 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr1_7 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1965) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr1_7 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr0_7 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_7 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr1_7 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1987) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_7 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr0_7 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_7 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_7 s_COVER_Q3_19_2004_hr1_7 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2003) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_7 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1958)) forall_mem_nil))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_7 : ∀ y ∈ ([9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 8 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr0_8 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr0_8 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_9 s_COVER_Q3_19_2004_hr1_8 s_COVER_Q3_19_2004_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_9 s_COVER_Q3_19_2004_hr1_8 s_COVER_Q3_19_2004_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr0_8 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_8 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr1_8 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr1_8 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr0_8 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_8 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1961) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr1_8 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr1_8 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1964)) forall_mem_nil)))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_8 : ∀ y ∈ ([10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 9 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr0_9 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1965) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr0_9 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1965) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_10 s_COVER_Q3_19_2004_hr1_9 s_COVER_Q3_19_2004_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1966) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr1_9 s_COVER_Q3_19_2004_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr0_9 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1965) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_9 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1965) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr1_9 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1966) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr1_9 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1966)) forall_mem_nil))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_9 : ∀ y ∈ ([11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 10 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn0_11 s_COVER_Q3_19_2004_hr0_10 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1987) (fg_km1_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_10 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1987) (fg_km2_d2 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_10 s_COVER_Q3_19_2004_hr1_10 s_COVER_Q3_19_2004_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2003) (fg_km3 s_COVER_Q3_19_2004_hn s_COVER_Q3_19_2004_hn1_11 s_COVER_Q3_19_2004_hr0_10 s_COVER_Q3_19_2004_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1987)) forall_mem_nil)
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_2004_row_10 : ∀ y ∈ ([] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 11 y a b :=
  forall_mem_nil
theorem s_COVER_Q3_19_2004 : FcLB (evalCNF [[0, 1], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 :=
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]) s_COVER_Q3_19_2004_hn rfl (le_of_ble rfl) ⟨s_COVER_Q3_19_2004_row_0, ⟨s_COVER_Q3_19_2004_row_1, ⟨s_COVER_Q3_19_2004_row_2, ⟨s_COVER_Q3_19_2004_row_3, ⟨s_COVER_Q3_19_2004_row_4, ⟨s_COVER_Q3_19_2004_row_5, ⟨s_COVER_Q3_19_2004_row_6, ⟨s_COVER_Q3_19_2004_row_7, ⟨s_COVER_Q3_19_2004_row_8, ⟨s_COVER_Q3_19_2004_row_9, ⟨s_COVER_Q3_19_2004_row_10, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_2005 : FcLB (evalCNF [[0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89

theorem s_COVER_Q3_19_2006 : FcLB (evalCNF [[8, 10], [9, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2007 : FcLB (evalCNF [[7], [8, 10], [9, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_165

theorem s_COVER_Q3_19_2008 : FcLB (evalCNF [[5], [9, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_163

theorem s_COVER_Q3_19_2009 : FcLB (evalCNF [[5, 7], [9, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2008

theorem s_COVER_Q3_19_2010 : FcLB (evalCNF [[10], [5, 7], [9, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2009

theorem s_COVER_Q3_19_2011 : FcLB (evalCNF [[10], [9, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_163

theorem s_COVER_Q3_19_2012 : FcLB (evalCNF [[7], [10], [9, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2011

theorem s_COVER_Q3_19_2013 : FcLB (evalCNF [[5, 7], [8, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_2006 s_COVER_Q3_19_1812 s_COVER_Q3_19_2007 s_COVER_Q3_19_2010 s_COVER_Q3_19_2012

theorem s_COVER_Q3_19_2014 : FcLB (evalCNF [[5, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1653 s_COVER_Q3_19_2013

theorem s_COVER_Q3_19_2015 : FcLB (evalCNF [[5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2014

theorem s_COVER_Q3_19_2016 : FcLB (evalCNF [[5, 7], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_826 s_COVER_Q3_19_2015

theorem s_COVER_Q3_19_2017 : FcLB (evalCNF [[5, 7], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2016

theorem s_COVER_Q3_19_2018 : FcLB (evalCNF [[0], [5, 7], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2016

theorem s_COVER_Q3_19_2019 : FcLB (evalCNF [[5, 7], [0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_131

theorem s_COVER_Q3_19_2020 : FcLB (evalCNF [[0, 4], [1, 6], [4, 8], [0, 1, 2], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1474

theorem s_COVER_Q3_19_2021 : FcLB (evalCNF [[1, 6], [2, 9], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2022 : FcLB (evalCNF [[0], [1, 6], [2, 9], [6, 9]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2021

theorem s_COVER_Q3_19_2023 : FcLB (evalCNF [[1, 6], [2, 9], [6, 9], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2024 : FcLB (evalCNF [[0, 4], [1, 6], [2, 9], [6, 9], [0, 1, 2]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_2022 s_COVER_Q3_19_2023

theorem s_COVER_Q3_19_2025 : FcLB (evalCNF [[1, 6], [2, 9], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2026 : FcLB (evalCNF [[0, 4], [2, 9], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2027 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_Q3_19_2028 : FcLB (evalCNF [[2, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2027

theorem s_COVER_Q3_19_2029 : FcLB (evalCNF [[1], [2, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2028

theorem s_COVER_Q3_19_2030 : FcLB (evalCNF [[1, 6], [2, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2029

theorem s_COVER_Q3_19_2031 : FcLB (evalCNF [[0], [1, 6], [2, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2030

theorem s_COVER_Q3_19_2032 : FcLB (evalCNF [[0], [2, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2028

theorem s_COVER_Q3_19_2033 : FcLB (evalCNF [[0, 4], [2, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2032

theorem s_COVER_Q3_19_2034 : FcLB (evalCNF [[1], [0, 4], [2, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2033

theorem s_COVER_Q3_19_2035 : FcLB (evalCNF [[0], [1], [2, 9]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2029

theorem s_COVER_Q3_19_2036 : FcLB (evalCNF [[0, 4], [1, 6], [2, 9], [0, 1, 2]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_2025 s_COVER_Q3_19_2026 s_COVER_Q3_19_2031 s_COVER_Q3_19_2034 s_COVER_Q3_19_2035

theorem s_COVER_Q3_19_2037 : FcLB (evalCNF [[0, 4], [1, 6], [2, 9], [0, 1, 2], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_2024 s_COVER_Q3_19_2036

theorem s_COVER_Q3_19_2038 : FcLB (evalCNF [[0, 4], [1, 6], [0, 1, 2], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2037

theorem s_COVER_Q3_19_2039 : FcLB (evalCNF [[0, 4], [1, 6], [0, 1, 2], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_2020 s_COVER_Q3_19_2038

theorem s_COVER_Q3_19_2040 : FcLB (evalCNF [[7], [0, 4], [1, 6], [0, 1, 2], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 13 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2039

theorem s_COVER_Q3_19_2041 : FcLB (evalCNF [[0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1439

theorem s_COVER_Q3_19_2042 : FcLB (evalCNF [[0, 4], [10, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 12 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_864 s_COVER_Q3_19_2041

theorem s_COVER_Q3_19_2043 : FcLB (evalCNF [[0, 4], [0, 1, 2], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2042

theorem s_COVER_Q3_19_2044 : FcLB (evalCNF [[5, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2014

theorem s_COVER_Q3_19_2045 : FcLB (evalCNF [[1, 5], [5, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2044

theorem s_COVER_Q3_19_2046 : FcLB (evalCNF [[0, 4], [5, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2044

theorem s_COVER_Q3_19_2047 : FcLB (evalCNF [[1, 5], [5, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2014

theorem s_COVER_Q3_19_2048 : FcLB (evalCNF [[0], [1, 5], [5, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2047

theorem s_COVER_Q3_19_2049 : FcLB (evalCNF [[1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_385

theorem s_COVER_Q3_19_2050 : FcLB (evalCNF [[0, 4], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_852

theorem s_COVER_Q3_19_2051 : FcLB (evalCNF [[0, 4], [9, 11], [10, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_851

theorem s_COVER_Q3_19_2052 : FcLB (evalCNF [[5], [0, 4], [9, 11], [10, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2051

theorem s_COVER_Q3_19_2053 : FcLB (evalCNF [[0, 4], [2, 8], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2054 : FcLB (evalCNF [[1], [0, 4], [2, 8], [4, 8]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2053

theorem s_COVER_Q3_19_2055 : FcLB (evalCNF [[0, 4], [2, 8], [4, 8], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2056 : FcLB (evalCNF [[0, 4], [1, 5], [2, 8], [4, 8], [0, 1, 2]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_2054 s_COVER_Q3_19_2055

theorem s_COVER_Q3_19_2057 : FcLB (evalCNF [[1, 5], [2, 8], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2058 : FcLB (evalCNF [[0, 4], [2, 8], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2059 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_Q3_19_2060 : FcLB (evalCNF [[2, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2059

theorem s_COVER_Q3_19_2061 : FcLB (evalCNF [[1], [2, 8]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2060

theorem s_COVER_Q3_19_2062 : FcLB (evalCNF [[1, 5], [2, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2061

theorem s_COVER_Q3_19_2063 : FcLB (evalCNF [[0], [1, 5], [2, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2062

theorem s_COVER_Q3_19_2064 : FcLB (evalCNF [[0], [2, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2060

theorem s_COVER_Q3_19_2065 : FcLB (evalCNF [[0, 4], [2, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2064

theorem s_COVER_Q3_19_2066 : FcLB (evalCNF [[1], [0, 4], [2, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2065

theorem s_COVER_Q3_19_2067 : FcLB (evalCNF [[0], [1], [2, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2061

theorem s_COVER_Q3_19_2068 : FcLB (evalCNF [[0, 4], [1, 5], [2, 8], [0, 1, 2]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_2057 s_COVER_Q3_19_2058 s_COVER_Q3_19_2063 s_COVER_Q3_19_2066 s_COVER_Q3_19_2067

theorem s_COVER_Q3_19_2069 : FcLB (evalCNF [[0, 4], [1, 5], [2, 8], [0, 1, 2], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_2056 s_COVER_Q3_19_2068

theorem s_COVER_Q3_19_2070 : FcLB (evalCNF [[11], [0, 4], [1, 5], [2, 8], [0, 1, 2], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2069

theorem s_COVER_Q3_19_2071 : FcLB (evalCNF [[0, 4], [1, 5], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2070

theorem s_COVER_Q3_19_2072 : FcLB (evalCNF [[4], [1, 2], [1, 5], [2, 9], [5, 7], [9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_111

theorem s_COVER_Q3_19_2073 : FcLB (evalCNF [[5], [0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1254

theorem s_COVER_Q3_19_2074 : FcLB (evalCNF [[4, 10], [9, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1382

theorem s_COVER_Q3_19_2075 : FcLB (evalCNF [[7], [4, 10], [9, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2074

theorem s_COVER_Q3_19_2076 : FcLB (evalCNF [[4, 10], [5, 7], [9, 11], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1812 s_COVER_Q3_19_355 s_COVER_Q3_19_2010 s_COVER_Q3_19_2075 s_COVER_Q3_19_2012

theorem s_COVER_Q3_19_2077 : FcLB (evalCNF [[2, 9], [4, 10], [5, 7], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2076

theorem s_COVER_Q3_19_2078 : FcLB (evalCNF [[1, 5], [2, 9], [4, 10], [5, 7], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2077

theorem s_COVER_Q3_19_2079 : FcLB (evalCNF [[0, 4], [2, 9], [4, 10], [5, 7], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2077

theorem s_COVER_Q3_19_2080 : FcLB (evalCNF [[0, 4], [1, 5], [2, 9], [4, 10], [5, 7], [9, 11], [0, 1, 2], [7, 10, 11]]) 12 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_2072 s_COVER_Q3_19_2073 s_COVER_Q3_19_2078 s_COVER_Q3_19_2079 s_COVER_Q3_19_2077

theorem s_COVER_Q3_19_2081 : FcLB (evalCNF [[0, 4], [1, 5], [2, 8], [5, 7], [0, 1, 2], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2069

theorem s_COVER_Q3_19_2082 : FcLB (evalCNF [[11], [0, 4], [1, 5], [2, 8], [5, 7], [0, 1, 2], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2081

theorem s_COVER_Q3_19_2083 : FcLB (evalCNF [[0, 4], [1, 5], [5, 7], [0, 1, 2], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1551

theorem s_COVER_Q3_19_2084 : FcLB (evalCNF [[0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [9, 11], [0, 1, 2], [2, 8, 9]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1523

theorem s_COVER_Q3_19_2085 : FcLB (evalCNF [[0, 4], [1, 5], [5, 7], [7, 10], [0, 1, 2], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1854

theorem s_COVER_Q3_19_2086 : FcLB (evalCNF [[9], [0, 4], [1, 5], [5, 7], [7, 10], [0, 1, 2], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2085

theorem s_COVER_Q3_19_2087 : FcLB (evalCNF [[0, 4], [1, 5], [0, 1, 2], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2069

theorem s_COVER_Q3_19_2088 : FcLB (evalCNF [[0, 4], [1, 5], [5, 7], [0, 1, 2], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2087

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_2089 : FcLB (evalCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 0 false = [[4], [1, 2], [1, 5], [5, 7], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 0 true = [[1, 5], [5, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 1 false = [[5], [0, 2], [0, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[5], [0, 2], [0, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 1 true = [[0, 4], [5, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [5, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 2 false = [[0, 1], [0, 4], [1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 4], [1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 2 true = [[0, 4], [1, 5], [5, 7], [9, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [1, 5], [5, 7], [9, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 4 false = [[0], [1, 5], [5, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0], [1, 5], [5, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 4 true = [[1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 5 false = [[1], [7], [0, 4], [9, 11], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[1], [7], [0, 4], [9, 11], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 5 true = [[0, 4], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 4], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 7 false = [[5], [0, 4], [9, 11], [10, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[5], [0, 4], [9, 11], [10, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 7 true = [[0, 4], [1, 5], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 4], [1, 5], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 8 false = [[0, 4], [1, 5], [2, 9], [4, 10], [5, 7], [9, 11], [0, 1, 2], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 4], [1, 5], [2, 9], [4, 10], [5, 7], [9, 11], [0, 1, 2], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 8 true = [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 9 false = [[11], [0, 4], [1, 5], [2, 8], [5, 7], [0, 1, 2], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[11], [0, 4], [1, 5], [2, 8], [5, 7], [0, 1, 2], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 9 true = [[0, 4], [1, 5], [5, 7], [0, 1, 2], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 4], [1, 5], [5, 7], [0, 1, 2], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 10 false = [[0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [9, 11], [0, 1, 2], [2, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [9, 11], [0, 1, 2], [2, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 10 true = [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 11 false = [[9], [0, 4], [1, 5], [5, 7], [7, 10], [0, 1, 2], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[9], [0, 4], [1, 5], [5, 7], [7, 10], [0, 1, 2], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 4], [1, 5], [5, 7], [9, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [7, 10, 11]] 11 true = [[0, 4], [1, 5], [5, 7], [0, 1, 2], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 4], [1, 5], [5, 7], [0, 1, 2], [2, 8, 9], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2045)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2046)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km3 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2052) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2071)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2083)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2084) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2086) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2088)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2048) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2049)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2052) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2071) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2083) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2084) (fg_km4 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2084) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2086) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2088) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2050)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2052) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2052) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2071) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2071)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2052) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2052) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2071) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2071)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2052) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2052) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2071) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2071)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2052) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2052) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2071) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2071)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2083)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2084) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2086) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2088)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2083) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2083)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2083) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2083)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2084) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2084) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2086) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2088)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_2090 : FcLB (evalCNF [[5], [0, 4], [10, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 13 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2042

theorem s_COVER_Q3_19_2091 : FcLB (evalCNF [[0, 4], [0, 1, 2], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2039

theorem s_COVER_Q3_19_2092 : FcLB (evalCNF [[2, 9], [4, 10], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_944

theorem s_COVER_Q3_19_2093 : FcLB (evalCNF [[5, 7], [6, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2094 : FcLB (evalCNF [[4, 10], [6, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2095 : FcLB (evalCNF [[10], [5, 7], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_122

theorem s_COVER_Q3_19_2096 : FcLB (evalCNF [[4], [6, 11]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_120

theorem s_COVER_Q3_19_2097 : FcLB (evalCNF [[4, 10], [6, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2096

theorem s_COVER_Q3_19_2098 : FcLB (evalCNF [[7], [4, 10], [6, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2097

theorem s_COVER_Q3_19_2099 : FcLB (evalCNF [[10], [6, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_120

theorem s_COVER_Q3_19_2100 : FcLB (evalCNF [[7], [10], [6, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2099

theorem s_COVER_Q3_19_2101 : FcLB (evalCNF [[4, 10], [5, 7], [6, 11], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_2093 s_COVER_Q3_19_2094 s_COVER_Q3_19_2095 s_COVER_Q3_19_2098 s_COVER_Q3_19_2100

theorem s_COVER_Q3_19_2102 : FcLB (evalCNF [[4, 10], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_918 s_COVER_Q3_19_2101

theorem s_COVER_Q3_19_2103 : FcLB (evalCNF [[4, 10], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2102

theorem s_COVER_Q3_19_2104 : FcLB (evalCNF [[0, 4], [4, 10], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2103

theorem s_COVER_Q3_19_2105 : FcLB (evalCNF [[2, 9], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_112

theorem s_COVER_Q3_19_2106 : FcLB (evalCNF [[0, 4], [1, 6], [2, 9], [4, 10], [0, 1, 2], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2037

theorem s_COVER_Q3_19_2107 : FcLB (evalCNF [[7], [0, 4], [1, 6], [2, 9], [4, 10], [0, 1, 2], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2106

theorem s_COVER_Q3_19_2108 : FcLB (evalCNF [[0, 4], [2, 9], [4, 10], [0, 1, 2], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1255

theorem s_COVER_Q3_19_2109 : FcLB (evalCNF [[0, 4], [2, 9], [4, 10], [10, 11], [0, 1, 2], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1203

theorem s_COVER_Q3_19_2110 : FcLB (evalCNF [[5], [0, 4], [2, 9], [4, 10], [10, 11], [0, 1, 2], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2109

theorem s_COVER_Q3_19_2111 : FcLB (evalCNF [[0, 4], [2, 9], [4, 10], [0, 1, 2], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2106

theorem s_COVER_Q3_19_2112 : FcLB (evalCNF [[0, 4], [4, 10], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2102

theorem s_COVER_Q3_19_2113 : FcLB (evalCNF [[2], [0, 4], [4, 10], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2112

theorem s_COVER_Q3_19_2114 : FcLB (evalCNF [[0, 4], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1546

theorem s_COVER_Q3_19_2115 : FcLB (evalCNF [[2, 9], [5, 7], [7, 11], [0, 1, 2], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_607

theorem s_COVER_Q3_19_2116 : FcLB (evalCNF [[4], [2, 9], [5, 7], [7, 11], [0, 1, 2], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2115

theorem s_COVER_Q3_19_2117 : FcLB (evalCNF [[7], [0, 4], [1, 6], [2, 9], [0, 1, 2], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2037

theorem s_COVER_Q3_19_2118 : FcLB (evalCNF [[0, 4], [2, 9], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2117

theorem s_COVER_Q3_19_2119 : FcLB (evalCNF [[0, 4], [2, 9], [4, 10], [5, 7], [6, 9], [7, 10], [0, 1, 2], [1, 5, 6]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_912

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_2120 : FcLB (evalCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 0 false = [[4], [1, 2], [2, 9], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 0 true = [[2, 9], [4, 10], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 1 false = [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 1 true = [[0, 4], [2, 9], [4, 10], [5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [2, 9], [4, 10], [5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 2 false = [[9], [0, 1], [0, 4], [4, 10], [5, 7], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[9], [0, 1], [0, 4], [4, 10], [5, 7], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 2 true = [[0, 4], [4, 10], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [4, 10], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 4 false = [[0], [10], [2, 9], [5, 7], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[0], [10], [2, 9], [5, 7], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 4 true = [[2, 9], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 9], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 5 false = [[7], [0, 4], [1, 6], [2, 9], [4, 10], [0, 1, 2], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[7], [0, 4], [1, 6], [2, 9], [4, 10], [0, 1, 2], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 4], [2, 9], [4, 10], [0, 1, 2], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 4], [2, 9], [4, 10], [0, 1, 2], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 6 false = [[0, 4], [1, 5], [2, 9], [4, 10], [5, 7], [9, 11], [0, 1, 2], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 4], [1, 5], [2, 9], [4, 10], [5, 7], [9, 11], [0, 1, 2], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 7 false = [[5], [0, 4], [2, 9], [4, 10], [10, 11], [0, 1, 2], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[5], [0, 4], [2, 9], [4, 10], [10, 11], [0, 1, 2], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 4], [2, 9], [4, 10], [0, 1, 2], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 4], [2, 9], [4, 10], [0, 1, 2], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 9 false = [[2], [0, 4], [4, 10], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[2], [0, 4], [4, 10], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 4], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 4], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 10 false = [[4], [2, 9], [5, 7], [7, 11], [0, 1, 2], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[4], [2, 9], [5, 7], [7, 11], [0, 1, 2], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 4], [2, 9], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 4], [2, 9], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 4], [2, 9], [4, 10], [5, 7], [6, 9], [7, 10], [0, 1, 2], [1, 5, 6]] := rfl
  have hn0_11 : isNormCNF [[0, 4], [2, 9], [4, 10], [5, 7], [6, 9], [7, 10], [0, 1, 2], [1, 5, 6]] = true := rfl
  have hr1_11 : restrictCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 4], [2, 9], [4, 10], [5, 7], [0, 1, 2], [1, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2092)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km3 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2110) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2116) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2119) (fg_km3 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1547) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2104)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km4 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2110) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2111) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2114) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2116) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2118) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2119) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2119) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2105)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2107) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2108)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2110) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2116) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2119) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2080)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2110) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2110) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2111) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2110) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2110) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2111) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2110) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2110) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2111) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2111)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2114) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2114) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2114)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2116) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2116) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2118) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2118)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_2121 : FcLB (evalCNF [[5, 7], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2102

theorem s_COVER_Q3_19_2122 : FcLB (evalCNF [[2, 8], [5, 7], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2121

theorem s_COVER_Q3_19_2123 : FcLB (evalCNF [[5, 7], [6, 11], [4, 8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2101

theorem s_COVER_Q3_19_2124 : FcLB (evalCNF [[2, 8], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2123

theorem s_COVER_Q3_19_2125 : FcLB (evalCNF [[0, 4], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2123

theorem s_COVER_Q3_19_2126 : FcLB (evalCNF [[2], [5, 7], [6, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2093

theorem s_COVER_Q3_19_2127 : FcLB (evalCNF [[2, 8], [5, 7], [6, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2126

theorem s_COVER_Q3_19_2128 : FcLB (evalCNF [[4], [2, 8], [5, 7], [6, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2127

theorem s_COVER_Q3_19_2129 : FcLB (evalCNF [[0], [5, 7], [6, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2093

theorem s_COVER_Q3_19_2130 : FcLB (evalCNF [[0, 4], [5, 7], [6, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2129

theorem s_COVER_Q3_19_2131 : FcLB (evalCNF [[8], [0, 4], [5, 7], [6, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2130

theorem s_COVER_Q3_19_2132 : FcLB (evalCNF [[8], [5, 7], [6, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2093

theorem s_COVER_Q3_19_2133 : FcLB (evalCNF [[4], [8], [5, 7], [6, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2132

theorem s_COVER_Q3_19_2134 : FcLB (evalCNF [[0, 4], [2, 8], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_2124 s_COVER_Q3_19_2125 s_COVER_Q3_19_2128 s_COVER_Q3_19_2131 s_COVER_Q3_19_2133

theorem s_COVER_Q3_19_2135 : FcLB (evalCNF [[0, 4], [5, 7], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2121

theorem s_COVER_Q3_19_2136 : FcLB (evalCNF [[5, 7], [8, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2137 : FcLB (evalCNF [[8], [6, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_120

theorem s_COVER_Q3_19_2138 : FcLB (evalCNF [[6, 11], [8, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2137

theorem s_COVER_Q3_19_2139 : FcLB (evalCNF [[7], [6, 11], [8, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2138

theorem s_COVER_Q3_19_2140 : FcLB (evalCNF [[5], [8, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_728

theorem s_COVER_Q3_19_2141 : FcLB (evalCNF [[5, 7], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2140

theorem s_COVER_Q3_19_2142 : FcLB (evalCNF [[11], [5, 7], [8, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2141

theorem s_COVER_Q3_19_2143 : FcLB (evalCNF [[11], [8, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_728

theorem s_COVER_Q3_19_2144 : FcLB (evalCNF [[7], [11], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2143

theorem s_COVER_Q3_19_2145 : FcLB (evalCNF [[5, 7], [6, 11], [8, 10], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1285 s_COVER_Q3_19_2136 s_COVER_Q3_19_2139 s_COVER_Q3_19_2142 s_COVER_Q3_19_2144

theorem s_COVER_Q3_19_2146 : FcLB (evalCNF [[5, 7], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_945 s_COVER_Q3_19_2145

theorem s_COVER_Q3_19_2147 : FcLB (evalCNF [[2, 8], [5, 7], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2146

theorem s_COVER_Q3_19_2148 : FcLB (evalCNF [[0], [2, 8], [5, 7], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2147

theorem s_COVER_Q3_19_2149 : FcLB (evalCNF [[2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_634

theorem s_COVER_Q3_19_2150 : FcLB (evalCNF [[0, 4], [1, 6], [2, 8], [4, 8], [0, 1, 2]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_2054 s_COVER_Q3_19_2055

theorem s_COVER_Q3_19_2151 : FcLB (evalCNF [[1, 6], [2, 8], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2152 : FcLB (evalCNF [[1, 6], [2, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2061

theorem s_COVER_Q3_19_2153 : FcLB (evalCNF [[0], [1, 6], [2, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2152

theorem s_COVER_Q3_19_2154 : FcLB (evalCNF [[0, 4], [1, 6], [2, 8], [0, 1, 2]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_2151 s_COVER_Q3_19_2058 s_COVER_Q3_19_2153 s_COVER_Q3_19_2066 s_COVER_Q3_19_2067

theorem s_COVER_Q3_19_2155 : FcLB (evalCNF [[0, 4], [1, 6], [2, 8], [0, 1, 2], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_2150 s_COVER_Q3_19_2154

theorem s_COVER_Q3_19_2156 : FcLB (evalCNF [[0, 4], [1, 6], [2, 8], [6, 11], [0, 1, 2], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2155

theorem s_COVER_Q3_19_2157 : FcLB (evalCNF [[7], [0, 4], [1, 6], [2, 8], [6, 11], [0, 1, 2], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2156

theorem s_COVER_Q3_19_2158 : FcLB (evalCNF [[0, 4], [7, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1134

theorem s_COVER_Q3_19_2159 : FcLB (evalCNF [[8], [0, 4], [7, 10]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2158

theorem s_COVER_Q3_19_2160 : FcLB (evalCNF [[0, 4], [2, 8], [7, 10], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_643 s_COVER_Q3_19_975 s_COVER_Q3_19_647 s_COVER_Q3_19_2159 s_COVER_Q3_19_649

theorem s_COVER_Q3_19_2161 : FcLB (evalCNF [[0, 4], [2, 8], [7, 10], [0, 1, 2], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_994 s_COVER_Q3_19_2160

theorem s_COVER_Q3_19_2162 : FcLB (evalCNF [[0, 4], [2, 8], [0, 1, 2], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2161

theorem s_COVER_Q3_19_2163 : FcLB (evalCNF [[0, 4], [2, 8], [6, 11], [0, 1, 2], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2162

theorem s_COVER_Q3_19_2164 : FcLB (evalCNF [[0, 4], [2, 8], [5, 7], [0, 1, 2], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2162

theorem s_COVER_Q3_19_2165 : FcLB (evalCNF [[0, 4], [2, 8], [10, 11], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_550 s_COVER_Q3_19_1434 s_COVER_Q3_19_553 s_COVER_Q3_19_1437 s_COVER_Q3_19_82

theorem s_COVER_Q3_19_2166 : FcLB (evalCNF [[0, 4], [2, 8], [10, 11], [0, 1, 2], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1179 s_COVER_Q3_19_2165

theorem s_COVER_Q3_19_2167 : FcLB (evalCNF [[0, 4], [2, 8], [6, 11], [10, 11], [0, 1, 2], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2166

theorem s_COVER_Q3_19_2168 : FcLB (evalCNF [[5], [0, 4], [2, 8], [6, 11], [10, 11], [0, 1, 2], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2167

theorem s_COVER_Q3_19_2169 : FcLB (evalCNF [[0, 4], [2, 8], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2156

theorem s_COVER_Q3_19_2170 : FcLB (evalCNF [[0, 4], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_654

theorem s_COVER_Q3_19_2171 : FcLB (evalCNF [[1, 2], [2, 8], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_116

theorem s_COVER_Q3_19_2172 : FcLB (evalCNF [[4], [1, 2], [2, 8], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2171

theorem s_COVER_Q3_19_2173 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1445

theorem s_COVER_Q3_19_2174 : FcLB (evalCNF [[8], [0, 1], [0, 4], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2173

theorem s_COVER_Q3_19_2175 : FcLB (evalCNF [[2, 8], [4, 8], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2176 : FcLB (evalCNF [[0, 4], [4, 8], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2177 : FcLB (evalCNF [[4], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_115

theorem s_COVER_Q3_19_2178 : FcLB (evalCNF [[4, 8], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2177

theorem s_COVER_Q3_19_2179 : FcLB (evalCNF [[0, 4], [2, 8], [4, 8], [5, 7], [6, 11], [7, 11], [0, 1, 2], [1, 5, 6]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_2172 s_COVER_Q3_19_2174 s_COVER_Q3_19_2175 s_COVER_Q3_19_2176 s_COVER_Q3_19_2178

theorem s_COVER_Q3_19_2180 : FcLB (evalCNF [[1, 2], [2, 8], [5, 7], [6, 11], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_128

theorem s_COVER_Q3_19_2181 : FcLB (evalCNF [[2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2180

theorem s_COVER_Q3_19_2182 : FcLB (evalCNF [[4], [1, 2], [5, 7], [6, 11], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_128

theorem s_COVER_Q3_19_2183 : FcLB (evalCNF [[0, 4], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2182

theorem s_COVER_Q3_19_2184 : FcLB (evalCNF [[2], [5, 7], [6, 11], [1, 5, 6]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_117

theorem s_COVER_Q3_19_2185 : FcLB (evalCNF [[2, 8], [5, 7], [6, 11], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2184

theorem s_COVER_Q3_19_2186 : FcLB (evalCNF [[0], [2, 8], [5, 7], [6, 11], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2185

theorem s_COVER_Q3_19_2187 : FcLB (evalCNF [[0], [5, 7], [6, 11], [1, 5, 6]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_117

theorem s_COVER_Q3_19_2188 : FcLB (evalCNF [[0, 4], [5, 7], [6, 11], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2187

theorem s_COVER_Q3_19_2189 : FcLB (evalCNF [[2], [0, 4], [5, 7], [6, 11], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2188

theorem s_COVER_Q3_19_2190 : FcLB (evalCNF [[0], [2], [5, 7], [6, 11], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2184

theorem s_COVER_Q3_19_2191 : FcLB (evalCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6]]) 11 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_2181 s_COVER_Q3_19_2183 s_COVER_Q3_19_2186 s_COVER_Q3_19_2189 s_COVER_Q3_19_2190

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_2192 : FcLB (evalCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 0 false = [[4], [1, 2], [2, 8], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 0 true = [[2, 8], [5, 7], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 1 false = [[0, 2], [0, 4], [2, 8], [5, 6], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0, 2], [0, 4], [2, 8], [5, 6], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 1 true = [[0, 4], [2, 8], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [2, 8], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 2 false = [[8], [0, 1], [0, 4], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[8], [0, 1], [0, 4], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 2 true = [[0, 4], [5, 7], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [5, 7], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 4 false = [[0], [2, 8], [5, 7], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0], [2, 8], [5, 7], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 4 true = [[2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 5 false = [[7], [0, 4], [1, 6], [2, 8], [6, 11], [0, 1, 2], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[7], [0, 4], [1, 6], [2, 8], [6, 11], [0, 1, 2], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 5 true = [[0, 4], [2, 8], [6, 11], [0, 1, 2], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 4], [2, 8], [6, 11], [0, 1, 2], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 6 false = [[11], [0, 4], [1, 5], [2, 8], [5, 7], [0, 1, 2], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 4], [1, 5], [2, 8], [5, 7], [0, 1, 2], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 6 true = [[0, 4], [2, 8], [5, 7], [0, 1, 2], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 4], [2, 8], [5, 7], [0, 1, 2], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 7 false = [[5], [0, 4], [2, 8], [6, 11], [10, 11], [0, 1, 2], [4, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[5], [0, 4], [2, 8], [6, 11], [10, 11], [0, 1, 2], [4, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 7 true = [[0, 4], [2, 8], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 4], [2, 8], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 8 false = [[2], [0, 4], [4, 10], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [0, 4], [4, 10], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 8 true = [[0, 4], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 4], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 10 false = [[0, 4], [2, 8], [4, 8], [5, 7], [6, 11], [7, 11], [0, 1, 2], [1, 5, 6]] := rfl
  have hn0_10 : isNormCNF [[0, 4], [2, 8], [4, 8], [5, 7], [6, 11], [7, 11], [0, 1, 2], [1, 5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 10 true = [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6]] := rfl
  have hn1_10 : isNormCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6]] = true := rfl
  have hr0_11 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 11 false = [[6], [0, 4], [2, 8], [5, 7], [7, 10], [0, 1, 2], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 4], [2, 8], [5, 7], [7, 10], [0, 1, 2], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 4], [2, 8], [5, 7], [6, 11], [0, 1, 2], [1, 5, 6], [4, 8, 10], [7, 10, 11]] 11 true = [[0, 4], [2, 8], [5, 7], [0, 1, 2], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 4], [2, 8], [5, 7], [0, 1, 2], [1, 5, 6], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2122)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2134)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1550) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2135)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2148) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2149)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2157) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2157) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2163) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2157) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2157) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2163) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2157) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2157) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2163) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2157) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2157) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2163) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2157) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2157) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2163) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2163)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2164) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2164) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2164) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2082) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2164) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2164)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2168) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2168) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2169) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2168) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2168) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2169) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2168) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2168) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2169) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2169)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2170) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2113) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2170) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2170)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2179) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2179) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2191) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2191)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_2193 : FcLB (evalCNF [[4, 8], [5, 7], [7, 11], [8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1483

theorem s_COVER_Q3_19_2194 : FcLB (evalCNF [[4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_959 s_COVER_Q3_19_2193

theorem s_COVER_Q3_19_2195 : FcLB (evalCNF [[4, 8], [5, 7], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2194

theorem s_COVER_Q3_19_2196 : FcLB (evalCNF [[4, 8], [5, 7], [7, 11], [2, 8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2193

theorem s_COVER_Q3_19_2197 : FcLB (evalCNF [[0, 4], [4, 8], [5, 7], [7, 11], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2196

theorem s_COVER_Q3_19_2198 : FcLB (evalCNF [[5, 7], [7, 11], [0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_669

theorem s_COVER_Q3_19_2199 : FcLB (evalCNF [[7], [0, 4], [1, 6], [4, 8], [0, 1, 2], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2020

theorem s_COVER_Q3_19_2200 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8], [7, 11], [9, 11], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1380

theorem s_COVER_Q3_19_2201 : FcLB (evalCNF [[0, 4], [4, 8], [7, 11], [9, 11], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1491

theorem s_COVER_Q3_19_2202 : FcLB (evalCNF [[0, 4], [4, 8], [7, 11], [9, 11], [0, 1, 2], [2, 8, 9]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_2200 s_COVER_Q3_19_2201

theorem s_COVER_Q3_19_2203 : FcLB (evalCNF [[0, 4], [4, 8], [7, 11], [0, 1, 2], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2202

theorem s_COVER_Q3_19_2204 : FcLB (evalCNF [[0, 4], [4, 8], [0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1971

theorem s_COVER_Q3_19_2205 : FcLB (evalCNF [[0, 4], [5, 7], [7, 11], [0, 1, 2], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1977

theorem s_COVER_Q3_19_2206 : FcLB (evalCNF [[0, 4], [4, 8], [6, 9], [0, 1, 2], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1983

theorem s_COVER_Q3_19_2207 : FcLB (evalCNF [[7], [0, 4], [4, 8], [6, 9], [0, 1, 2], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2206

theorem s_COVER_Q3_19_2208 : FcLB (evalCNF [[0, 4], [4, 8], [2, 8, 9]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2053

theorem s_COVER_Q3_19_2209 : FcLB (evalCNF [[0, 4], [4, 8], [0, 1, 2], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_997 s_COVER_Q3_19_2208

theorem s_COVER_Q3_19_2210 : FcLB (evalCNF [[5], [0, 4], [4, 8], [0, 1, 2], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2209

theorem s_COVER_Q3_19_2211 : FcLB (evalCNF [[0, 4], [1, 5], [4, 8], [0, 1, 2], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1508

theorem s_COVER_Q3_19_2212 : FcLB (evalCNF [[0, 4], [1, 5], [4, 8], [5, 7], [0, 1, 2], [2, 8, 9]]) 10 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_2210 s_COVER_Q3_19_2211

theorem s_COVER_Q3_19_2213 : FcLB (evalCNF [[0, 4], [4, 8], [5, 7], [0, 1, 2], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2212

theorem s_COVER_Q3_19_2214 : FcLB (evalCNF [[8], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1974

theorem s_COVER_Q3_19_2215 : FcLB (evalCNF [[0], [8], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2214

theorem s_COVER_Q3_19_2216 : FcLB (evalCNF [[5, 7], [7, 11], [8, 9], [6, 9, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2217 : FcLB (evalCNF [[1], [5, 7], [7, 11], [8, 9], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2216

theorem s_COVER_Q3_19_2218 : FcLB (evalCNF [[0], [5, 6], [5, 7], [7, 11], [8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_958

theorem s_COVER_Q3_19_2219 : FcLB (evalCNF [[5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_958

theorem s_COVER_Q3_19_2220 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [6, 9, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2221 : FcLB (evalCNF [[7], [0, 1], [1, 6], [8, 9], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2220

theorem s_COVER_Q3_19_2222 : FcLB (evalCNF [[0], [7, 11], [8, 9], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1341

theorem s_COVER_Q3_19_2223 : FcLB (evalCNF [[0, 1], [7, 11], [8, 9], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2222

theorem s_COVER_Q3_19_2224 : FcLB (evalCNF [[0, 1], [8, 9], [1, 5, 6], [6, 9, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2225 : FcLB (evalCNF [[0, 1], [5, 7], [7, 11], [1, 5, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2226 : FcLB (evalCNF [[9], [0, 1], [5, 7], [7, 11], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2225

theorem s_COVER_Q3_19_2227 : FcLB (evalCNF [[8], [0, 1], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1445

theorem s_COVER_Q3_19_2228 : FcLB (evalCNF [[0, 1], [6, 9], [8, 9], [1, 5, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2229 : FcLB (evalCNF [[7], [0, 1], [6, 9], [8, 9], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2228

theorem s_COVER_Q3_19_2230 : FcLB (evalCNF [[0, 1], [5, 7], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2231 : FcLB (evalCNF [[8], [0, 1], [5, 7], [1, 5, 6]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2230

theorem s_COVER_Q3_19_2232 : FcLB (evalCNF [[0, 1], [5, 7], [8, 9], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2231

theorem s_COVER_Q3_19_2233 : FcLB (evalCNF [[0, 1], [8, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1563

theorem s_COVER_Q3_19_2234 : FcLB (evalCNF [[11], [0, 1], [8, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2233

theorem s_COVER_Q3_19_2235 : FcLB (evalCNF [[5], [11], [0, 1], [8, 9]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2234

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_2236 : FcLB (evalCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]]) 10 :=
  have hn : isNormCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 0 false = [[1], [5, 7], [7, 11], [8, 9], [6, 9, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [5, 7], [7, 11], [8, 9], [6, 9, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 0 true = [[5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 1 false = [[0], [5, 6], [5, 7], [7, 11], [8, 9], [6, 9, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [5, 6], [5, 7], [7, 11], [8, 9], [6, 9, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 1 true = [[5, 7], [7, 11], [8, 9], [6, 9, 11]] := rfl
  have hn1_1 : isNormCNF [[5, 7], [7, 11], [8, 9], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 5 false = [[7], [0, 1], [1, 6], [8, 9], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[7], [0, 1], [1, 6], [8, 9], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 5 true = [[0, 1], [7, 11], [8, 9], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [7, 11], [8, 9], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 6 false = [[0, 1], [1, 5], [5, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [1, 5], [5, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 6 true = [[0, 1], [5, 7], [7, 11], [8, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [5, 7], [7, 11], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 7 false = [[5], [11], [0, 1], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [11], [0, 1], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 7 true = [[0, 1], [8, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [8, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 8 false = [[9], [0, 1], [5, 7], [7, 11], [1, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 1], [5, 7], [7, 11], [1, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 8 true = [[0, 1], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 9 false = [[8], [0, 1], [5, 7], [6, 11], [7, 11], [1, 5, 6]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [5, 7], [6, 11], [7, 11], [1, 5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 9 true = [[0, 1], [5, 7], [7, 11], [1, 5, 6]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [5, 7], [7, 11], [1, 5, 6]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 11 false = [[7], [0, 1], [6, 9], [8, 9], [1, 5, 6]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 1], [6, 9], [8, 9], [1, 5, 6]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] 11 true = [[0, 1], [5, 7], [8, 9], [1, 5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [5, 7], [8, 9], [1, 5, 6]] = true := rfl
  cnf_first_gate_ext (vs := [0, 1, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km4 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219)) (fg_ext_base (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_COVER_Q3_19_2219))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2217)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2219))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (fg_ext_base (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km3 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2224))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2226)) (fg_ext_base (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1976))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2227)) (fg_ext_base (fg_km3 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2218)) (fg_ext_base (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2229)) (fg_ext_base (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2232))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2221)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2223))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (fg_km14 (U := [(0, false), (1, true), (6, true), (8, false), (9, true)]) (R := [(1, true), (9, true)]) hn hn1_6 hr1_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489 rfl (le_of_ble rfl) s_COVER_Q3_19_2224 rfl (le_of_ble rfl) s_COVER_Q3_19_2235 rfl (forall_mem_cons (f1Mem_of_cnf (v := 0) (c := false) hn rfl hr1_0 rfl (le_of_ble rfl) s_COVER_Q3_19_2219) (forall_mem_cons (f1Mem_of_cnf (v := 1) (c := true) hn rfl hr0_1 rfl (le_of_ble rfl) s_COVER_Q3_19_2218) (forall_mem_cons (f1Mem_of_cnf (v := 6) (c := true) hn rfl hr0_6 rfl (le_of_ble rfl) s_COVER_Q3_19_1489) (forall_mem_cons (f1Mem_of_cnf (v := 8) (c := false) hn rfl hr1_8 rfl (le_of_ble rfl) s_COVER_Q3_19_1976) (forall_mem_cons (f1Mem_of_cnf (v := 9) (c := true) hn rfl hr0_9 rfl (le_of_ble rfl) s_COVER_Q3_19_2227) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_98) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2224))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2226)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1976))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2227)) (fg_ext_base (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1489)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2229)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2232))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2226)) (fg_ext_base (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1976)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2224)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2224))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2227)) (fg_ext_base (fg_km4 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2227)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2224)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2224))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2229)) (fg_ext_base (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2232)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2224)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2224))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2226)) (fg_ext_base (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2227)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1976)) (fg_ext_base (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_COVER_Q3_19_1976))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2226)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2226)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1976)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1976))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2227)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2227)) (fg_ext_base (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2229)) (fg_ext_base (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2232))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_2237 : FcLB (evalCNF [[1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_200

theorem s_COVER_Q3_19_2238 : FcLB (evalCNF [[0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2237

theorem s_COVER_Q3_19_2239 : FcLB (evalCNF [[4], [5, 6], [5, 7], [7, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_922

theorem s_COVER_Q3_19_2240 : FcLB (evalCNF [[4, 8], [5, 6], [5, 7], [7, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2239

theorem s_COVER_Q3_19_2241 : FcLB (evalCNF [[0], [4, 8], [5, 6], [5, 7], [7, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2240

theorem s_COVER_Q3_19_2242 : FcLB (evalCNF [[0, 4], [4, 8], [5, 6], [5, 7], [7, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2243 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8], [5, 6], [5, 7], [7, 11]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_2241 s_COVER_Q3_19_2242

theorem s_COVER_Q3_19_2244 : FcLB (evalCNF [[0, 4], [4, 8], [5, 7], [7, 11], [0, 1, 2], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2243

theorem s_COVER_Q3_19_2245 : FcLB (evalCNF [[11], [0, 4], [4, 8], [0, 1, 2], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2209

theorem s_COVER_Q3_19_2246 : FcLB (evalCNF [[5], [11], [0, 4], [4, 8], [0, 1, 2], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2245

theorem s_COVER_Q3_19_2247 : FcLB (evalCNF [[1, 2], [1, 5], [9, 11], [2, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_2248 : FcLB (evalCNF [[4], [1, 2], [1, 5], [9, 11], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2247

theorem s_COVER_Q3_19_2249 : FcLB (evalCNF [[1], [4, 8], [9, 11], [2, 8, 9]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1381

end FcKernel.Certs
