import FcKernel.DagDescent
import FcKernel.Certs.COVER_Q3_19_c0
import FcKernel.Certs.COVER_Q3_19_c1
import FcKernel.Certs.COVER_Q3_19_c2
import FcKernel.Certs.COVER_Q3_19_c3

namespace FcKernel.Certs

theorem s_COVER_Q3_19_1000 : FcLB (evalCNF [[0, 2], [0, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1001 : FcLB (evalCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]]) 10 :=
  have hn : isNormCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 0 false = [[2], [4], [6, 9], [7, 10]] := rfl
  have hn0_0 : isNormCNF [[2], [4], [6, 9], [7, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 0 true = [[6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 2 false = [[0], [6, 9], [7, 10], [8, 9], [4, 8, 10]] := rfl
  have hn0_2 : isNormCNF [[0], [6, 9], [7, 10], [8, 9], [4, 8, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 2 true = [[0, 4], [6, 9], [7, 10], [4, 8, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [6, 9], [7, 10], [4, 8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 4 false = [[0], [6, 9], [7, 10], [8, 10], [2, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[0], [6, 9], [7, 10], [8, 10], [2, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 4 true = [[0, 2], [6, 9], [7, 10], [2, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [6, 9], [7, 10], [2, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 6 false = [[9], [0, 2], [0, 4], [7, 10], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[9], [0, 2], [0, 4], [7, 10], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 6 true = [[0, 2], [0, 4], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 4], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 7 false = [[10], [0, 2], [0, 4], [6, 9], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[10], [0, 2], [0, 4], [6, 9], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 7 true = [[0, 2], [0, 4], [6, 9], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 4], [6, 9], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 8 false = [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9], [7, 10]] := rfl
  have hn0_8 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9], [7, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 8 true = [[0, 2], [0, 4], [6, 9], [7, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [0, 4], [6, 9], [7, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 9 false = [[6], [0, 2], [0, 4], [2, 8], [7, 10], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[6], [0, 2], [0, 4], [2, 8], [7, 10], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 9 true = [[0, 2], [0, 4], [7, 10], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [0, 4], [7, 10], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 10 false = [[7], [0, 2], [0, 4], [4, 8], [6, 9], [2, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[7], [0, 2], [0, 4], [4, 8], [6, 9], [2, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] 10 true = [[0, 2], [0, 4], [6, 9], [2, 8, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 4], [6, 9], [2, 8, 9]] = true := rfl
  cnf_first_gate_ext (vs := [0, 2, 4, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977)) (fg_ext_base (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_985)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_861)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_987)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_867)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_8 rfl (le_of_ble rfl) s_COVER_Q3_19_883)) (fg_km13 (U := [(6, false), (7, false), (8, true), (9, true), (10, true)]) (R := [(9, true), (10, true)]) hn hn1_8 hr0_0 hr1_0 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883 rfl (le_of_ble rfl) s_COVER_Q3_19_978 rfl (le_of_ble rfl) s_COVER_Q3_19_991 rfl (forall_mem_cons (f1Mem_of_cnf (v := 6) (c := false) hn rfl hr1_6 rfl (le_of_ble rfl) s_COVER_Q3_19_861) (forall_mem_cons (f1Mem_of_cnf (v := 7) (c := false) hn rfl hr1_7 rfl (le_of_ble rfl) s_COVER_Q3_19_867) (forall_mem_cons (f1Mem_of_cnf (v := 8) (c := true) hn rfl hr0_8 rfl (le_of_ble rfl) s_COVER_Q3_19_883) (forall_mem_cons (f1Mem_of_cnf (v := 9) (c := true) hn rfl hr0_9 rfl (le_of_ble rfl) s_COVER_Q3_19_995) (forall_mem_cons (f1Mem_of_cnf (v := 10) (c := true) hn rfl hr0_10 rfl (le_of_ble rfl) s_COVER_Q3_19_999) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1000) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_995)) (fg_ext_base (fg_km4 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_995)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_999)) (fg_ext_base (fg_km4 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_999)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_978))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_974)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_977))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_980)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_983))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_985)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_985)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_861)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_861))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_985)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_985)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_861)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_861))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_985)) (fg_ext_base (fg_km4 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_995)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_861)) (fg_ext_base (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_COVER_Q3_19_861))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_985)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_985)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_861)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_861))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_987)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_987)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_867)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_867))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_987)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_987)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_867)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_867))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_987)) (fg_ext_base (fg_km4 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_999)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_867)) (fg_ext_base (fg_km1_d1 hn hr1_7 rfl (le_of_ble rfl) s_COVER_Q3_19_867))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_995)) (fg_ext_base (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_999)) (fg_ext_base (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_995)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_995)) (fg_ext_base (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_999)) (fg_ext_base (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_995))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1002 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 false = [[2], [4], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[2], [4], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 true = [[5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 false = [[0], [5, 6], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [5, 6], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 true = [[0, 4], [5, 6], [5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [5, 6], [5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[0], [5, 6], [5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0], [5, 6], [5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[0, 2], [5, 6], [5, 7], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [5, 6], [5, 7], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 false = [[6], [7], [0, 2], [0, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[6], [7], [0, 2], [0, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 2], [0, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[5], [0, 2], [0, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [0, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 2], [0, 4], [5, 7], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 4], [5, 7], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[5], [0, 2], [0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[5], [0, 2], [0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 2], [0, 4], [5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 4], [5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 2], [0, 4], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [0, 4], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[0, 2], [0, 4], [2, 8], [5, 6], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 2], [0, 4], [2, 8], [5, 6], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 2], [0, 4], [5, 6], [5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [0, 4], [5, 6], [5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[0, 2], [0, 4], [4, 8], [5, 6], [5, 7], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 2], [0, 4], [4, 8], [5, 6], [5, 7], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 2], [0, 4], [5, 6], [5, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 2], [0, 4], [5, 6], [5, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10]] = true := rfl
  cnf_first_gate_ext (vs := [0, 2, 4, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824)) (fg_ext_base (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825))) (forall_mem_cons (forall_bool2 (fg_km10_s0 hn hn0_0 hn0_5 hn1_0 hr0_0 hr1_0 hr0_5 hr1_5 rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825 rfl (le_of_ble rfl) s_COVER_Q3_19_853 rfl (le_of_ble rfl) s_COVER_Q3_19_194 rfl (le_of_ble rfl) s_COVER_Q3_19_854) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865)) (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_869)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_8 rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (fg_km11 hn hn1_8 hn1_0 hr0_0 hr1_0 hr1_8 hr0_8 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913 rfl (le_of_ble rfl) s_COVER_Q3_19_825 rfl (le_of_ble rfl) s_COVER_Q3_19_854 rfl (le_of_ble rfl) s_COVER_Q3_19_944) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km6 hn hn0_0 hr0_0 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_957 rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967)) (fg_ext_base (fg_km6 hn hn0_0 hr0_0 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_970 rfl (le_of_ble rfl) s_COVER_Q3_19_967)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971)) (fg_ext_base (fg_km4 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_825))) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_820)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_824))) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_831))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865)) (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_869)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (fg_ext_base (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km6 hn hn0_5 hr0_5 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_957 rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967)) (fg_ext_base (fg_km6 hn hn0_5 hr0_5 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_970 rfl (le_of_ble rfl) s_COVER_Q3_19_967)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_COVER_Q3_19_971)) (fg_km11 hn hn1_11 hn1_5 hr0_5 hr1_5 hr1_11 hr0_11 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971 rfl (le_of_ble rfl) s_COVER_Q3_19_853 rfl (le_of_ble rfl) s_COVER_Q3_19_972 rfl (le_of_ble rfl) s_COVER_Q3_19_1001) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_853))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_855)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_863))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_869)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_869))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_869)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_869))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_869)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_869))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_869)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_869))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967)) (fg_ext_base (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971)) (fg_ext_base (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967)) (fg_ext_base (fg_km5 hn hn1_10 hr1_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_957 rfl (le_of_ble rfl) s_COVER_Q3_19_954))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971)) (fg_ext_base (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971)) (fg_ext_base (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1003 : FcLB (evalCNF [[5, 6], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_798

theorem s_COVER_Q3_19_1004 : FcLB (evalCNF [[0], [5, 6], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1003

theorem s_COVER_Q3_19_1005 : FcLB (evalCNF [[0, 3], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_25 s_COVER_Q3_19_26

theorem s_COVER_Q3_19_1006 : FcLB (evalCNF [[0, 3], [7, 11], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1007 : FcLB (evalCNF [[0], [7, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_31

theorem s_COVER_Q3_19_1008 : FcLB (evalCNF [[0, 3], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1007

theorem s_COVER_Q3_19_1009 : FcLB (evalCNF [[5], [0, 3], [7, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1008

theorem s_COVER_Q3_19_1010 : FcLB (evalCNF [[0, 3], [5, 6], [7, 11], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_28 s_COVER_Q3_19_1006 s_COVER_Q3_19_34 s_COVER_Q3_19_1009 s_COVER_Q3_19_38

theorem s_COVER_Q3_19_1011 : FcLB (evalCNF [[0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1005 s_COVER_Q3_19_1010

theorem s_COVER_Q3_19_1012 : FcLB (evalCNF [[0, 3], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1011

theorem s_COVER_Q3_19_1013 : FcLB (evalCNF [[0, 3], [5, 6], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1012

theorem s_COVER_Q3_19_1014 : FcLB (evalCNF [[5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1003

theorem s_COVER_Q3_19_1015 : FcLB (evalCNF [[0, 2], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_157 s_COVER_Q3_19_158

theorem s_COVER_Q3_19_1016 : FcLB (evalCNF [[0, 2], [9, 11], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1017 : FcLB (evalCNF [[0], [9, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_163

theorem s_COVER_Q3_19_1018 : FcLB (evalCNF [[0, 2], [9, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1017

theorem s_COVER_Q3_19_1019 : FcLB (evalCNF [[8], [0, 2], [9, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1018

theorem s_COVER_Q3_19_1020 : FcLB (evalCNF [[0, 2], [8, 10], [9, 11], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_160 s_COVER_Q3_19_1016 s_COVER_Q3_19_166 s_COVER_Q3_19_1019 s_COVER_Q3_19_170

theorem s_COVER_Q3_19_1021 : FcLB (evalCNF [[0, 2], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1015 s_COVER_Q3_19_1020

theorem s_COVER_Q3_19_1022 : FcLB (evalCNF [[0, 2], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1021

theorem s_COVER_Q3_19_1023 : FcLB (evalCNF [[0, 2], [5, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1022

theorem s_COVER_Q3_19_1024 : FcLB (evalCNF [[3], [7, 10], [8, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_785

theorem s_COVER_Q3_19_1025 : FcLB (evalCNF [[2], [3], [7, 10], [8, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1024

theorem s_COVER_Q3_19_1026 : FcLB (evalCNF [[2, 8], [3, 7], [7, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1027 : FcLB (evalCNF [[0, 3], [3, 7], [7, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1028 : FcLB (evalCNF [[0, 2], [2, 8], [7, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1029 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1030 : FcLB (evalCNF [[0, 2], [0, 3], [3, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1031 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1032 : FcLB (evalCNF [[3, 7], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1033 : FcLB (evalCNF [[8], [3, 7], [7, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1032

theorem s_COVER_Q3_19_1034 : FcLB (evalCNF [[0], [8], [3, 7], [7, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1033

theorem s_COVER_Q3_19_1035 : FcLB (evalCNF [[7], [2, 8], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_144

theorem s_COVER_Q3_19_1036 : FcLB (evalCNF [[0], [7], [2, 8], [8, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1035

theorem s_COVER_Q3_19_1037 : FcLB (evalCNF [[0, 2], [2, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1038 : FcLB (evalCNF [[10], [0, 2], [2, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1037

theorem s_COVER_Q3_19_1039 : FcLB (evalCNF [[3], [10], [0, 2], [2, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1038

theorem s_COVER_Q3_19_1040 : FcLB (evalCNF [[0, 3], [3, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1041 : FcLB (evalCNF [[10], [0, 3], [3, 7]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1040

theorem s_COVER_Q3_19_1042 : FcLB (evalCNF [[2], [10], [0, 3], [3, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1041

theorem s_COVER_Q3_19_1043 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 0 false = [[2], [3], [7, 10], [8, 10]] := rfl
  have hn0_0 : isNormCNF [[2], [3], [7, 10], [8, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 0 true = [[2, 8], [3, 7], [7, 10], [8, 10]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 2 false = [[0], [8], [3, 7], [7, 10]] := rfl
  have hn0_2 : isNormCNF [[0], [8], [3, 7], [7, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 2 true = [[0, 3], [3, 7], [7, 10], [8, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [3, 7], [7, 10], [8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 3 false = [[0], [7], [2, 8], [8, 10]] := rfl
  have hn0_3 : isNormCNF [[0], [7], [2, 8], [8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 3 true = [[0, 2], [2, 8], [7, 10], [8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 8], [7, 10], [8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 7 false = [[3], [10], [0, 2], [2, 8]] := rfl
  have hn0_7 : isNormCNF [[3], [10], [0, 2], [2, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 7 true = [[0, 2], [0, 3], [2, 8], [8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 3], [2, 8], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 8 false = [[2], [10], [0, 3], [3, 7]] := rfl
  have hn0_8 : isNormCNF [[2], [10], [0, 3], [3, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 8 true = [[0, 2], [0, 3], [3, 7], [7, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [0, 3], [3, 7], [7, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 10 false = [[7], [8], [0, 2], [0, 3]] := rfl
  have hn0_10 : isNormCNF [[7], [8], [0, 2], [0, 3]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 7], [7, 10], [8, 10]] 10 true = [[0, 2], [0, 3], [2, 8], [3, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1025 rfl (le_of_ble rfl) s_COVER_Q3_19_1026) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1027) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1026) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1026)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1025 rfl (le_of_ble rfl) s_COVER_Q3_19_1026) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1028) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1026) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1026)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1025 rfl (le_of_ble rfl) s_COVER_Q3_19_1026) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1029) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1026) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1026)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1025 rfl (le_of_ble rfl) s_COVER_Q3_19_1026) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1030) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1026) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1026)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1025 rfl (le_of_ble rfl) s_COVER_Q3_19_1026) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1031) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1026) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1026)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1034 rfl (le_of_ble rfl) s_COVER_Q3_19_1027) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1028) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1027) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1027)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1034 rfl (le_of_ble rfl) s_COVER_Q3_19_1027) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1029) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1027) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1027)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1034 rfl (le_of_ble rfl) s_COVER_Q3_19_1027) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1030) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1027) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1027)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1034 rfl (le_of_ble rfl) s_COVER_Q3_19_1027) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1031) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1027) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1027)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1036 rfl (le_of_ble rfl) s_COVER_Q3_19_1028) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1029) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1028) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1028)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1036 rfl (le_of_ble rfl) s_COVER_Q3_19_1028) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1030) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1028) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1028)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1036 rfl (le_of_ble rfl) s_COVER_Q3_19_1028) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1031) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1028) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1028)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1039 rfl (le_of_ble rfl) s_COVER_Q3_19_1029) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1030) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1029) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1029)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1039 rfl (le_of_ble rfl) s_COVER_Q3_19_1029) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1031) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1029) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1029)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1042 rfl (le_of_ble rfl) s_COVER_Q3_19_1030) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1031) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1030) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1030)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1044 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 7], [8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1043

theorem s_COVER_Q3_19_1045 : FcLB (evalCNF [[0, 2], [0, 3], [3, 7], [8, 10], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1044

theorem s_COVER_Q3_19_1046 : FcLB (evalCNF [[6], [0, 2], [0, 3], [3, 7], [8, 10], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1045

theorem s_COVER_Q3_19_1047 : FcLB (evalCNF [[0, 2], [0, 3], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1022

theorem s_COVER_Q3_19_1048 : FcLB (evalCNF [[0, 2], [0, 3], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1021

theorem s_COVER_Q3_19_1049 : FcLB (evalCNF [[5], [0, 2], [0, 3], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1048

theorem s_COVER_Q3_19_1050 : FcLB (evalCNF [[0, 2], [0, 3], [8, 10], [2, 8, 9], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1045

theorem s_COVER_Q3_19_1051 : FcLB (evalCNF [[5, 6], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1052 : FcLB (evalCNF [[3], [5, 6], [6, 11], [8, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1051

theorem s_COVER_Q3_19_1053 : FcLB (evalCNF [[2], [3], [5, 6], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1052

theorem s_COVER_Q3_19_1054 : FcLB (evalCNF [[6, 11], [8, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1055 : FcLB (evalCNF [[5], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1054

theorem s_COVER_Q3_19_1056 : FcLB (evalCNF [[3, 5], [5, 6], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1055 s_COVER_Q3_19_1051

theorem s_COVER_Q3_19_1057 : FcLB (evalCNF [[2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1056

theorem s_COVER_Q3_19_1058 : FcLB (evalCNF [[0, 3], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1056

theorem s_COVER_Q3_19_1059 : FcLB (evalCNF [[5, 6], [6, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1060 : FcLB (evalCNF [[8], [5, 6], [6, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1059

theorem s_COVER_Q3_19_1061 : FcLB (evalCNF [[2, 8], [5, 6], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1060 s_COVER_Q3_19_1051

theorem s_COVER_Q3_19_1062 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [6, 11], [8, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1061

theorem s_COVER_Q3_19_1063 : FcLB (evalCNF [[2], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1054

theorem s_COVER_Q3_19_1064 : FcLB (evalCNF [[0, 2], [2, 8], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1063 s_COVER_Q3_19_136

theorem s_COVER_Q3_19_1065 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [6, 11], [8, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1064

theorem s_COVER_Q3_19_1066 : FcLB (evalCNF [[2, 8], [8, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1067 : FcLB (evalCNF [[0], [2, 8], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1066

theorem s_COVER_Q3_19_1068 : FcLB (evalCNF [[0, 2], [2, 8], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1069 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [8, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1067 s_COVER_Q3_19_1068

theorem s_COVER_Q3_19_1070 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 5], [8, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1069

theorem s_COVER_Q3_19_1071 : FcLB (evalCNF [[3], [5, 6], [6, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1059

theorem s_COVER_Q3_19_1072 : FcLB (evalCNF [[0, 3], [3, 5], [5, 6], [6, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1071 s_COVER_Q3_19_4

theorem s_COVER_Q3_19_1073 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6], [6, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1072

theorem s_COVER_Q3_19_1074 : FcLB (evalCNF [[3, 5], [5, 6], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1075 : FcLB (evalCNF [[0], [3, 5], [5, 6], [6, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1074

theorem s_COVER_Q3_19_1076 : FcLB (evalCNF [[0, 3], [3, 5], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1077 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1075 s_COVER_Q3_19_1076

theorem s_COVER_Q3_19_1078 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1077

theorem s_COVER_Q3_19_1079 : FcLB (evalCNF [[0, 2], [2, 8], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1080 : FcLB (evalCNF [[3], [0, 2], [2, 8], [8, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1079

theorem s_COVER_Q3_19_1081 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 5], [8, 10]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1080 s_COVER_Q3_19_1029

theorem s_COVER_Q3_19_1082 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1081

theorem s_COVER_Q3_19_1083 : FcLB (evalCNF [[8], [3, 5], [5, 6], [6, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_4

theorem s_COVER_Q3_19_1084 : FcLB (evalCNF [[0], [8], [3, 5], [5, 6], [6, 11], [10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1083

theorem s_COVER_Q3_19_1085 : FcLB (evalCNF [[5], [2, 8], [6, 11], [8, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136

theorem s_COVER_Q3_19_1086 : FcLB (evalCNF [[0], [5], [2, 8], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1085

theorem s_COVER_Q3_19_1087 : FcLB (evalCNF [[6], [0, 2], [2, 8], [8, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1068

theorem s_COVER_Q3_19_1088 : FcLB (evalCNF [[3], [6], [0, 2], [2, 8], [8, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1087

theorem s_COVER_Q3_19_1089 : FcLB (evalCNF [[11], [0, 2], [0, 3], [2, 8], [8, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1029

theorem s_COVER_Q3_19_1090 : FcLB (evalCNF [[5], [11], [0, 2], [0, 3], [2, 8], [8, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1089

theorem s_COVER_Q3_19_1091 : FcLB (evalCNF [[10], [0, 3], [3, 5], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1076

theorem s_COVER_Q3_19_1092 : FcLB (evalCNF [[2], [10], [0, 3], [3, 5], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1091

theorem s_COVER_Q3_19_1093 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1094 : FcLB (evalCNF [[11], [0, 2], [0, 3], [3, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1093

theorem s_COVER_Q3_19_1095 : FcLB (evalCNF [[8], [11], [0, 2], [0, 3], [3, 5], [5, 6]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1094

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1096 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]]) 11 :=
  have hn : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 0 false = [[2], [3], [5, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hn0_0 : isNormCNF [[2], [3], [5, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 0 true = [[2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 2 false = [[0], [8], [3, 5], [5, 6], [6, 11], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [8], [3, 5], [5, 6], [6, 11], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 2 true = [[0, 3], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 3 false = [[0], [5], [2, 8], [6, 11], [8, 10], [10, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [5], [2, 8], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 3 true = [[0, 2], [2, 8], [5, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 8], [5, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 5 false = [[3], [6], [0, 2], [2, 8], [8, 10], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [0, 2], [2, 8], [8, 10], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 5 true = [[0, 2], [0, 3], [2, 8], [6, 11], [8, 10], [10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 3], [2, 8], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 6 false = [[5], [11], [0, 2], [0, 3], [2, 8], [8, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 2], [0, 3], [2, 8], [8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 6 true = [[0, 2], [0, 3], [2, 8], [3, 5], [8, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 5], [8, 10], [10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 8 false = [[2], [10], [0, 3], [3, 5], [5, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [10], [0, 3], [3, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 8 true = [[0, 2], [0, 3], [3, 5], [5, 6], [6, 11], [10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [0, 3], [3, 5], [5, 6], [6, 11], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 10 false = [[8], [11], [0, 2], [0, 3], [3, 5], [5, 6]] := rfl
  have hn0_10 : isNormCNF [[8], [11], [0, 2], [0, 3], [3, 5], [5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 10 true = [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 11 false = [[6], [10], [0, 2], [0, 3], [2, 8], [3, 5]] := rfl
  have hn0_11 : isNormCNF [[6], [10], [0, 2], [0, 3], [2, 8], [3, 5]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 11 true = [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1053 rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1053 rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1053 rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1053 rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1053 rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1073) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1053 rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1078) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1053 rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1082) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1057)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1084 rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1084 rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1084 rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1084 rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1073) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1084 rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1078) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1084 rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1082) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1086 rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1086 rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1086 rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1073) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1086 rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1078) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1086 rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1082) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1062)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1088 rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1088 rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1073) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1088 rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1078) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1088 rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1082) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1065)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1090 rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1073) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1090 rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1078) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1090 rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1082) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1092 rfl (le_of_ble rfl) s_COVER_Q3_19_1073) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1078) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1073) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1073)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1092 rfl (le_of_ble rfl) s_COVER_Q3_19_1073) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1082) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1073) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1073)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1095 rfl (le_of_ble rfl) s_COVER_Q3_19_1078) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1082) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1078) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1078)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1097 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1096

theorem s_COVER_Q3_19_1098 : FcLB (evalCNF [[5, 6], [6, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1099 : FcLB (evalCNF [[3], [5, 6], [6, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1098

theorem s_COVER_Q3_19_1100 : FcLB (evalCNF [[2], [3], [5, 6], [6, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1099

theorem s_COVER_Q3_19_1101 : FcLB (evalCNF [[2, 9], [3, 5], [5, 6], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1102 : FcLB (evalCNF [[0, 3], [3, 5], [5, 6], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1103 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1104 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1105 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1106 : FcLB (evalCNF [[9], [3, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_18

theorem s_COVER_Q3_19_1107 : FcLB (evalCNF [[0], [9], [3, 5], [5, 6]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1106

theorem s_COVER_Q3_19_1108 : FcLB (evalCNF [[2, 9], [6, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1109 : FcLB (evalCNF [[5], [2, 9], [6, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1108

theorem s_COVER_Q3_19_1110 : FcLB (evalCNF [[0], [5], [2, 9], [6, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1109

theorem s_COVER_Q3_19_1111 : FcLB (evalCNF [[6], [0, 2], [2, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_847

theorem s_COVER_Q3_19_1112 : FcLB (evalCNF [[3], [6], [0, 2], [2, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1111

theorem s_COVER_Q3_19_1113 : FcLB (evalCNF [[0, 2], [0, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1114 : FcLB (evalCNF [[9], [0, 2], [0, 3]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1113

theorem s_COVER_Q3_19_1115 : FcLB (evalCNF [[5], [9], [0, 2], [0, 3]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1114

theorem s_COVER_Q3_19_1116 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 0 false = [[2], [3], [5, 6], [6, 9]] := rfl
  have hn0_0 : isNormCNF [[2], [3], [5, 6], [6, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 0 true = [[2, 9], [3, 5], [5, 6], [6, 9]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 2 false = [[0], [9], [3, 5], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[0], [9], [3, 5], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 2 true = [[0, 3], [3, 5], [5, 6], [6, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [3, 5], [5, 6], [6, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 3 false = [[0], [5], [2, 9], [6, 9]] := rfl
  have hn0_3 : isNormCNF [[0], [5], [2, 9], [6, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 3 true = [[0, 2], [2, 9], [5, 6], [6, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 9], [5, 6], [6, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 5 false = [[3], [6], [0, 2], [2, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [0, 2], [2, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 5 true = [[0, 2], [0, 3], [2, 9], [6, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 3], [2, 9], [6, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 6 false = [[5], [9], [0, 2], [0, 3]] := rfl
  have hn0_6 : isNormCNF [[5], [9], [0, 2], [0, 3]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 6 true = [[0, 2], [0, 3], [2, 9], [3, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 3], [2, 9], [3, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 9 false = [[2], [6], [0, 3], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[2], [6], [0, 3], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 9 true = [[0, 2], [0, 3], [3, 5], [5, 6]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [0, 3], [3, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1100 rfl (le_of_ble rfl) s_COVER_Q3_19_1101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1102) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1101) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1100 rfl (le_of_ble rfl) s_COVER_Q3_19_1101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1103) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1101) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1100 rfl (le_of_ble rfl) s_COVER_Q3_19_1101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1104) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1101) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1100 rfl (le_of_ble rfl) s_COVER_Q3_19_1101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1105) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1101) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1100 rfl (le_of_ble rfl) s_COVER_Q3_19_1101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1093) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1101) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1101)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1107 rfl (le_of_ble rfl) s_COVER_Q3_19_1102) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1103) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1102) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1107 rfl (le_of_ble rfl) s_COVER_Q3_19_1102) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1104) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1102) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1107 rfl (le_of_ble rfl) s_COVER_Q3_19_1102) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1105) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1102) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1107 rfl (le_of_ble rfl) s_COVER_Q3_19_1102) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1093) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1102) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1102)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1110 rfl (le_of_ble rfl) s_COVER_Q3_19_1103) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1104) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1103) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1103)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1110 rfl (le_of_ble rfl) s_COVER_Q3_19_1103) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1105) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1103) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1103)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1110 rfl (le_of_ble rfl) s_COVER_Q3_19_1103) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1093) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1103) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1103)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1112 rfl (le_of_ble rfl) s_COVER_Q3_19_1104) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1105) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1104) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1112 rfl (le_of_ble rfl) s_COVER_Q3_19_1104) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1093) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1104) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1104)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1115 rfl (le_of_ble rfl) s_COVER_Q3_19_1105) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1093) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1105) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1105)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1117 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1116

theorem s_COVER_Q3_19_1118 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1117

theorem s_COVER_Q3_19_1119 : FcLB (evalCNF [[10], [0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1118

theorem s_COVER_Q3_19_1120 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1012

theorem s_COVER_Q3_19_1121 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1096

theorem s_COVER_Q3_19_1122 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1011

theorem s_COVER_Q3_19_1123 : FcLB (evalCNF [[8], [0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1122

theorem s_COVER_Q3_19_1124 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1117

theorem s_COVER_Q3_19_1125 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1124

theorem s_COVER_Q3_19_1126 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [8, 9], [8, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_797

theorem s_COVER_Q3_19_1127 : FcLB (evalCNF [[0], [5, 6], [6, 9], [7, 10], [8, 9], [8, 10], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1126

theorem s_COVER_Q3_19_1128 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [5, 6], [6, 9], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1116

theorem s_COVER_Q3_19_1129 : FcLB (evalCNF [[10], [0, 2], [0, 3], [2, 9], [5, 6], [6, 9], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1128

theorem s_COVER_Q3_19_1130 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 10]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_873 s_COVER_Q3_19_782

theorem s_COVER_Q3_19_1131 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [8, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1130

theorem s_COVER_Q3_19_1132 : FcLB (evalCNF [[0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1131

theorem s_COVER_Q3_19_1133 : FcLB (evalCNF [[0, 3], [7, 10], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1134 : FcLB (evalCNF [[0], [7, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_463

theorem s_COVER_Q3_19_1135 : FcLB (evalCNF [[0, 3], [7, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1134

theorem s_COVER_Q3_19_1136 : FcLB (evalCNF [[5], [0, 3], [7, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1135

theorem s_COVER_Q3_19_1137 : FcLB (evalCNF [[0, 3], [5, 6], [7, 10], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_692 s_COVER_Q3_19_1133 s_COVER_Q3_19_694 s_COVER_Q3_19_1136 s_COVER_Q3_19_471

theorem s_COVER_Q3_19_1138 : FcLB (evalCNF [[0, 3], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1137

theorem s_COVER_Q3_19_1139 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1138

theorem s_COVER_Q3_19_1140 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]]) 12 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1127 s_COVER_Q3_19_1129 s_COVER_Q3_19_1132 s_COVER_Q3_19_1139 s_COVER_Q3_19_1138

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1141 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 false = [[2], [3], [5, 6], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[2], [3], [5, 6], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 true = [[5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 false = [[0], [5, 6], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [5, 6], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 true = [[0, 3], [5, 6], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [5, 6], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 false = [[0], [5, 6], [5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [5, 6], [5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 true = [[0, 2], [5, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [5, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 false = [[6], [0, 2], [0, 3], [3, 7], [8, 10], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 2], [0, 3], [3, 7], [8, 10], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 2], [0, 3], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 3], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 false = [[5], [0, 2], [0, 3], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [0, 3], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 2], [0, 3], [8, 10], [2, 8, 9], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 3], [8, 10], [2, 8, 9], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 false = [[0, 2], [0, 3], [3, 5], [5, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 2], [0, 3], [3, 5], [5, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 8 false = [[10], [0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[10], [0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 2], [0, 3], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [0, 3], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 false = [[0, 2], [0, 3], [2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 2], [0, 3], [2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 2], [0, 3], [5, 6], [8, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 false = [[8], [0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[8], [0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 2], [0, 3], [5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 3], [5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1120) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121) (fg_km4 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1125) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km4 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1014)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1004) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1013)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_827) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1023)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1046) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1047)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1049) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1050)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1120) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1120) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1120) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1120)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1125) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1125)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1142 : FcLB (evalCNF [[0, 2], [2, 8], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1044

theorem s_COVER_Q3_19_1143 : FcLB (evalCNF [[3, 7], [4, 10], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1144 : FcLB (evalCNF [[0], [3, 7], [4, 10], [7, 10]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1143

theorem s_COVER_Q3_19_1145 : FcLB (evalCNF [[3, 7], [4, 10], [7, 10], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1146 : FcLB (evalCNF [[0, 2], [3, 7], [4, 10], [7, 10], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1144 s_COVER_Q3_19_1145

theorem s_COVER_Q3_19_1147 : FcLB (evalCNF [[3, 7], [4, 10], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1148 : FcLB (evalCNF [[0, 2], [4, 10], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1149 : FcLB (evalCNF [[3], [4, 10]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_939

theorem s_COVER_Q3_19_1150 : FcLB (evalCNF [[3, 7], [4, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1149

theorem s_COVER_Q3_19_1151 : FcLB (evalCNF [[0], [3, 7], [4, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1150

theorem s_COVER_Q3_19_1152 : FcLB (evalCNF [[0], [4, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_939

theorem s_COVER_Q3_19_1153 : FcLB (evalCNF [[0, 2], [4, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1152

theorem s_COVER_Q3_19_1154 : FcLB (evalCNF [[3], [0, 2], [4, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1153

theorem s_COVER_Q3_19_1155 : FcLB (evalCNF [[0], [3], [4, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1149

theorem s_COVER_Q3_19_1156 : FcLB (evalCNF [[0, 2], [3, 7], [4, 10], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1147 s_COVER_Q3_19_1148 s_COVER_Q3_19_1151 s_COVER_Q3_19_1154 s_COVER_Q3_19_1155

theorem s_COVER_Q3_19_1157 : FcLB (evalCNF [[0, 2], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1146 s_COVER_Q3_19_1156

theorem s_COVER_Q3_19_1158 : FcLB (evalCNF [[0, 2], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1157

theorem s_COVER_Q3_19_1159 : FcLB (evalCNF [[0, 2], [3, 7], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1142 s_COVER_Q3_19_1158

theorem s_COVER_Q3_19_1160 : FcLB (evalCNF [[6], [0, 2], [3, 7], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1159

theorem s_COVER_Q3_19_1161 : FcLB (evalCNF [[0, 2], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1021

theorem s_COVER_Q3_19_1162 : FcLB (evalCNF [[0, 2], [9, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_852 s_COVER_Q3_19_1161

theorem s_COVER_Q3_19_1163 : FcLB (evalCNF [[0, 2], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1162

theorem s_COVER_Q3_19_1164 : FcLB (evalCNF [[5], [0, 2], [9, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1162

theorem s_COVER_Q3_19_1165 : FcLB (evalCNF [[0, 2], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1159

theorem s_COVER_Q3_19_1166 : FcLB (evalCNF [[3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_813

theorem s_COVER_Q3_19_1167 : FcLB (evalCNF [[3, 5], [5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1166

theorem s_COVER_Q3_19_1168 : FcLB (evalCNF [[0], [3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1166

theorem s_COVER_Q3_19_1169 : FcLB (evalCNF [[3, 5], [5, 6], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_498

theorem s_COVER_Q3_19_1170 : FcLB (evalCNF [[5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_813

theorem s_COVER_Q3_19_1171 : FcLB (evalCNF [[0, 2], [5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1170

theorem s_COVER_Q3_19_1172 : FcLB (evalCNF [[0, 2], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_864

theorem s_COVER_Q3_19_1173 : FcLB (evalCNF [[0, 2], [9, 11], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_851

theorem s_COVER_Q3_19_1174 : FcLB (evalCNF [[5], [0, 2], [9, 11], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1173

theorem s_COVER_Q3_19_1175 : FcLB (evalCNF [[3, 4], [3, 5], [10, 11], [4, 8, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1176 : FcLB (evalCNF [[2], [3, 4], [3, 5], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1175

theorem s_COVER_Q3_19_1177 : FcLB (evalCNF [[3], [2, 8], [10, 11], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_550

theorem s_COVER_Q3_19_1178 : FcLB (evalCNF [[2, 8], [3, 5], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1177

theorem s_COVER_Q3_19_1179 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8], [10, 11], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_993 s_COVER_Q3_19_856

theorem s_COVER_Q3_19_1180 : FcLB (evalCNF [[5], [0, 2], [0, 4], [2, 8], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1179

theorem s_COVER_Q3_19_1181 : FcLB (evalCNF [[3, 5], [10, 11], [0, 3, 4], [4, 8, 10]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1182 : FcLB (evalCNF [[8], [3, 5], [10, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_517

theorem s_COVER_Q3_19_1183 : FcLB (evalCNF [[0], [8], [3, 5], [10, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1182

theorem s_COVER_Q3_19_1184 : FcLB (evalCNF [[0, 2], [2, 8], [10, 11], [0, 3, 4], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1179

theorem s_COVER_Q3_19_1185 : FcLB (evalCNF [[0, 2], [2, 8], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1186 : FcLB (evalCNF [[3], [0, 2], [2, 8], [4, 8]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1185

theorem s_COVER_Q3_19_1187 : FcLB (evalCNF [[0, 2], [2, 8], [4, 8], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1188 : FcLB (evalCNF [[0, 2], [2, 8], [3, 5], [4, 8], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1186 s_COVER_Q3_19_1187

theorem s_COVER_Q3_19_1189 : FcLB (evalCNF [[11], [0, 2], [2, 8], [3, 5], [4, 8], [0, 3, 4]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1188

theorem s_COVER_Q3_19_1190 : FcLB (evalCNF [[0, 2], [2, 8], [3, 5], [0, 3, 4], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1081

theorem s_COVER_Q3_19_1191 : FcLB (evalCNF [[0, 2], [2, 8], [10, 11], [4, 8, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1192 : FcLB (evalCNF [[3], [0, 2], [2, 8], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1191

theorem s_COVER_Q3_19_1193 : FcLB (evalCNF [[3, 5], [4, 10], [10, 11], [0, 3, 4]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1194 : FcLB (evalCNF [[2], [3, 5], [4, 10], [10, 11], [0, 3, 4]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1193

theorem s_COVER_Q3_19_1195 : FcLB (evalCNF [[0, 2], [3, 5], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1196 : FcLB (evalCNF [[10], [0, 2], [3, 5], [0, 3, 4]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1195

theorem s_COVER_Q3_19_1197 : FcLB (evalCNF [[0, 2], [3, 5], [10, 11], [0, 3, 4]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1196

theorem s_COVER_Q3_19_1198 : FcLB (evalCNF [[0, 2], [2, 8], [3, 5], [0, 3, 4]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1199 : FcLB (evalCNF [[10], [0, 2], [2, 8], [3, 5], [0, 3, 4]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1198

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1200 : FcLB (evalCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]]) 10 :=
  have hn : isNormCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 0 false = [[2], [3, 4], [3, 5], [10, 11], [4, 8, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 0 true = [[2, 8], [3, 5], [10, 11], [4, 8, 10]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 2 false = [[0], [8], [3, 5], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [8], [3, 5], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 2 true = [[3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 3 false = [[5], [0, 2], [0, 4], [2, 8], [10, 11], [4, 8, 10]] := rfl
  have hn0_3 : isNormCNF [[5], [0, 2], [0, 4], [2, 8], [10, 11], [4, 8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 3 true = [[0, 2], [2, 8], [10, 11], [4, 8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 8], [10, 11], [4, 8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 4 false = [[0, 2], [0, 3], [2, 8], [3, 5], [8, 10], [10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 5], [8, 10], [10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 4 true = [[0, 2], [2, 8], [3, 5], [10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [2, 8], [3, 5], [10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 5 false = [[3], [0, 2], [2, 8], [10, 11], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[3], [0, 2], [2, 8], [10, 11], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 5 true = [[0, 2], [2, 8], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [2, 8], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 8 false = [[2], [3, 5], [4, 10], [10, 11], [0, 3, 4]] := rfl
  have hn0_8 : isNormCNF [[2], [3, 5], [4, 10], [10, 11], [0, 3, 4]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 8 true = [[0, 2], [3, 5], [10, 11], [0, 3, 4]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [3, 5], [10, 11], [0, 3, 4]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 10 false = [[11], [0, 2], [2, 8], [3, 5], [4, 8], [0, 3, 4]] := rfl
  have hn0_10 : isNormCNF [[11], [0, 2], [2, 8], [3, 5], [4, 8], [0, 3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 10 true = [[0, 2], [2, 8], [3, 5], [0, 3, 4]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [2, 8], [3, 5], [0, 3, 4]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 11 false = [[10], [0, 2], [2, 8], [3, 5], [0, 3, 4]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 2], [2, 8], [3, 5], [0, 3, 4]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [2, 8], [3, 5], [10, 11], [0, 3, 4], [4, 8, 10]] 11 true = [[0, 2], [2, 8], [3, 5], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [2, 8], [3, 5], [0, 3, 4], [4, 8, 10]] = true := rfl
  cnf_first_gate_ext (vs := [0, 2, 3, 4, 5, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1176)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1178))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km4 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (fg_km13 (U := [(3, true), (4, true), (5, false), (10, true), (11, false)]) (R := [(3, true), (10, true)]) hn hn1_4 hr0_2 hr1_2 hr1_4 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070 rfl (le_of_ble rfl) s_COVER_Q3_19_1181 rfl (le_of_ble rfl) s_COVER_Q3_19_1183 rfl (forall_mem_cons (f1Mem_of_cnf (v := 3) (c := true) hn rfl hr0_3 rfl (le_of_ble rfl) s_COVER_Q3_19_1180) (forall_mem_cons (f1Mem_of_cnf (v := 4) (c := true) hn rfl hr0_4 rfl (le_of_ble rfl) s_COVER_Q3_19_1070) (forall_mem_cons (f1Mem_of_cnf (v := 5) (c := false) hn rfl hr1_5 rfl (le_of_ble rfl) s_COVER_Q3_19_1184) (forall_mem_cons (f1Mem_of_cnf (v := 10) (c := true) hn rfl hr0_10 rfl (le_of_ble rfl) s_COVER_Q3_19_1189) (forall_mem_cons (f1Mem_of_cnf (v := 11) (c := false) hn rfl hr1_11 rfl (le_of_ble rfl) s_COVER_Q3_19_1190) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1037) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1192)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1184)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1194)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1197)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1189)) (fg_ext_base (fg_km4 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1189)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1199)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1190)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1181))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (fg_ext_base (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km3 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km2_d1 hn hr1_5 rfl (le_of_ble rfl) s_COVER_Q3_19_1184))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1194)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1197))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1189)) (fg_ext_base (fg_km3 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1180)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1199)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1190))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1192)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1184))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1194)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1197))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1189)) (fg_ext_base (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1070)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1199)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1190))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1192)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1192)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1184)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1184))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1192)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1192)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1184)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1184))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1192)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1192)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1184)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1184))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1194)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1194)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1197)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1197))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1194)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1194)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1197)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1197))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1189)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1189)) (fg_ext_base (fg_km3 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1189)) (fg_ext_base (fg_km2_d1 hn hr1_11 rfl (le_of_ble rfl) s_COVER_Q3_19_1190))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1201 : FcLB (evalCNF [[0, 2], [3, 5], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1200

theorem s_COVER_Q3_19_1202 : FcLB (evalCNF [[2], [3, 4], [3, 5], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_22

theorem s_COVER_Q3_19_1203 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_850

theorem s_COVER_Q3_19_1204 : FcLB (evalCNF [[5], [0, 2], [0, 4], [2, 9], [4, 10], [10, 11], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1203

theorem s_COVER_Q3_19_1205 : FcLB (evalCNF [[5], [4, 10], [6, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_545

theorem s_COVER_Q3_19_1206 : FcLB (evalCNF [[3, 5], [4, 10], [5, 6], [6, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1205 s_COVER_Q3_19_3

theorem s_COVER_Q3_19_1207 : FcLB (evalCNF [[3, 5], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1206

theorem s_COVER_Q3_19_1208 : FcLB (evalCNF [[2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1207

theorem s_COVER_Q3_19_1209 : FcLB (evalCNF [[2, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_551

theorem s_COVER_Q3_19_1210 : FcLB (evalCNF [[6], [2, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1209

theorem s_COVER_Q3_19_1211 : FcLB (evalCNF [[2, 9], [5, 6], [10, 11], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_805 s_COVER_Q3_19_508 s_COVER_Q3_19_809 s_COVER_Q3_19_1210 s_COVER_Q3_19_811

theorem s_COVER_Q3_19_1212 : FcLB (evalCNF [[2, 9], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1211

theorem s_COVER_Q3_19_1213 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1212

theorem s_COVER_Q3_19_1214 : FcLB (evalCNF [[0, 2], [2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]]) 12 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1202 s_COVER_Q3_19_1204 s_COVER_Q3_19_1208 s_COVER_Q3_19_1213 s_COVER_Q3_19_1212

theorem s_COVER_Q3_19_1215 : FcLB (evalCNF [[0, 2], [2, 8], [3, 5], [5, 6], [6, 11], [10, 11], [0, 3, 4], [4, 8, 10]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1096

theorem s_COVER_Q3_19_1216 : FcLB (evalCNF [[3, 5], [4, 8], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1217 : FcLB (evalCNF [[0, 2], [4, 8], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1218 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_Q3_19_1219 : FcLB (evalCNF [[4, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1218

theorem s_COVER_Q3_19_1220 : FcLB (evalCNF [[3], [4, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1219

theorem s_COVER_Q3_19_1221 : FcLB (evalCNF [[3, 5], [4, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1220

theorem s_COVER_Q3_19_1222 : FcLB (evalCNF [[0], [3, 5], [4, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1221

theorem s_COVER_Q3_19_1223 : FcLB (evalCNF [[0], [4, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1219

theorem s_COVER_Q3_19_1224 : FcLB (evalCNF [[0, 2], [4, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1223

theorem s_COVER_Q3_19_1225 : FcLB (evalCNF [[3], [0, 2], [4, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1224

theorem s_COVER_Q3_19_1226 : FcLB (evalCNF [[0], [3], [4, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1220

theorem s_COVER_Q3_19_1227 : FcLB (evalCNF [[0, 2], [3, 5], [4, 8], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1216 s_COVER_Q3_19_1217 s_COVER_Q3_19_1222 s_COVER_Q3_19_1225 s_COVER_Q3_19_1226

theorem s_COVER_Q3_19_1228 : FcLB (evalCNF [[0, 2], [3, 5], [4, 8], [0, 3, 4], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1188 s_COVER_Q3_19_1227

theorem s_COVER_Q3_19_1229 : FcLB (evalCNF [[0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1228

theorem s_COVER_Q3_19_1230 : FcLB (evalCNF [[11], [0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1229

theorem s_COVER_Q3_19_1231 : FcLB (evalCNF [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1124

theorem s_COVER_Q3_19_1232 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6], [6, 9], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1116

theorem s_COVER_Q3_19_1233 : FcLB (evalCNF [[0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1232

theorem s_COVER_Q3_19_1234 : FcLB (evalCNF [[10], [0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1233

theorem s_COVER_Q3_19_1235 : FcLB (evalCNF [[0, 2], [3, 5], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1228

theorem s_COVER_Q3_19_1236 : FcLB (evalCNF [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1235

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1237 : FcLB (evalCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 0 false = [[2], [3, 4], [3, 5], [5, 6], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 0 true = [[3, 5], [5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 2 false = [[0], [3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 2 true = [[3, 5], [5, 6], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [5, 6], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 3 false = [[5], [0, 2], [0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[5], [0, 2], [0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 3 true = [[0, 2], [5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 4 false = [[0, 2], [0, 3], [3, 5], [5, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 2], [0, 3], [3, 5], [5, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 4 true = [[0, 2], [3, 5], [5, 6], [10, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [3, 5], [5, 6], [10, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 5 false = [[3], [6], [0, 2], [10, 11], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [0, 2], [10, 11], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 5 true = [[0, 2], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 6 false = [[5], [0, 2], [9, 11], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [9, 11], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 6 true = [[0, 2], [3, 5], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [3, 5], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 8 false = [[0, 2], [2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 2], [2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 8 true = [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 9 false = [[0, 2], [2, 8], [3, 5], [5, 6], [6, 11], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[0, 2], [2, 8], [3, 5], [5, 6], [6, 11], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 9 true = [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 10 false = [[11], [0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 10 true = [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 11 false = [[10], [0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 11 true = [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1167)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1169)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_865) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1171)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km3 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1174) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1097) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1236)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1174) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1201) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215) (fg_km4 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1231) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1236) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1172)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1174) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1174) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1201) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1174) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1174) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1201) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1174) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1174) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1201) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1174) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1174) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1201) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1201)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1236)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1236)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1231) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1231)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1238 : FcLB (evalCNF [[2, 9], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_944

theorem s_COVER_Q3_19_1239 : FcLB (evalCNF [[4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_23

theorem s_COVER_Q3_19_1240 : FcLB (evalCNF [[5, 6], [7, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1241 : FcLB (evalCNF [[2, 9], [7, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1242 : FcLB (evalCNF [[9], [5, 6], [7, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_33

theorem s_COVER_Q3_19_1243 : FcLB (evalCNF [[2], [7, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_31

theorem s_COVER_Q3_19_1244 : FcLB (evalCNF [[2, 9], [7, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1243

theorem s_COVER_Q3_19_1245 : FcLB (evalCNF [[6], [2, 9], [7, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1244

theorem s_COVER_Q3_19_1246 : FcLB (evalCNF [[9], [7, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_31

theorem s_COVER_Q3_19_1247 : FcLB (evalCNF [[6], [9], [7, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1246

theorem s_COVER_Q3_19_1248 : FcLB (evalCNF [[2, 9], [5, 6], [7, 11], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1240 s_COVER_Q3_19_1241 s_COVER_Q3_19_1242 s_COVER_Q3_19_1245 s_COVER_Q3_19_1247

theorem s_COVER_Q3_19_1249 : FcLB (evalCNF [[2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_925 s_COVER_Q3_19_1248

end FcKernel.Certs
