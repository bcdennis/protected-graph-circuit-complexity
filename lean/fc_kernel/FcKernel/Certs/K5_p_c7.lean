import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c5
import FcKernel.Certs.K5_p_c6

namespace FcKernel.Certs

set_option maxHeartbeats 4000000 in
theorem s_K5_p_1750 : FcLB (evalCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]]) 13 :=
  have hn : isNormCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 0 false = [[8], [2, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[8], [2, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 0 true = [[2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 1 false = [[0, 8], [2, 9, 12], [8, 11, 14], [9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [2, 9, 12], [8, 11, 14], [9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 1 true = [[0, 8], [2, 9, 12], [8, 11, 14], [3, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 9, 12], [8, 11, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 2 false = [[0, 8], [9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 2 true = [[0, 8], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 3 false = [[0, 8], [2, 9, 12], [8, 11, 14], [10, 12, 14], [1, 9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 8], [2, 9, 12], [8, 11, 14], [10, 12, 14], [1, 9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 3 true = [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 8 false = [[0], [11, 14], [2, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [11, 14], [2, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 8 true = [[2, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 9 false = [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [3, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 9 true = [[0, 8], [8, 11, 14], [3, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [8, 11, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 10 false = [[0, 8], [1, 9, 11], [2, 9, 12], [3, 12, 14], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [1, 9, 11], [2, 9, 12], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 10 true = [[0, 8], [2, 9, 12], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [2, 9, 12], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 11 false = [[0, 8], [8, 14], [1, 9, 10], [2, 9, 12], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [8, 14], [1, 9, 10], [2, 9, 12], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 11 true = [[0, 8], [2, 9, 12], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [2, 9, 12], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 12 false = [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [1, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [1, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 12 true = [[0, 8], [8, 11, 14], [1, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [8, 11, 14], [1, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 14 false = [[0, 8], [8, 11], [2, 9, 12], [3, 10, 12], [1, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 8], [8, 11], [2, 9, 12], [3, 10, 12], [1, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] 14 true = [[0, 8], [2, 9, 12], [1, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [2, 9, 12], [1, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1724) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1724) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1724) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1724) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1724) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1724) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1724) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1724) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1722) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1724) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1724)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1735) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1727) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1736)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1727) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1742) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1727) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1743) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1727) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1727)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1733) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1733) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1733) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1736)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1733) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1733) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1733) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1729) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1733) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1733)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1735) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1735) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1735) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1742) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1735) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1735) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1743) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1735) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1735) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1749)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1742) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1743) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1726) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1726)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1742) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1736)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1736)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1743) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1736)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1736) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1736)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1742) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1742) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1742) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1742) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1743) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1742) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1742) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1742)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1743) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1620) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1620)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1743) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1743) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1743)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1751 : FcLB (evalCNF [[1, 9, 10], [3, 10, 12], [2, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1588

theorem s_K5_p_1752 : FcLB (evalCNF [[3, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1751

theorem s_K5_p_1753 : FcLB (evalCNF [[8], [3, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1752

theorem s_K5_p_1754 : FcLB (evalCNF [[3, 10, 12], [8, 11, 13], [9, 10, 11], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1290

theorem s_K5_p_1755 : FcLB (evalCNF [[3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1754

theorem s_K5_p_1756 : FcLB (evalCNF [[11, 13], [3, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1324

theorem s_K5_p_1757 : FcLB (evalCNF [[0], [11, 13], [3, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1756

theorem s_K5_p_1758 : FcLB (evalCNF [[0, 8], [3, 10, 12], [8, 11, 13], [9, 10, 11], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1754

theorem s_K5_p_1759 : FcLB (evalCNF [[3, 10, 12], [8, 11, 13], [9, 12, 13], [1, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1290

theorem s_K5_p_1760 : FcLB (evalCNF [[0, 8], [3, 10, 12], [8, 11, 13], [9, 12, 13], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1759

theorem s_K5_p_1761 : FcLB (evalCNF [[10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1309

theorem s_K5_p_1762 : FcLB (evalCNF [[0, 8], [10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1761

theorem s_K5_p_1763 : FcLB (evalCNF [[1, 9, 11], [2, 9, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1710

theorem s_K5_p_1764 : FcLB (evalCNF [[0, 8], [1, 9, 11], [2, 9, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1763

theorem s_K5_p_1765 : FcLB (evalCNF [[0, 8], [1, 9, 11], [8, 11, 13], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1764

theorem s_K5_p_1766 : FcLB (evalCNF [[0, 8], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1765

theorem s_K5_p_1767 : FcLB (evalCNF [[0, 8], [10, 11], [10, 12], [12, 13], [8, 11, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_910 s_K5_p_1461

theorem s_K5_p_1768 : FcLB (evalCNF [[10, 11], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_483

theorem s_K5_p_1769 : FcLB (evalCNF [[8], [10, 11], [12, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1768

theorem s_K5_p_1770 : FcLB (evalCNF [[0, 8], [10, 11], [12, 13], [8, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_911 s_K5_p_1562 s_K5_p_1769 s_K5_p_1568 s_K5_p_1569

theorem s_K5_p_1771 : FcLB (evalCNF [[0, 8], [10, 11], [12, 13], [3, 10, 12], [8, 11, 13]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1767 s_K5_p_1770

theorem s_K5_p_1772 : FcLB (evalCNF [[0, 8], [10, 11], [2, 12, 13], [3, 10, 12], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1771

theorem s_K5_p_1773 : FcLB (evalCNF [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12], [8, 11, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1772

theorem s_K5_p_1774 : FcLB (evalCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1583

theorem s_K5_p_1775 : FcLB (evalCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1718

set_option maxHeartbeats 4000000 in
theorem s_K5_p_1776 : FcLB (evalCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]]) 13 :=
  have hn : isNormCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 0 false = [[8], [3, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[8], [3, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 0 true = [[3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 1 false = [[0, 8], [3, 10, 12], [8, 11, 13], [9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [3, 10, 12], [8, 11, 13], [9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 1 true = [[0, 8], [3, 10, 12], [8, 11, 13], [2, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 10, 12], [8, 11, 13], [2, 9, 12, 13]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 2 false = [[0, 8], [3, 10, 12], [8, 11, 13], [9, 12, 13], [1, 9, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [3, 10, 12], [8, 11, 13], [9, 12, 13], [1, 9, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 2 true = [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 3 false = [[0, 8], [10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 8], [10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 3 true = [[0, 8], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 8 false = [[0], [11, 13], [3, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0], [11, 13], [3, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 8 true = [[3, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 9 false = [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12], [8, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12], [8, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 9 true = [[0, 8], [3, 10, 12], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 10, 12], [8, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 10 false = [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [2, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [2, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 10 true = [[0, 8], [8, 11, 13], [2, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [8, 11, 13], [2, 9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 11 false = [[0, 8], [8, 13], [1, 9, 10], [3, 10, 12], [2, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [8, 13], [1, 9, 10], [3, 10, 12], [2, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 11 true = [[0, 8], [3, 10, 12], [2, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [3, 10, 12], [2, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 12 false = [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [1, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 8], [3, 10], [2, 9, 13], [8, 11, 13], [1, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 12 true = [[0, 8], [8, 11, 13], [1, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [8, 11, 13], [1, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 13 false = [[0, 8], [8, 11], [2, 9, 12], [3, 10, 12], [1, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [8, 11], [2, 9, 12], [3, 10, 12], [1, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] 13 true = [[0, 8], [3, 10, 12], [1, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [3, 10, 12], [1, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1755) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1755) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1755) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1755) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1755) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1755) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1755) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1755) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1753) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1755) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1755)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1758) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1773)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1758) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1774) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1758) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1775) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1758) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1758)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1760)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1760) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1773)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1774) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1760)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1760)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1760) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1775) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1760) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1760) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1749)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1766) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1766) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1766) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1766) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1766) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1762) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1766) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1766)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1774) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1775) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1757) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1757)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1774) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1773)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1773)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1775) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1773)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1773) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1773)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1774) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1774) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1774) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1774) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1775) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1774) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1774) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1774)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1775) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1625) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1625)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1775) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1775) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1749) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1775)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_1777 : FcLB (evalCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 15 :=
  have hn : isNormCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 0 false = [[8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 0 true = [[1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 1 false = [[0, 8], [9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 1 true = [[0, 8], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 2 false = [[0, 8], [9, 12, 13], [1, 9, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [9, 12, 13], [1, 9, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 2 true = [[0, 8], [1, 9, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [1, 9, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 3 false = [[0, 8], [10, 12, 14], [1, 9, 10, 11], [2, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 8], [10, 12, 14], [1, 9, 10, 11], [2, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 3 true = [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 8 false = [[0], [11, 13, 14], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [11, 13, 14], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 8 true = [[1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 9 false = [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 9 true = [[0, 8], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 10 false = [[0, 8], [1, 9, 11], [3, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [1, 9, 11], [3, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 10 true = [[0, 8], [2, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [2, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 11 false = [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 11 true = [[0, 8], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 12 false = [[0, 8], [2, 9, 13], [3, 10, 14], [1, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 8], [2, 9, 13], [3, 10, 14], [1, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 12 true = [[0, 8], [1, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [1, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 13 false = [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [2, 9, 12], [8, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 13 true = [[0, 8], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 14 false = [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 8], [3, 10, 12], [8, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 14 true = [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km3 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km3 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km3 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1297) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1297)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1296) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1296) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1296) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1296) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1296)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1299) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1299) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1299) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1750)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1299) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1299)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1313)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1313)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1313) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1313)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1313) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1313)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1313) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1313) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1329) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1329)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1467) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1467)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1585) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1585)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1626) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1626)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1720) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1720)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1750) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1776) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1750)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1778 : FcLB (evalCNF [[0, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1777

theorem s_K5_p_1779 : FcLB (evalCNF [[9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1084

theorem s_K5_p_1780 : FcLB (evalCNF [[9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1086

theorem s_K5_p_1781 : FcLB (evalCNF [[4, 11, 13], [7, 10, 12], [9, 10, 11], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1143

theorem s_K5_p_1782 : FcLB (evalCNF [[9, 11], [7, 12, 14], [9, 12, 13], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1099

theorem s_K5_p_1783 : FcLB (evalCNF [[9, 13], [7, 10, 14], [9, 10, 11], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1101

theorem s_K5_p_1784 : FcLB (evalCNF [[10, 11], [12, 13], [11, 13, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1021

theorem s_K5_p_1785 : FcLB (evalCNF [[10, 11], [12, 13], [4, 11, 13, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1784

theorem s_K5_p_1786 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 4 false = [[9, 10, 11], [9, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hr1_4 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 4 true = [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 7 false = [[9, 10, 11], [9, 12, 13], [10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 7 true = [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 9 false = [[10, 11], [12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 9 true = [[4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 10 false = [[9, 11], [7, 12, 14], [9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [7, 12, 14], [9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 10 true = [[9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 11 false = [[9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 11 true = [[9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 12 false = [[9, 13], [7, 10, 14], [9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[9, 13], [7, 10, 14], [9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 12 true = [[9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 13 false = [[9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 13 true = [[9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 14 false = [[4, 11, 13], [7, 10, 12], [9, 10, 11], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[4, 11, 13], [7, 10, 12], [9, 10, 11], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 14 true = [[9, 10, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [4, 7, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1781)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1782)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1783)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1781)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1785) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1785) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1782) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1782)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1785) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1785) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1779) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1785) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1785) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1783) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1783)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1785) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1785) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1780) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1785) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1785) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1781) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1781)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1782) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1782) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1779) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1782)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1782) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1782) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1783) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1782)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1782) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1782) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1780) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1782)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1782) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1782) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1781) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1782)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1779) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1779) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1783) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1779) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1779) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1780) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1779) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1779) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1781) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1779)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1783) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1783) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1780) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1783)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1783) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1783) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1781) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1783)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1780) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1780) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1781) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1780)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1787 : FcLB (evalCNF [[9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1786

theorem s_K5_p_1788 : FcLB (evalCNF [[0, 7], [9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1787

theorem s_K5_p_1789 : FcLB (evalCNF [[1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1787

theorem s_K5_p_1790 : FcLB (evalCNF [[9, 12, 13], [1, 9, 10, 11], [4, 11, 13, 14], [7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1786

theorem s_K5_p_1791 : FcLB (evalCNF [[0, 7], [9, 12, 13], [1, 9, 10, 11], [4, 11, 13, 14], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1790

theorem s_K5_p_1792 : FcLB (evalCNF [[10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1300

theorem s_K5_p_1793 : FcLB (evalCNF [[2, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1101

theorem s_K5_p_1794 : FcLB (evalCNF [[11, 14], [2, 9, 12], [9, 10, 11], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1318

theorem s_K5_p_1795 : FcLB (evalCNF [[9, 11], [7, 12, 14], [11, 13, 14], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1099

theorem s_K5_p_1796 : FcLB (evalCNF [[11, 13], [7, 10, 12], [9, 10, 11], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1143

theorem s_K5_p_1797 : FcLB (evalCNF [[9, 10], [13, 14], [2, 9, 12, 13], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1145

theorem s_K5_p_1798 : FcLB (evalCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 2 false = [[9, 10, 11], [9, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hr1_2 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 2 true = [[9, 10, 11], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[9, 10, 11], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 7 false = [[9, 10, 11], [10, 12, 14], [11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[9, 10, 11], [10, 12, 14], [11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 7 true = [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 9 false = [[10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 9 true = [[11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 10 false = [[9, 11], [7, 12, 14], [11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [7, 12, 14], [11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 10 true = [[11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 11 false = [[9, 10], [13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 11 true = [[2, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 12 false = [[2, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 12 true = [[9, 10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 13 false = [[11, 14], [2, 9, 12], [9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[11, 14], [2, 9, 12], [9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 13 true = [[9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 14 false = [[11, 13], [7, 10, 12], [9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[11, 13], [7, 10, 12], [9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] 14 true = [[9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [2, 7, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1793)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1794)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1136)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1321)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1795)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1321)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1793)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1321)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1796)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1792) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1792) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1795) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1792) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1792) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1797) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1792) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1792) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1793) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1792) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1792) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1794) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1792) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1792) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1796) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1792)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1795) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1795) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1797) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1795)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1795) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1795) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1793) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1795)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1795) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1795) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1794) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1795)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1795) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1795) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1796) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1795)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1797) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1797) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1793) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1793)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1797) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1797) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1794) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1794)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1797) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1797) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1796) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1796)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1793) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1793) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1794) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1793)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1793) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1793) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1796) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1793)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1794) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1794) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1796) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1794)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1799 : FcLB (evalCNF [[11, 13, 14], [1, 9, 10, 11], [2, 9, 12, 13], [7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1798

theorem s_K5_p_1800 : FcLB (evalCNF [[0, 7], [11, 13, 14], [1, 9, 10, 11], [2, 9, 12, 13], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1799

theorem s_K5_p_1801 : FcLB (evalCNF [[4, 11, 14], [9, 10, 11], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_838

theorem s_K5_p_1802 : FcLB (evalCNF [[9, 10, 11], [10, 12, 14], [4, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1801

theorem s_K5_p_1803 : FcLB (evalCNF [[10, 11], [2, 12, 13], [10, 12, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1300

theorem s_K5_p_1804 : FcLB (evalCNF [[10, 14], [2, 9, 13], [9, 10, 11], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1302

theorem s_K5_p_1805 : FcLB (evalCNF [[2, 9, 12], [4, 11, 14], [9, 10, 11], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1086

theorem s_K5_p_1806 : FcLB (evalCNF [[9, 10], [4, 13, 14], [10, 12, 14], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1084

theorem s_K5_p_1807 : FcLB (evalCNF [[10, 12], [4, 11, 13], [9, 10, 11], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1079

theorem s_K5_p_1808 : FcLB (evalCNF [[9, 11], [12, 14], [9, 12, 13], [4, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1034

theorem s_K5_p_1809 : FcLB (evalCNF [[9, 11], [12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1808

theorem s_K5_p_1810 : FcLB (evalCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 2 false = [[9, 10, 11], [9, 12, 13], [10, 12, 14], [4, 11, 13, 14]] := rfl
  have hr1_2 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 2 true = [[9, 10, 11], [10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[9, 10, 11], [10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 4 false = [[9, 10, 11], [10, 12, 14], [11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[9, 10, 11], [10, 12, 14], [11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 4 true = [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 9 false = [[10, 11], [2, 12, 13], [10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [2, 12, 13], [10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 9 true = [[10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 10 false = [[9, 11], [12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 10 true = [[2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 11 false = [[9, 10], [4, 13, 14], [10, 12, 14], [2, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [4, 13, 14], [10, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 11 true = [[10, 12, 14], [2, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[10, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 12 false = [[10, 14], [2, 9, 13], [9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[10, 14], [2, 9, 13], [9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 12 true = [[9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 13 false = [[2, 9, 12], [4, 11, 14], [9, 10, 11], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 9, 12], [4, 11, 14], [9, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 13 true = [[9, 10, 11], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 14 false = [[10, 12], [4, 11, 13], [9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[10, 12], [4, 11, 13], [9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 14 true = [[9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [2, 4, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1802) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1802) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1802) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1802) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1802) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1802) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1805)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1802) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1802)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1307)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1307)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1806)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1307)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1805)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1807)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1803) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1803) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1809) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1803) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1803) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1806) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1803) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1803) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1804) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1803) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1803) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1805) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1803) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1803) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1807) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1803)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1809) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1809) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1806) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1806)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1809) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1809) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1804) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1809) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1809) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1805) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1805)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1809) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1809) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1807) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1807)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1806) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1806) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1804) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1806)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1806) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1806) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1805) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1806)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1806) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1806) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1807) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1806)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1804) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1804) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1805) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1804) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1804) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1807) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1804)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1805) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1805) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1807) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1805)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1811 : FcLB (evalCNF [[10, 12, 14], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1810

theorem s_K5_p_1812 : FcLB (evalCNF [[0], [10, 12, 14], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1811

theorem s_K5_p_1813 : FcLB (evalCNF [[0, 7], [10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1792

theorem s_K5_p_1814 : FcLB (evalCNF [[2, 12, 13], [7, 12, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_642

theorem s_K5_p_1815 : FcLB (evalCNF [[2, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1814

theorem s_K5_p_1816 : FcLB (evalCNF [[0, 7], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1815

theorem s_K5_p_1817 : FcLB (evalCNF [[1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1792

theorem s_K5_p_1818 : FcLB (evalCNF [[12, 13], [1, 10, 11], [11, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1335

theorem s_K5_p_1819 : FcLB (evalCNF [[0, 7], [12, 13], [1, 10, 11], [11, 13, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1818

theorem s_K5_p_1820 : FcLB (evalCNF [[1, 10, 11], [7, 10, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_614

theorem s_K5_p_1821 : FcLB (evalCNF [[1, 10, 11], [11, 13, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1820

theorem s_K5_p_1822 : FcLB (evalCNF [[0, 7], [1, 10, 11], [11, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1821

theorem s_K5_p_1823 : FcLB (evalCNF [[1, 11], [2, 13], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1824 : FcLB (evalCNF [[1, 11], [2, 12, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1823

theorem s_K5_p_1825 : FcLB (evalCNF [[7], [1, 11], [2, 12, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1824

theorem s_K5_p_1826 : FcLB (evalCNF [[1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1814

theorem s_K5_p_1827 : FcLB (evalCNF [[12, 14], [2, 12, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_282

theorem s_K5_p_1828 : FcLB (evalCNF [[1, 11], [12, 14], [2, 12, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1827

theorem s_K5_p_1829 : FcLB (evalCNF [[0], [1, 11], [12, 14], [2, 12, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1828

theorem s_K5_p_1830 : FcLB (evalCNF [[0, 7], [2, 12], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1831 : FcLB (evalCNF [[0, 7], [2, 12, 13], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1830

theorem s_K5_p_1832 : FcLB (evalCNF [[11], [0, 7], [2, 12, 13], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1831

theorem s_K5_p_1833 : FcLB (evalCNF [[0, 7], [2, 12, 13], [7, 12, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1814

theorem s_K5_p_1834 : FcLB (evalCNF [[13, 14], [2, 12, 13], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_645

theorem s_K5_p_1835 : FcLB (evalCNF [[0, 7], [13, 14], [2, 12, 13], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1834

theorem s_K5_p_1836 : FcLB (evalCNF [[1], [0, 7], [13, 14], [2, 12, 13], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1835

theorem s_K5_p_1837 : FcLB (evalCNF [[1, 11], [12, 13], [7, 12, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_642

theorem s_K5_p_1838 : FcLB (evalCNF [[0, 7], [1, 11], [12, 13], [7, 12, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1837

theorem s_K5_p_1839 : FcLB (evalCNF [[0, 7], [1, 11], [7, 12, 14], [11, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1840 : FcLB (evalCNF [[2, 13], [7, 14], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1841 : FcLB (evalCNF [[1, 11], [7, 14], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1842 : FcLB (evalCNF [[2], [7, 14]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_24

theorem s_K5_p_1843 : FcLB (evalCNF [[2, 13], [7, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1842

theorem s_K5_p_1844 : FcLB (evalCNF [[11], [2, 13], [7, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1843

theorem s_K5_p_1845 : FcLB (evalCNF [[1], [7, 14]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_24

theorem s_K5_p_1846 : FcLB (evalCNF [[1, 11], [7, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1845

theorem s_K5_p_1847 : FcLB (evalCNF [[13], [1, 11], [7, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1846

theorem s_K5_p_1848 : FcLB (evalCNF [[11], [13], [7, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_361

theorem s_K5_p_1849 : FcLB (evalCNF [[1, 11], [2, 13], [7, 14], [11, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1840 s_K5_p_1841 s_K5_p_1844 s_K5_p_1847 s_K5_p_1848

theorem s_K5_p_1850 : FcLB (evalCNF [[0, 7], [1, 11], [2, 13], [7, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1849

theorem s_K5_p_1851 : FcLB (evalCNF [[2, 12], [11, 14], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1852 : FcLB (evalCNF [[0, 7], [11, 14], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1853 : FcLB (evalCNF [[2], [11, 14]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_69

theorem s_K5_p_1854 : FcLB (evalCNF [[2, 12], [11, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1853

theorem s_K5_p_1855 : FcLB (evalCNF [[7], [2, 12], [11, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1854

theorem s_K5_p_1856 : FcLB (evalCNF [[0], [11, 14]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_69

theorem s_K5_p_1857 : FcLB (evalCNF [[0, 7], [11, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1856

theorem s_K5_p_1858 : FcLB (evalCNF [[12], [0, 7], [11, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1857

theorem s_K5_p_1859 : FcLB (evalCNF [[7], [12], [11, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_517

theorem s_K5_p_1860 : FcLB (evalCNF [[0, 7], [2, 12], [11, 14], [7, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1851 s_K5_p_1852 s_K5_p_1855 s_K5_p_1858 s_K5_p_1859

theorem s_K5_p_1861 : FcLB (evalCNF [[0, 7], [1, 11], [2, 12], [11, 14], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1860

theorem s_K5_p_1862 : FcLB (evalCNF [[1, 11], [11, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1863 : FcLB (evalCNF [[7], [1, 11], [11, 13], [12, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1862

theorem s_K5_p_1864 : FcLB (evalCNF [[1, 11], [7, 12], [11, 13], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1865 : FcLB (evalCNF [[0, 7], [1, 11], [7, 12], [11, 13], [12, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1863 s_K5_p_1864

theorem s_K5_p_1866 : FcLB (evalCNF [[0, 7], [1, 11], [7, 12], [11, 13], [2, 12, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1865

theorem s_K5_p_1867 : FcLB (evalCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 0 false = [[7], [1, 11], [2, 12, 13], [11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 11], [2, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 0 true = [[1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 1 false = [[11], [0, 7], [2, 12, 13], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[11], [0, 7], [2, 12, 13], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 1 true = [[0, 7], [2, 12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 2 false = [[0, 7], [1, 11], [12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 7], [1, 11], [12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 2 true = [[0, 7], [1, 11], [7, 12, 14], [11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [1, 11], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 7 false = [[0], [1, 11], [12, 14], [2, 12, 13], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [1, 11], [12, 14], [2, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 7 true = [[1, 11], [2, 12, 13], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 11], [2, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 11 false = [[1], [0, 7], [13, 14], [2, 12, 13], [7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1], [0, 7], [13, 14], [2, 12, 13], [7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 11 true = [[0, 7], [2, 12, 13], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [2, 12, 13], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 12 false = [[0, 7], [1, 11], [2, 13], [7, 14], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 7], [1, 11], [2, 13], [7, 14], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 12 true = [[0, 7], [1, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [1, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 13 false = [[0, 7], [1, 11], [2, 12], [11, 14], [7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 7], [1, 11], [2, 12], [11, 14], [7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 13 true = [[0, 7], [1, 11], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [1, 11], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 14 false = [[0, 7], [1, 11], [7, 12], [11, 13], [2, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 7], [1, 11], [7, 12], [11, 13], [2, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] 14 true = [[0, 7], [1, 11], [2, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [1, 11], [2, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1826) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1826)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1826) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1826)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1829) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1826) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1826)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1826) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1826)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1826) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1826)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1826) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1826)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1825) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1826) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1826)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1833) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1833) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1836) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1833) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_1833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1833) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1833) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1832) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1833) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1833)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1838) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1838) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1839) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1839)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1838) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1838) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1839) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1839)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1838) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1838) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1839) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1838) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1838) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1839) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1838) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1838) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1839) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1839)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1829) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1829) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1836) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1829) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1829) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1829) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1829) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1829) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1829) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1866) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1829)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1836) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1836) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1836)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1836) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1836) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1836)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1836) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1836) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1866) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1836)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1866) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1850)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1866) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1861)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1868 : FcLB (evalCNF [[1, 10], [12, 13], [13, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_646

theorem s_K5_p_1869 : FcLB (evalCNF [[0, 7], [12, 13], [13, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_646

theorem s_K5_p_1870 : FcLB (evalCNF [[1, 10], [12, 13], [13, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_480

theorem s_K5_p_1871 : FcLB (evalCNF [[0], [1, 10], [12, 13], [13, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1870

theorem s_K5_p_1872 : FcLB (evalCNF [[0, 7], [12, 13], [13, 14], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_645

theorem s_K5_p_1873 : FcLB (evalCNF [[1], [0, 7], [12, 13], [13, 14], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1872

theorem s_K5_p_1874 : FcLB (evalCNF [[0, 7], [1, 10], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1875 : FcLB (evalCNF [[13], [0, 7], [1, 10], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1874

theorem s_K5_p_1876 : FcLB (evalCNF [[0, 7], [1, 10], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1877 : FcLB (evalCNF [[0, 7], [1, 10], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1876

theorem s_K5_p_1878 : FcLB (evalCNF [[13], [0, 7], [1, 10], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1876

theorem s_K5_p_1879 : FcLB (evalCNF [[1], [13, 14]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_276

theorem s_K5_p_1880 : FcLB (evalCNF [[1, 10], [13, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1879

theorem s_K5_p_1881 : FcLB (evalCNF [[0], [1, 10], [13, 14]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1880

theorem s_K5_p_1882 : FcLB (evalCNF [[0, 7], [1, 10], [13, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1881

theorem s_K5_p_1883 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_K5_p_1884 : FcLB (evalCNF [[1, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1883

theorem s_K5_p_1885 : FcLB (evalCNF [[0], [1, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1884

theorem s_K5_p_1886 : FcLB (evalCNF [[0, 7], [1, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1885

theorem s_K5_p_1887 : FcLB (evalCNF [[14], [0, 7], [1, 10]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1886

theorem s_K5_p_1888 : FcLB (evalCNF [[12], [14], [0, 7], [1, 10]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1887

theorem s_K5_p_1889 : FcLB (evalCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]]) 9 :=
  have hn : isNormCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 0 false = [[7], [1, 10], [12, 13], [13, 14]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 10], [12, 13], [13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 0 true = [[1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 1 false = [[10], [0, 7], [12, 13], [13, 14]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 7], [12, 13], [13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 1 true = [[0, 7], [12, 13], [13, 14], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [12, 13], [13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 7 false = [[0], [1, 10], [12, 13], [13, 14], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [1, 10], [12, 13], [13, 14], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 7 true = [[1, 10], [12, 13], [13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [12, 13], [13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 10 false = [[1], [0, 7], [12, 13], [13, 14], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 7], [12, 13], [13, 14], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 10 true = [[0, 7], [12, 13], [13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [12, 13], [13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 12 false = [[13], [0, 7], [1, 10], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[13], [0, 7], [1, 10], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 12 true = [[0, 7], [1, 10], [13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [1, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 13 false = [[12], [14], [0, 7], [1, 10]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [0, 7], [1, 10]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 13 true = [[0, 7], [1, 10], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [1, 10], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 14 false = [[13], [0, 7], [1, 10], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [0, 7], [1, 10], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [1, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 14 true = [[0, 7], [1, 10], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [1, 10], [12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 7, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1869) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1868)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1868)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1868)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1875) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1868)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km2_d2 hn hn0_0 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1877) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1868)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1878) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1868) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1868)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1869) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1869) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1869) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_1869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1875) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1869) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1869) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1869)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1869) (fg_km2_d2 hn hn0_1 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1877) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1869) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1878) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1869) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1869) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1869)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1871)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1875) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1871)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km3 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1877)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1871) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1878) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1871)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1875) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1873)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km3 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1877)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1873) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1878) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1873)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1875) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1875) (fg_km5 hn hn0_13 hr1_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1882 rfl (le_of_ble rfl) s_K5_p_1875) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1877)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1875) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1875) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1878) (fg_km5 hn hn1_14 hr1_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1882 rfl (le_of_ble rfl) s_K5_p_1875)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1878) (fg_km5 hn hn1_14 hr0_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1888 rfl (le_of_ble rfl) s_K5_p_1877) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1877) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1877)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1890 : FcLB (evalCNF [[0, 7], [1, 10], [13, 14], [2, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1889

theorem s_K5_p_1891 : FcLB (evalCNF [[2, 13], [1, 10, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1823

theorem s_K5_p_1892 : FcLB (evalCNF [[7], [2, 13], [1, 10, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1891

theorem s_K5_p_1893 : FcLB (evalCNF [[2, 13], [10, 11], [7, 10, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_614

theorem s_K5_p_1894 : FcLB (evalCNF [[2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1893

theorem s_K5_p_1895 : FcLB (evalCNF [[2, 13], [10, 14], [1, 10, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1413

theorem s_K5_p_1896 : FcLB (evalCNF [[0], [2, 13], [10, 14], [1, 10, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1895

theorem s_K5_p_1897 : FcLB (evalCNF [[0, 7], [2, 13], [10, 11], [7, 10, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1893

theorem s_K5_p_1898 : FcLB (evalCNF [[0, 7], [2, 13], [7, 10, 14], [11, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1899 : FcLB (evalCNF [[1, 10], [13, 14], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1900 : FcLB (evalCNF [[0, 7], [13, 14], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1901 : FcLB (evalCNF [[7], [1, 10], [13, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1880

theorem s_K5_p_1902 : FcLB (evalCNF [[0], [13, 14]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_276

theorem s_K5_p_1903 : FcLB (evalCNF [[0, 7], [13, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1902

theorem s_K5_p_1904 : FcLB (evalCNF [[10], [0, 7], [13, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1903

theorem s_K5_p_1905 : FcLB (evalCNF [[7], [10], [13, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_525

theorem s_K5_p_1906 : FcLB (evalCNF [[0, 7], [1, 10], [13, 14], [7, 10, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1899 s_K5_p_1900 s_K5_p_1901 s_K5_p_1904 s_K5_p_1905

theorem s_K5_p_1907 : FcLB (evalCNF [[0, 7], [1, 10], [2, 13], [13, 14], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1906

theorem s_K5_p_1908 : FcLB (evalCNF [[0, 7], [1, 10, 11], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1874

theorem s_K5_p_1909 : FcLB (evalCNF [[13], [0, 7], [1, 10, 11], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1908

theorem s_K5_p_1910 : FcLB (evalCNF [[0, 7], [1, 10, 11], [7, 10, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1820

theorem s_K5_p_1911 : FcLB (evalCNF [[11, 14], [1, 10, 11], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_628

theorem s_K5_p_1912 : FcLB (evalCNF [[0, 7], [11, 14], [1, 10, 11], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1911

theorem s_K5_p_1913 : FcLB (evalCNF [[2], [0, 7], [11, 14], [1, 10, 11], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1912

theorem s_K5_p_1914 : FcLB (evalCNF [[2, 13], [10, 11], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1915 : FcLB (evalCNF [[7], [2, 13], [10, 11], [11, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1914

theorem s_K5_p_1916 : FcLB (evalCNF [[2, 13], [7, 10], [10, 11], [11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1917 : FcLB (evalCNF [[0, 7], [2, 13], [7, 10], [10, 11], [11, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1915 s_K5_p_1916

theorem s_K5_p_1918 : FcLB (evalCNF [[0, 7], [2, 13], [7, 10], [11, 13], [1, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1917

theorem s_K5_p_1919 : FcLB (evalCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 0 false = [[7], [2, 13], [1, 10, 11], [11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[7], [2, 13], [1, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 0 true = [[2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 1 false = [[0, 7], [2, 13], [10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [2, 13], [10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 1 true = [[0, 7], [2, 13], [7, 10, 14], [11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 13], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 2 false = [[13], [0, 7], [1, 10, 11], [7, 10, 14]] := rfl
  have hn0_2 : isNormCNF [[13], [0, 7], [1, 10, 11], [7, 10, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 2 true = [[0, 7], [1, 10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [1, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 7 false = [[0], [2, 13], [10, 14], [1, 10, 11], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [2, 13], [10, 14], [1, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 7 true = [[2, 13], [1, 10, 11], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 13], [1, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 10 false = [[0, 7], [1, 11], [2, 13], [7, 14], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [1, 11], [2, 13], [7, 14], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 10 true = [[0, 7], [2, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [2, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 11 false = [[0, 7], [1, 10], [2, 13], [13, 14], [7, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 7], [1, 10], [2, 13], [13, 14], [7, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 11 true = [[0, 7], [2, 13], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [2, 13], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 13 false = [[2], [0, 7], [11, 14], [1, 10, 11], [7, 10, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [0, 7], [11, 14], [1, 10, 11], [7, 10, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 13 true = [[0, 7], [1, 10, 11], [7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [1, 10, 11], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 14 false = [[0, 7], [2, 13], [7, 10], [11, 13], [1, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 7], [2, 13], [7, 10], [11, 13], [1, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] 14 true = [[0, 7], [2, 13], [1, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [2, 13], [1, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1894) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1894) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1896) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1894) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1894) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1894) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1894) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1892) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1894) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1894)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1898) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1898)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1898) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1898)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1898) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1898) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1907)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1898) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1898)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1897) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1898) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1898)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1909) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1909) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1910) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1910)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1909) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1909) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1910) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1910)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1909) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1909) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1910) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1910)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1909) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1913) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1910) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_1910)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1909) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1909) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1910) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1910)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1896) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1896) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1896) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1896) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1896) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1896) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1913) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1896) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1896) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1918) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1896)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1913) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1850) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1918) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1850)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1913) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1907)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1918) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1907)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1913) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1913) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1918) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1913)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1920 : FcLB (evalCNF [[2, 12], [10, 11], [11, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_629

theorem s_K5_p_1921 : FcLB (evalCNF [[0, 7], [10, 11], [11, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_629

theorem s_K5_p_1922 : FcLB (evalCNF [[0], [2, 12], [10, 11], [11, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1435

theorem s_K5_p_1923 : FcLB (evalCNF [[11], [0, 7], [2, 12], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1830

theorem s_K5_p_1924 : FcLB (evalCNF [[0, 7], [2, 12], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1925 : FcLB (evalCNF [[0, 7], [2, 12], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1924

theorem s_K5_p_1926 : FcLB (evalCNF [[0, 7], [10, 11], [11, 14], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_628

theorem s_K5_p_1927 : FcLB (evalCNF [[2], [0, 7], [10, 11], [11, 14], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1926

theorem s_K5_p_1928 : FcLB (evalCNF [[11], [0, 7], [2, 12], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1924

theorem s_K5_p_1929 : FcLB (evalCNF [[0], [2, 12], [11, 14]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1854

theorem s_K5_p_1930 : FcLB (evalCNF [[0, 7], [2, 12], [11, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1929

theorem s_K5_p_1931 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_K5_p_1932 : FcLB (evalCNF [[2, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1931

theorem s_K5_p_1933 : FcLB (evalCNF [[0], [2, 12]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1932

theorem s_K5_p_1934 : FcLB (evalCNF [[0, 7], [2, 12]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1933

theorem s_K5_p_1935 : FcLB (evalCNF [[14], [0, 7], [2, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1934

theorem s_K5_p_1936 : FcLB (evalCNF [[10], [14], [0, 7], [2, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1935

theorem s_K5_p_1937 : FcLB (evalCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]]) 9 :=
  have hn : isNormCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 0 false = [[7], [2, 12], [10, 11], [11, 14]] := rfl
  have hn0_0 : isNormCNF [[7], [2, 12], [10, 11], [11, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 0 true = [[2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 2 false = [[12], [0, 7], [10, 11], [11, 14]] := rfl
  have hn0_2 : isNormCNF [[12], [0, 7], [10, 11], [11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 2 true = [[0, 7], [10, 11], [11, 14], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [10, 11], [11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 7 false = [[0], [2, 12], [10, 11], [11, 14], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [2, 12], [10, 11], [11, 14], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 7 true = [[2, 12], [10, 11], [11, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 12], [10, 11], [11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 10 false = [[11], [0, 7], [2, 12], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[11], [0, 7], [2, 12], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 10 true = [[0, 7], [2, 12], [11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [2, 12], [11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 11 false = [[10], [14], [0, 7], [2, 12]] := rfl
  have hn0_11 : isNormCNF [[10], [14], [0, 7], [2, 12]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 11 true = [[0, 7], [2, 12], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [2, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 12 false = [[2], [0, 7], [10, 11], [11, 14], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[2], [0, 7], [10, 11], [11, 14], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 12 true = [[0, 7], [10, 11], [11, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [10, 11], [11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 14 false = [[11], [0, 7], [2, 12], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[11], [0, 7], [2, 12], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [2, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 14 true = [[0, 7], [2, 12], [10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [2, 12], [10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 7, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1921) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1920)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1920)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1923) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1920)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1925) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1920)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1927) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1920)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1928) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1920) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1920)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km3 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1921) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1921) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1921)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1923) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1921) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1921) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1921)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1921) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1925) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1921) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1921)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1927) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1927) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1921) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_1921)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1928) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1921) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1921) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1921)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1923) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km3 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1927) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1922) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1928) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1922)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1923) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1923) (fg_km5 hn hn0_11 hr1_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1930 rfl (le_of_ble rfl) s_K5_p_1923) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1923) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1923) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1927) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1923) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1923) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1928) (fg_km5 hn hn1_14 hr1_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1930 rfl (le_of_ble rfl) s_K5_p_1923)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1927) (fg_km4 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1927) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1925) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1925)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1928) (fg_km5 hn hn1_14 hr0_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1936 rfl (le_of_ble rfl) s_K5_p_1925) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1925) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1925)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1927) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1927) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1928) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1927)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1938 : FcLB (evalCNF [[0, 7], [2, 12], [11, 14], [1, 10, 11], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1937

theorem s_K5_p_1939 : FcLB (evalCNF [[10, 11], [11, 13], [12, 13], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1940 : FcLB (evalCNF [[10, 11], [11, 13], [7, 10, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_130

theorem s_K5_p_1941 : FcLB (evalCNF [[10, 11], [11, 13], [2, 12, 13], [7, 10, 12]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1939 s_K5_p_1940

theorem s_K5_p_1942 : FcLB (evalCNF [[11, 13], [1, 10, 11], [2, 12, 13], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1941

theorem s_K5_p_1943 : FcLB (evalCNF [[0, 7], [11, 13], [1, 10, 11], [2, 12, 13], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1942

set_option maxHeartbeats 4000000 in
theorem s_K5_p_1944 : FcLB (evalCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 12 :=
  have hn : isNormCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 0 false = [[7], [1, 10, 11], [2, 12, 13], [11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 10, 11], [2, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 0 true = [[1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 1 false = [[0, 7], [10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 1 true = [[0, 7], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 2 false = [[0, 7], [12, 13], [1, 10, 11], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 7], [12, 13], [1, 10, 11], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 2 true = [[0, 7], [1, 10, 11], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [1, 10, 11], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 7 false = [[0], [1, 10, 11], [2, 12, 13], [10, 12, 14], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [1, 10, 11], [2, 12, 13], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 7 true = [[1, 10, 11], [2, 12, 13], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 10, 11], [2, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 10 false = [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 10 true = [[0, 7], [2, 12, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [2, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 11 false = [[0, 7], [1, 10], [13, 14], [2, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 7], [1, 10], [13, 14], [2, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 11 true = [[0, 7], [2, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [2, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 12 false = [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 12 true = [[0, 7], [1, 10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [1, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 13 false = [[0, 7], [2, 12], [11, 14], [1, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 7], [2, 12], [11, 14], [1, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 13 true = [[0, 7], [1, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [1, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 14 false = [[0, 7], [11, 13], [1, 10, 11], [2, 12, 13], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[0, 7], [11, 13], [1, 10, 11], [2, 12, 13], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 14 true = [[0, 7], [1, 10, 11], [2, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [1, 10, 11], [2, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1816) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1822) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1943) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1817) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1817)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1816) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1816) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1816) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1816) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1816) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1816) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1813) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1816) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1816)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1822) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1822)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1822) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1822)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1822) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1822)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1822) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1822) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1819) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1822) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1822)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1943) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1342)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1943) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1867)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1943) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1890)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1943) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1919)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1943) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1938)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1945 : FcLB (evalCNF [[0, 7], [1, 10, 11], [2, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1944

theorem s_K5_p_1946 : FcLB (evalCNF [[9, 11], [9, 13], [4, 11, 13]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8

theorem s_K5_p_1947 : FcLB (evalCNF [[9, 11], [2, 9, 13], [4, 11, 13]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1946

theorem s_K5_p_1948 : FcLB (evalCNF [[1, 9, 11], [2, 9, 13], [4, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1947

theorem s_K5_p_1949 : FcLB (evalCNF [[1, 9, 11], [2, 9, 13], [4, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1948

theorem s_K5_p_1950 : FcLB (evalCNF [[1, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1949

theorem s_K5_p_1951 : FcLB (evalCNF [[7], [1, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1950

theorem s_K5_p_1952 : FcLB (evalCNF [[9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1782

theorem s_K5_p_1953 : FcLB (evalCNF [[1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1952

theorem s_K5_p_1954 : FcLB (evalCNF [[12, 14], [1, 9, 11], [9, 12, 13], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1473

theorem s_K5_p_1955 : FcLB (evalCNF [[12, 14], [1, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1954

theorem s_K5_p_1956 : FcLB (evalCNF [[0], [12, 14], [1, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1955

theorem s_K5_p_1957 : FcLB (evalCNF [[0, 7], [9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1952

theorem s_K5_p_1958 : FcLB (evalCNF [[12, 13], [4, 13, 14], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_645

theorem s_K5_p_1959 : FcLB (evalCNF [[2, 12, 13], [4, 13, 14], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1958

theorem s_K5_p_1960 : FcLB (evalCNF [[0, 7], [2, 12, 13], [4, 13, 14], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1959

theorem s_K5_p_1961 : FcLB (evalCNF [[0, 7], [2, 12, 13], [7, 12, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1960

theorem s_K5_p_1962 : FcLB (evalCNF [[0, 7], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1961

theorem s_K5_p_1963 : FcLB (evalCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1867

theorem s_K5_p_1964 : FcLB (evalCNF [[1, 9], [4, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1965 : FcLB (evalCNF [[1, 9], [4, 13, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1964

theorem s_K5_p_1966 : FcLB (evalCNF [[7], [1, 9], [4, 13, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1965

theorem s_K5_p_1967 : FcLB (evalCNF [[4, 13, 14], [7, 12, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_780

theorem s_K5_p_1968 : FcLB (evalCNF [[1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1967

theorem s_K5_p_1969 : FcLB (evalCNF [[12, 14], [4, 13, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_285

theorem s_K5_p_1970 : FcLB (evalCNF [[1, 9], [12, 14], [4, 13, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1969

theorem s_K5_p_1971 : FcLB (evalCNF [[0], [1, 9], [12, 14], [4, 13, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1970

theorem s_K5_p_1972 : FcLB (evalCNF [[0, 7], [4, 14], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1973 : FcLB (evalCNF [[0, 7], [4, 13, 14], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1972

theorem s_K5_p_1974 : FcLB (evalCNF [[9], [0, 7], [4, 13, 14], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1973

theorem s_K5_p_1975 : FcLB (evalCNF [[0, 7], [4, 13, 14], [7, 12, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1967

theorem s_K5_p_1976 : FcLB (evalCNF [[0, 7], [12, 13], [4, 13, 14], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1958

theorem s_K5_p_1977 : FcLB (evalCNF [[1], [0, 7], [12, 13], [4, 13, 14], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1976

theorem s_K5_p_1978 : FcLB (evalCNF [[1, 9], [13, 14], [7, 12, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_780

theorem s_K5_p_1979 : FcLB (evalCNF [[0, 7], [1, 9], [13, 14], [7, 12, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1978

theorem s_K5_p_1980 : FcLB (evalCNF [[0, 7], [1, 9], [7, 12, 14], [9, 12, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1981 : FcLB (evalCNF [[4, 14], [9, 12], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1982 : FcLB (evalCNF [[0, 7], [9, 12], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1983 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_K5_p_1984 : FcLB (evalCNF [[4, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1983

theorem s_K5_p_1985 : FcLB (evalCNF [[9], [4, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1984

theorem s_K5_p_1986 : FcLB (evalCNF [[4, 14], [9, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1985

theorem s_K5_p_1987 : FcLB (evalCNF [[7], [4, 14], [9, 12]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1986

theorem s_K5_p_1988 : FcLB (evalCNF [[0], [9, 12]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_256

theorem s_K5_p_1989 : FcLB (evalCNF [[0, 7], [9, 12]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1988

theorem s_K5_p_1990 : FcLB (evalCNF [[14], [0, 7], [9, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1989

theorem s_K5_p_1991 : FcLB (evalCNF [[7], [14], [9, 12]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_314

theorem s_K5_p_1992 : FcLB (evalCNF [[0, 7], [4, 14], [9, 12], [7, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1981 s_K5_p_1982 s_K5_p_1987 s_K5_p_1990 s_K5_p_1991

theorem s_K5_p_1993 : FcLB (evalCNF [[0, 7], [1, 9], [4, 14], [9, 12], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1992

theorem s_K5_p_1994 : FcLB (evalCNF [[4, 13], [7, 12], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1995 : FcLB (evalCNF [[1, 9], [7, 12], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1996 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_K5_p_1997 : FcLB (evalCNF [[4, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1996

theorem s_K5_p_1998 : FcLB (evalCNF [[7], [4, 13]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1997

theorem s_K5_p_1999 : FcLB (evalCNF [[4, 13], [7, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1998

end FcKernel.Certs
