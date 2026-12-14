import FcKernel.CertHelpers
import FcKernel.Certs.W5_rim_p_c0
import FcKernel.Certs.W5_rim_p_c1
import FcKernel.Certs.W5_rim_p_c2
import FcKernel.Certs.W5_rim_p_c3
import FcKernel.Certs.W5_rim_p_c4
import FcKernel.Certs.W5_rim_p_c5
import FcKernel.Certs.W5_rim_p_c6

namespace FcKernel.Certs

theorem s_W5_rim_p_1750 : FcLB (evalCNF [[6, 14], [7, 8], [13, 14], [6, 7, 9, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1749

theorem s_W5_rim_p_1751 : FcLB (evalCNF [[8], [6, 14], [13, 14], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_617

theorem s_W5_rim_p_1752 : FcLB (evalCNF [[6, 14], [13, 14], [6, 7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_77

theorem s_W5_rim_p_1753 : FcLB (evalCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]]) 11 :=
  have hn : isNormCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 6 false = [[14], [7, 8], [10, 11], [8, 9, 10], [7, 9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[14], [7, 8], [10, 11], [8, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 6 true = [[7, 8], [10, 11], [13, 14], [8, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[7, 8], [10, 11], [13, 14], [8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 7 false = [[8], [6, 14], [10, 11], [13, 14], [6, 9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [6, 14], [10, 11], [13, 14], [6, 9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 7 true = [[6, 14], [10, 11], [13, 14], [8, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[6, 14], [10, 11], [13, 14], [8, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 8 false = [[7], [6, 14], [9, 10], [10, 11], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [6, 14], [9, 10], [10, 11], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 8 true = [[6, 14], [10, 11], [13, 14], [6, 7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [10, 11], [13, 14], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 9 false = [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] := rfl
  have hr1_9 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 9 true = [[6, 14], [7, 8], [10, 11], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 14], [7, 8], [10, 11], [13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 10 false = [[11], [6, 14], [7, 8], [8, 9], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[11], [6, 14], [7, 8], [8, 9], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 10 true = [[6, 14], [7, 8], [13, 14], [6, 7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 14], [7, 8], [13, 14], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 11 false = [[10], [6, 14], [7, 8], [13, 14], [6, 7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 14], [7, 8], [13, 14], [6, 7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 11 true = [[6, 14], [7, 8], [13, 14], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [7, 8], [13, 14], [8, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 13 false = [[14], [7, 8], [10, 11], [8, 9, 10], [6, 7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[14], [7, 8], [10, 11], [8, 9, 10], [6, 7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 13 true = [[6, 14], [7, 8], [10, 11], [8, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [7, 8], [10, 11], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 14 false = [[6], [13], [7, 8], [10, 11], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [7, 8], [10, 11], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [8, 9, 10], [6, 7, 9, 11, 13]] 14 true = [[7, 8], [10, 11], [8, 9, 10], [6, 7, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [10, 11], [8, 9, 10], [6, 7, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1745) (fg_km5 hn hn1_7 hr1_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1738 rfl (le_of_ble rfl) s_W5_rim_p_1740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1736) (fg_km5 hn hn0_8 hr1_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1738 rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_96)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718) (fg_km5 hn hn0_10 hr1_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1738 rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km5 hn hn1_11 hr1_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1738 rfl (le_of_ble rfl) s_W5_rim_p_1740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1735) (fg_km5 hn hn1_13 hr1_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1738 rfl (le_of_ble rfl) s_W5_rim_p_1740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1740) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km6 hn hn1_6 hr1_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1748 rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1745) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1736) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_7 hr1_7 hr0_8 hr0_7 rfl (Or.inr ⟨rfl, hn0_8, rfl⟩) (Or.inr ⟨rfl, hn1_7, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1747) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1745) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_96)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1745) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_7 hr1_7 hr0_10 hr0_7 rfl (Or.inr ⟨rfl, hn0_10, rfl⟩) (Or.inr ⟨rfl, hn1_7, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1751) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1745) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_7 hr1_7 hr1_11 hr0_7 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn1_7, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1719)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1735) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1745) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1735) (fg_km6 hn hn1_7 hr1_7 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1722 rfl (le_of_ble rfl) s_W5_rim_p_1735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1745) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km6 hn hn1_7 hr1_7 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1748 rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1736)) (forall_mem_cons (forall_bool2 (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := true) hn hn1_8 hr0_8 hr0_10 hr1_8 rfl (Or.inr ⟨rfl, hn0_10, rfl⟩) (Or.inr ⟨rfl, hn0_8, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1752) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1736) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_8 hr0_8 hr1_11 hr1_8 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn0_8, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1746) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1735) (fg_km6 hn hn0_8 hr0_8 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1722 rfl (le_of_ble rfl) s_W5_rim_p_1735) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1736) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1736)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1748 rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1736) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km3 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_96)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1735) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_96)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_10 hr0_10 hr1_11 hr1_10 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn0_10, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1750) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1735) (fg_km6 hn hn0_10 hr0_10 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1722 rfl (le_of_ble rfl) s_W5_rim_p_1735) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1748 rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1718)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1735) (fg_km6 hn hn1_11 hr1_11 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1722 rfl (le_of_ble rfl) s_W5_rim_p_1735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1743) (fg_km6 hn hn1_11 hr1_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1748 rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1735) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km6 hn hn1_13 hr1_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1748 rfl (le_of_ble rfl) s_W5_rim_p_1717) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1717)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1754 : FcLB (evalCNF [[7, 8], [10, 11], [13, 14], [1, 6, 14], [8, 9, 10], [6, 7, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1753

theorem s_W5_rim_p_1755 : FcLB (evalCNF [[7, 8], [10, 11], [1, 6, 14], [5, 13, 14], [8, 9, 10], [6, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1754

theorem s_W5_rim_p_1756 : FcLB (evalCNF [[9, 10], [10, 11], [1, 6, 14], [5, 13, 14], [6, 7, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_627

theorem s_W5_rim_p_1757 : FcLB (evalCNF [[10, 11], [1, 6, 14], [5, 13, 14], [8, 9, 10], [6, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1756

theorem s_W5_rim_p_1758 : FcLB (evalCNF [[10, 11], [1, 6, 14], [2, 7, 8], [5, 13, 14], [8, 9, 10], [6, 7, 9, 11, 13]]) 15 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1755 s_W5_rim_p_1757

theorem s_W5_rim_p_1759 : FcLB (evalCNF [[10, 11], [1, 6, 14], [2, 7, 8], [5, 13, 14], [3, 8, 9, 10], [6, 7, 9, 11, 13]]) 16 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1758

theorem s_W5_rim_p_1760 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1761 : FcLB (evalCNF [[14], [9, 10], [9, 13], [10, 12]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1760

theorem s_W5_rim_p_1762 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1763 : FcLB (evalCNF [[1, 14], [9, 10], [9, 13], [10, 12], [12, 13, 14]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1761 s_W5_rim_p_1762

theorem s_W5_rim_p_1764 : FcLB (evalCNF [[1, 14], [9, 13], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1765 : FcLB (evalCNF [[9, 13], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1766 : FcLB (evalCNF [[1, 14], [9, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_253

theorem s_W5_rim_p_1767 : FcLB (evalCNF [[12], [1, 14], [9, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1766

theorem s_W5_rim_p_1768 : FcLB (evalCNF [[13], [10, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_248

theorem s_W5_rim_p_1769 : FcLB (evalCNF [[9, 13], [10, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1768

theorem s_W5_rim_p_1770 : FcLB (evalCNF [[14], [9, 13], [10, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1769

theorem s_W5_rim_p_1771 : FcLB (evalCNF [[14], [9, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_517

theorem s_W5_rim_p_1772 : FcLB (evalCNF [[12], [14], [9, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1771

theorem s_W5_rim_p_1773 : FcLB (evalCNF [[1, 14], [9, 13], [10, 12], [12, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1764 s_W5_rim_p_1765 s_W5_rim_p_1767 s_W5_rim_p_1770 s_W5_rim_p_1772

theorem s_W5_rim_p_1774 : FcLB (evalCNF [[1, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1763 s_W5_rim_p_1773

theorem s_W5_rim_p_1775 : FcLB (evalCNF [[1, 14], [2, 8], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1774

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_1776 : FcLB (evalCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 12 :=
  have hn : isNormCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 1 false = [[14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 1 true = [[2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 2 false = [[8], [1, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[8], [1, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 2 true = [[1, 14], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 14], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 8 false = [[2], [1, 14], [9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[2], [1, 14], [9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 8 true = [[1, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 9 false = [[1, 14], [2, 8], [8, 10], [11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 14], [2, 8], [8, 10], [11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 9 true = [[1, 14], [2, 8], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[1, 14], [2, 8], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 10 false = [[1, 14], [2, 8], [8, 9], [11, 12], [9, 11, 13], [12, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 14], [2, 8], [8, 9], [11, 12], [9, 11, 13], [12, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 10 true = [[1, 14], [2, 8], [9, 11, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[1, 14], [2, 8], [9, 11, 13], [12, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 11 false = [[1, 14], [2, 8], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 14], [2, 8], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 11 true = [[1, 14], [2, 8], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[1, 14], [2, 8], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 12 false = [[1, 14], [2, 8], [10, 11], [13, 14], [8, 9, 10], [9, 11, 13]] := rfl
  have hr1_12 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 12 true = [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 13 false = [[1, 14], [2, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[1, 14], [2, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 13 true = [[1, 14], [2, 8], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 14], [2, 8], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 14 false = [[1], [2, 8], [12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[1], [2, 8], [12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 14 true = [[2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 2, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_448) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_448) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_448) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_448) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_448) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km4 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_448) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_448)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km4 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1775) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1775) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1775) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_397)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1775) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_408)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1775) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_403)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1775) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1775) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1775) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_439)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1777 : FcLB (evalCNF [[1, 14], [2, 8], [9, 11, 13], [10, 11, 12], [12, 13, 14], [3, 8, 9, 10]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1776

theorem s_W5_rim_p_1778 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1006

theorem s_W5_rim_p_1779 : FcLB (evalCNF [[11], [7, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1778

theorem s_W5_rim_p_1780 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1779

theorem s_W5_rim_p_1781 : FcLB (evalCNF [[7, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1782 : FcLB (evalCNF [[10, 11], [7, 9, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1781

theorem s_W5_rim_p_1783 : FcLB (evalCNF [[11], [7, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1703

theorem s_W5_rim_p_1784 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1785 : FcLB (evalCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  have hn : isNormCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 false = [[8], [9, 11], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [9, 11], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 true = [[10, 11], [8, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[10, 11], [8, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 false = [[7], [9, 10], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 10], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 true = [[10, 11], [7, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [7, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 false = [[7, 8], [7, 11], [8, 10], [10, 11]] := rfl
  have hn0_9 : isNormCNF [[7, 8], [7, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 true = [[7, 8], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 false = [[11], [7, 8], [8, 9]] := rfl
  have hr1_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 true = [[7, 8], [7, 9, 11]] := rfl
  have hr0_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 false = [[10], [7, 8], [7, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [7, 8], [7, 9]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 true = [[7, 8], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1728) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1782) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1728) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1782)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1784) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1780) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1784) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1780)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1783) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1783) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1731) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1731) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1728) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1728) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1782) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1782)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1783) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1783) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1731) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1731) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1783) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1783) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1731) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1731) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1704)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1783) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1783) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1706)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1786 : FcLB (evalCNF [[10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_989

theorem s_W5_rim_p_1787 : FcLB (evalCNF [[10, 11], [2, 7, 8], [7, 9, 11], [8, 9, 10]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1785 s_W5_rim_p_1786

theorem s_W5_rim_p_1788 : FcLB (evalCNF [[10, 11], [2, 7, 8], [8, 9, 10], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1787

theorem s_W5_rim_p_1789 : FcLB (evalCNF [[14], [10, 11], [2, 7, 8], [8, 9, 10], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1788

theorem s_W5_rim_p_1790 : FcLB (evalCNF [[10, 11], [13, 14], [2, 7, 8], [8, 9, 10], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1788

theorem s_W5_rim_p_1791 : FcLB (evalCNF [[1, 14], [10, 11], [13, 14], [2, 7, 8], [8, 9, 10], [7, 9, 11, 13]]) 12 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1789 s_W5_rim_p_1790

theorem s_W5_rim_p_1792 : FcLB (evalCNF [[1, 14], [10, 11], [13, 14], [2, 7, 8], [3, 8, 9, 10], [7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1791

theorem s_W5_rim_p_1793 : FcLB (evalCNF [[7, 8], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1794 : FcLB (evalCNF [[7, 8], [7, 9, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1793

theorem s_W5_rim_p_1795 : FcLB (evalCNF [[7], [9, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_418

theorem s_W5_rim_p_1796 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_1797 : FcLB (evalCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  have hn : isNormCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 false = [[8], [9, 11], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [9, 11], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 true = [[10, 11], [8, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[10, 11], [8, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 false = [[7], [9, 10], [10, 11]] := rfl
  have hr1_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 true = [[10, 11], [7, 9, 11]] := rfl
  have hr0_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 false = [[7, 8], [7, 11], [8, 10], [10, 11]] := rfl
  have hn0_9 : isNormCNF [[7, 8], [7, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 true = [[7, 8], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 false = [[11], [7, 8], [8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [7, 8], [8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 true = [[7, 8], [7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 false = [[10], [7, 8], [7, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [7, 8], [7, 9]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 true = [[7, 8], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1795) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1795) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1713) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1713) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1713) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1713) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1713) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1713) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1723)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1795) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1795) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1795) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1795) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1795) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1795) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1725)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1710) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1794) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1710) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1794)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1796) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1796) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_237) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_237)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1710) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1710) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1794) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1794)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1798 : FcLB (evalCNF [[7, 9]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_387

theorem s_W5_rim_p_1799 : FcLB (evalCNF [[7], [9]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_390

theorem s_W5_rim_p_1800 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_W5_rim_p_1801 : FcLB (evalCNF [[7], [8]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1800

theorem s_W5_rim_p_1802 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hn0_7 : isNormCNF [[8], [9]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hn1_7 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hn0_9 : isNormCNF [[7], [8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 8]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1799) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1798) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1799) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1798)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1801) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_170) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1801) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_170)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1799) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1799) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1798) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1798)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_1803 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1802

theorem s_W5_rim_p_1804 : FcLB (evalCNF [[7, 8], [7, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1803

theorem s_W5_rim_p_1805 : FcLB (evalCNF [[7, 8], [7, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1797 s_W5_rim_p_1804

theorem s_W5_rim_p_1806 : FcLB (evalCNF [[14], [7, 8], [7, 9, 11], [8, 9, 10], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1805

theorem s_W5_rim_p_1807 : FcLB (evalCNF [[8], [9]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_390

theorem s_W5_rim_p_1808 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_W5_rim_p_1809 : FcLB (evalCNF [[7], [8]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1808

theorem s_W5_rim_p_1810 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hn0_8 : isNormCNF [[7], [9]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hn1_8 : isNormCNF [[7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hn0_9 : isNormCNF [[7], [8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 8]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1807) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1807) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_637) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1807) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1807) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_637) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_637)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1809) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1778) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1809) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1778)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_1811 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1810

theorem s_W5_rim_p_1812 : FcLB (evalCNF [[7, 8], [7, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1811

theorem s_W5_rim_p_1813 : FcLB (evalCNF [[7, 8], [7, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1733 s_W5_rim_p_1812

theorem s_W5_rim_p_1814 : FcLB (evalCNF [[7, 8], [12, 14], [7, 9, 11], [8, 9, 10], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1813

theorem s_W5_rim_p_1815 : FcLB (evalCNF [[1, 14], [7, 8], [12, 14], [7, 9, 11], [8, 9, 10], [10, 11, 12]]) 11 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1806 s_W5_rim_p_1814

theorem s_W5_rim_p_1816 : FcLB (evalCNF [[1, 14], [7, 8], [12, 14], [7, 9, 11], [10, 11, 12], [3, 8, 9, 10]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1815

theorem s_W5_rim_p_1817 : FcLB (evalCNF [[1, 14], [12, 14], [2, 7, 8], [7, 9, 11], [10, 11, 12], [3, 8, 9, 10]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1816

theorem s_W5_rim_p_1818 : FcLB (evalCNF [[7, 8], [7, 9, 13], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1811

theorem s_W5_rim_p_1819 : FcLB (evalCNF [[1], [7, 8], [7, 9, 13], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1818

theorem s_W5_rim_p_1820 : FcLB (evalCNF [[1, 14], [7, 8], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1819

theorem s_W5_rim_p_1821 : FcLB (evalCNF [[7, 8], [7, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1822 : FcLB (evalCNF [[7, 8], [8, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1823 : FcLB (evalCNF [[7, 13], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1824 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1825 : FcLB (evalCNF [[7], [10], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1343

theorem s_W5_rim_p_1826 : FcLB (evalCNF [[8], [12], [7, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_140

theorem s_W5_rim_p_1827 : FcLB (evalCNF [[7], [12], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_672

theorem s_W5_rim_p_1828 : FcLB (evalCNF [[8], [13], [10, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_514

theorem s_W5_rim_p_1829 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]]) 7 :=
  have hn : isNormCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 false = [[8], [13], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [13], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 true = [[8, 10], [10, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 false = [[7], [10], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 true = [[7, 13], [10, 12], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 13], [10, 12], [12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 false = [[8], [12], [7, 13]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [7, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 true = [[7, 8], [7, 13], [12, 13]] := rfl
  have hr0_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 false = [[10], [13], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [13], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 true = [[7, 8], [7, 13], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [7, 13], [8, 10]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 false = [[7], [12], [8, 10]] := rfl
  have hn0_13 : isNormCNF [[7], [12], [8, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 true = [[7, 8], [8, 10], [10, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1825 rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1826 rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1828 rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1824) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_790)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1827 rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1826 rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1825 rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1824) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1827 rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1826 rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1824) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1826 rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1827 rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1824) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1830 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1829

theorem s_W5_rim_p_1831 : FcLB (evalCNF [[1, 14], [7, 8], [7, 13], [8, 10], [10, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1830

theorem s_W5_rim_p_1832 : FcLB (evalCNF [[7, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1006

theorem s_W5_rim_p_1833 : FcLB (evalCNF [[8], [9]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1800

theorem s_W5_rim_p_1834 : FcLB (evalCNF [[7], [9]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1808

theorem s_W5_rim_p_1835 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hn0_8 : isNormCNF [[7], [9]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hn1_8 : isNormCNF [[7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hn0_9 : isNormCNF [[7], [8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 8]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1833) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1833) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_835) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_835)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1833) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1833) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_835) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_835)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1834) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1834) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1832) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1832)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_1836 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1835

theorem s_W5_rim_p_1837 : FcLB (evalCNF [[12], [7, 8], [7, 9], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1836

theorem s_W5_rim_p_1838 : FcLB (evalCNF [[7, 8], [7, 9], [10, 12], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1836

theorem s_W5_rim_p_1839 : FcLB (evalCNF [[7, 8], [7, 9], [10, 12], [12, 14], [8, 9, 10]]) 8 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1837 s_W5_rim_p_1838

theorem s_W5_rim_p_1840 : FcLB (evalCNF [[1, 14], [7, 8], [7, 9], [10, 12], [12, 14], [8, 9, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1839

theorem s_W5_rim_p_1841 : FcLB (evalCNF [[1, 14], [9, 13], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1842 : FcLB (evalCNF [[1, 14], [10, 12]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_503

theorem s_W5_rim_p_1843 : FcLB (evalCNF [[13], [1, 14], [10, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1842

theorem s_W5_rim_p_1844 : FcLB (evalCNF [[14], [9, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_464

theorem s_W5_rim_p_1845 : FcLB (evalCNF [[1, 14], [9, 13]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1844

theorem s_W5_rim_p_1846 : FcLB (evalCNF [[12], [1, 14], [9, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1845

theorem s_W5_rim_p_1847 : FcLB (evalCNF [[12], [1, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_252

theorem s_W5_rim_p_1848 : FcLB (evalCNF [[12], [13], [1, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1847

theorem s_W5_rim_p_1849 : FcLB (evalCNF [[1, 14], [9, 13], [10, 12], [12, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_244 s_W5_rim_p_1841 s_W5_rim_p_1843 s_W5_rim_p_1846 s_W5_rim_p_1848

theorem s_W5_rim_p_1850 : FcLB (evalCNF [[1, 14], [10, 12], [7, 9, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1849

theorem s_W5_rim_p_1851 : FcLB (evalCNF [[1, 14], [7, 8], [7, 9, 13], [12, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1852 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hn0_7 : isNormCNF [[8], [9]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hn1_7 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hn0_9 : isNormCNF [[7], [8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 8]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1834) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1832) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1834) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1833) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1833) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_835) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_835)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1834) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1834) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1832) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1832)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_1853 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1852

theorem s_W5_rim_p_1854 : FcLB (evalCNF [[14], [7, 8], [8, 9], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1853

theorem s_W5_rim_p_1855 : FcLB (evalCNF [[1, 14], [7, 8], [8, 9], [7, 9, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1854

theorem s_W5_rim_p_1856 : FcLB (evalCNF [[12], [1, 14], [7, 8], [8, 9], [7, 9, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1855

theorem s_W5_rim_p_1857 : FcLB (evalCNF [[7, 8], [8, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1858 : FcLB (evalCNF [[8, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1859 : FcLB (evalCNF [[10], [13], [7, 8]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1701

theorem s_W5_rim_p_1860 : FcLB (evalCNF [[7], [8, 10]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_767

theorem s_W5_rim_p_1861 : FcLB (evalCNF [[7], [12], [8, 10]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1860

theorem s_W5_rim_p_1862 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]]) 7 :=
  have hn : isNormCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 false = [[8], [13], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [13], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 true = [[8, 10], [10, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 false = [[7], [10], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 true = [[7, 13], [10, 12], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 13], [10, 12], [12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 false = [[8], [12], [7, 13]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [7, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 true = [[7, 8], [7, 13], [12, 13]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [7, 13], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 false = [[10], [13], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [13], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 true = [[7, 8], [7, 13], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [7, 13], [8, 10]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 false = [[7], [12], [8, 10]] := rfl
  have hn0_13 : isNormCNF [[7], [12], [8, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 true = [[7, 8], [8, 10], [10, 12]] := rfl
  cnf_first_gate (vs := [7, 8, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1825 rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1858) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1826 rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1858) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1859 rfl (le_of_ble rfl) s_W5_rim_p_1824) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1824) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1858) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1824)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1861 rfl (le_of_ble rfl) s_W5_rim_p_1857) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1857) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1858) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1857)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1825 rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1825 rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1824) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1861 rfl (le_of_ble rfl) s_W5_rim_p_1857) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1857) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1823) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1857)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1859 rfl (le_of_ble rfl) s_W5_rim_p_1824) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1824) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1824)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1861 rfl (le_of_ble rfl) s_W5_rim_p_1857) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1857) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1821) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1857)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1861 rfl (le_of_ble rfl) s_W5_rim_p_1857) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1857) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1824) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1857)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1863 : FcLB (evalCNF [[7, 8], [10, 12], [12, 13], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1862

theorem s_W5_rim_p_1864 : FcLB (evalCNF [[1], [7, 8], [10, 12], [12, 13], [7, 9, 13], [8, 9, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1863

theorem s_W5_rim_p_1865 : FcLB (evalCNF [[7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1863

theorem s_W5_rim_p_1866 : FcLB (evalCNF [[1, 14], [9, 10], [10, 12], [12, 13, 14]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1867 : FcLB (evalCNF [[1, 14], [10, 12], [8, 9, 10], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1866

theorem s_W5_rim_p_1868 : FcLB (evalCNF [[1, 14], [9, 13]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1771

theorem s_W5_rim_p_1869 : FcLB (evalCNF [[12], [1, 14], [9, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1868

theorem s_W5_rim_p_1870 : FcLB (evalCNF [[1, 14], [9, 13], [10, 12], [12, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1841 s_W5_rim_p_244 s_W5_rim_p_1869 s_W5_rim_p_251 s_W5_rim_p_254

theorem s_W5_rim_p_1871 : FcLB (evalCNF [[8], [1, 14], [9, 13], [10, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1870

theorem s_W5_rim_p_1872 : FcLB (evalCNF [[7, 8], [10, 12], [7, 9, 13], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1818

theorem s_W5_rim_p_1873 : FcLB (evalCNF [[14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1872

theorem s_W5_rim_p_1874 : FcLB (evalCNF [[7], [1, 14], [9, 10], [10, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1866

theorem s_W5_rim_p_1875 : FcLB (evalCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]]) 11 :=
  have hn : isNormCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 1 false = [[14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10]] := rfl
  have hn0_1 : isNormCNF [[14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 1 true = [[7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 7 false = [[8], [1, 14], [9, 13], [10, 12], [12, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 14], [9, 13], [10, 12], [12, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 7 true = [[1, 14], [10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 14], [10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 8 false = [[7], [1, 14], [9, 10], [10, 12], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 14], [9, 10], [10, 12], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 8 true = [[1, 14], [10, 12], [7, 9, 13], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 14], [10, 12], [7, 9, 13], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 9 false = [[1, 14], [7, 8], [7, 13], [8, 10], [10, 12], [12, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 14], [7, 8], [7, 13], [8, 10], [10, 12], [12, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 9 true = [[1, 14], [7, 8], [10, 12], [12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[1, 14], [7, 8], [10, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 10 false = [[12], [1, 14], [7, 8], [8, 9], [7, 9, 13]] := rfl
  have hr1_10 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 10 true = [[1, 14], [7, 8], [7, 9, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[1, 14], [7, 8], [7, 9, 13], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 12 false = [[10], [1, 14], [7, 8], [13, 14], [7, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[10], [1, 14], [7, 8], [13, 14], [7, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 12 true = [[1, 14], [7, 8], [7, 9, 13], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[1, 14], [7, 8], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 13 false = [[1, 14], [7, 8], [7, 9], [10, 12], [12, 14], [8, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[1, 14], [7, 8], [7, 9], [10, 12], [12, 14], [8, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 13 true = [[1, 14], [7, 8], [10, 12], [8, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[1, 14], [7, 8], [10, 12], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 14 false = [[1], [7, 8], [10, 12], [12, 13], [7, 9, 13], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[1], [7, 8], [10, 12], [12, 13], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [8, 9, 10], [12, 13, 14]] 14 true = [[7, 8], [10, 12], [7, 9, 13], [8, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [10, 12], [7, 9, 13], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [1, 7, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1873) (fg_km4 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1865) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1865)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km5 hn hn0_8 hr1_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1867 rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km6 hn hn1_7 hr1_7 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1851 rfl (le_of_ble rfl) s_W5_rim_p_1856)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km5 hn hn0_12 hr1_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1867 rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1820)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1871) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1850) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1850)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km6 hn hn0_8 hr0_8 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1851 rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1850)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1874 rfl (le_of_ble rfl) s_W5_rim_p_1850) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1820) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1850) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1850)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1850)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1850)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1820)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1831) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km5 hn hn0_12 hr1_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1851 rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1820)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1856) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1820)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km4 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1820)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1840) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_1864)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1876 : FcLB (evalCNF [[1, 14], [7, 8], [10, 12], [7, 9, 13], [12, 13, 14], [3, 8, 9, 10]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1875

theorem s_W5_rim_p_1877 : FcLB (evalCNF [[1, 14], [10, 12], [2, 7, 8], [7, 9, 13], [12, 13, 14], [3, 8, 9, 10]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1876

theorem s_W5_rim_p_1878 : FcLB (evalCNF [[8], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_828

theorem s_W5_rim_p_1879 : FcLB (evalCNF [[2, 8], [8, 9], [11, 12], [12, 13], [9, 11, 13]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1878 s_W5_rim_p_829

theorem s_W5_rim_p_1880 : FcLB (evalCNF [[2, 8], [11, 12], [12, 13], [3, 8, 9], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1879

theorem s_W5_rim_p_1881 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hn0_7 : isNormCNF [[8], [9]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hn1_7 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hn0_8 : isNormCNF [[7], [9]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hn1_8 : isNormCNF [[7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1807) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1807) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_637) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_637)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1809) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1778) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1809) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1778)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1809) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1778) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1809) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1778)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_1882 : FcLB (evalCNF [[7, 9], [8, 9], [2, 7, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1881

theorem s_W5_rim_p_1883 : FcLB (evalCNF [[8, 9], [2, 7, 8], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1882

theorem s_W5_rim_p_1884 : FcLB (evalCNF [[2, 7, 8], [3, 8, 9], [7, 9, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1883

theorem s_W5_rim_p_1885 : FcLB (evalCNF [[2, 7, 8], [3, 8, 9], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1884

theorem s_W5_rim_p_1886 : FcLB (evalCNF [[8], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_160

theorem s_W5_rim_p_1887 : FcLB (evalCNF [[7, 8], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_160

theorem s_W5_rim_p_1888 : FcLB (evalCNF [[3, 8], [7, 8], [11, 12], [12, 13], [7, 11, 13]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1886 s_W5_rim_p_1887

theorem s_W5_rim_p_1889 : FcLB (evalCNF [[3, 8], [11, 12], [12, 13], [2, 7, 8], [7, 11, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1888

theorem s_W5_rim_p_1890 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hn0_7 : isNormCNF [[8], [9]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hn1_7 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hn0_8 : isNormCNF [[7], [9]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hn1_8 : isNormCNF [[7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1799) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1798) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1799) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1798)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1801) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_170) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1801) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_170)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1801) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_170) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1801) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_170)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_1891 : FcLB (evalCNF [[7, 9], [8, 9], [2, 7, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1890

theorem s_W5_rim_p_1892 : FcLB (evalCNF [[7, 9], [2, 7, 8], [3, 8, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1891

theorem s_W5_rim_p_1893 : FcLB (evalCNF [[12], [7, 9], [2, 7, 8], [3, 8, 9]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1892

theorem s_W5_rim_p_1894 : FcLB (evalCNF [[11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1675

theorem s_W5_rim_p_1895 : FcLB (evalCNF [[7, 8], [11, 12], [12, 13], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1672

theorem s_W5_rim_p_1896 : FcLB (evalCNF [[11, 12], [12, 13], [2, 7, 8], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1895

theorem s_W5_rim_p_1897 : FcLB (evalCNF [[7, 8], [3, 8, 9], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1803

theorem s_W5_rim_p_1898 : FcLB (evalCNF [[2, 7, 8], [3, 8, 9], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1897

theorem s_W5_rim_p_1899 : FcLB (evalCNF [[8, 9], [2, 7, 8], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1882

theorem s_W5_rim_p_1900 : FcLB (evalCNF [[2, 7, 8], [3, 8, 9], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1899

theorem s_W5_rim_p_1901 : FcLB (evalCNF [[12], [2, 7, 8], [3, 8, 9], [7, 9, 11]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1900

theorem s_W5_rim_p_1902 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1802

theorem s_W5_rim_p_1903 : FcLB (evalCNF [[7, 8], [3, 8, 9], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1902

theorem s_W5_rim_p_1904 : FcLB (evalCNF [[2, 7, 8], [3, 8, 9], [7, 9, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1903

theorem s_W5_rim_p_1905 : FcLB (evalCNF [[12], [2, 7, 8], [3, 8, 9], [7, 9, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1884

theorem s_W5_rim_p_1906 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1852

theorem s_W5_rim_p_1907 : FcLB (evalCNF [[12], [7, 8], [8, 9], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1906

theorem s_W5_rim_p_1908 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1853

theorem s_W5_rim_p_1909 : FcLB (evalCNF [[8], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_207

theorem s_W5_rim_p_1910 : FcLB (evalCNF [[12], [7, 8], [8, 9], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1853

theorem s_W5_rim_p_1911 : FcLB (evalCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 8 :=
  have hn : isNormCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 false = [[8], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 true = [[8, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 8 false = [[7], [9], [11, 12], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [9], [11, 12], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 8 true = [[11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 false = [[8], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[8], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 true = [[7, 8], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 false = [[12], [7, 8], [8, 9], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [7, 8], [8, 9], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 true = [[7, 8], [8, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 false = [[11], [13], [7, 8], [8, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [7, 8], [8, 9]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 true = [[7, 8], [8, 9], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [8, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 false = [[12], [7, 8], [8, 9], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [7, 8], [8, 9], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 true = [[7, 8], [8, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1910) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_399)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1224)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1910) (fg_km3 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1224) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1224) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1224)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1224) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1224)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1910) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908) (fg_km4 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1910) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908) (fg_km4 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1910) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1907) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1908)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1912 : FcLB (evalCNF [[7, 8], [11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1911

theorem s_W5_rim_p_1913 : FcLB (evalCNF [[12], [7, 8], [8, 9], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1803

theorem s_W5_rim_p_1914 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1902

theorem s_W5_rim_p_1915 : FcLB (evalCNF [[12], [7, 8], [8, 9], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1902

theorem s_W5_rim_p_1916 : FcLB (evalCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 8 :=
  have hn : isNormCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 false = [[8], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 true = [[8, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 8 false = [[7], [9], [11, 12], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [9], [11, 12], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 8 true = [[11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 false = [[8], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hr1_9 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 true = [[7, 8], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 false = [[12], [7, 8], [8, 9], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [7, 8], [8, 9], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 true = [[7, 8], [8, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 false = [[11], [13], [7, 8], [8, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [7, 8], [8, 9]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 true = [[7, 8], [8, 9], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [8, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 false = [[12], [7, 8], [8, 9], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [7, 8], [8, 9], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 true = [[7, 8], [8, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1226)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1915) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914) (fg_km4 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_399) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1226)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1915) (fg_km3 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1226) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1226) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1226)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1226) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1226)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1915) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1909)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1915) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914) (fg_km4 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1915) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1913) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1914)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1917 : FcLB (evalCNF [[8, 9], [11, 12], [12, 13], [2, 7, 8], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1916

theorem s_W5_rim_p_1918 : FcLB (evalCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]]) 11 :=
  have hn : isNormCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 2 false = [[7, 8], [11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]] := rfl
  have hn0_2 : isNormCNF [[7, 8], [11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]] = true := rfl
  have hr1_2 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 2 true = [[11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 3 false = [[8, 9], [11, 12], [12, 13], [2, 7, 8], [7, 9, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[8, 9], [11, 12], [12, 13], [2, 7, 8], [7, 9, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 3 true = [[11, 12], [12, 13], [2, 7, 8], [7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[11, 12], [12, 13], [2, 7, 8], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 7 false = [[2, 8], [11, 12], [12, 13], [3, 8, 9], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2, 8], [11, 12], [12, 13], [3, 8, 9], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 7 true = [[11, 12], [12, 13], [3, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[11, 12], [12, 13], [3, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 8 false = [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn0_8 : isNormCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr1_8 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 8 true = [[11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 9 false = [[3, 8], [11, 12], [12, 13], [2, 7, 8], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3, 8], [11, 12], [12, 13], [2, 7, 8], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 9 true = [[11, 12], [12, 13], [2, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [12, 13], [2, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 11 false = [[12], [2, 7, 8], [3, 8, 9], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [2, 7, 8], [3, 8, 9], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 11 true = [[12, 13], [2, 7, 8], [3, 8, 9]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [2, 7, 8], [3, 8, 9]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 12 false = [[11], [13], [2, 7, 8], [3, 8, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [2, 7, 8], [3, 8, 9]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 12 true = [[2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 13 false = [[12], [2, 7, 8], [3, 8, 9], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [2, 7, 8], [3, 8, 9], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [12, 13], [2, 7, 8], [3, 8, 9], [7, 9, 11, 13]] 13 true = [[11, 12], [2, 7, 8], [3, 8, 9]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [2, 7, 8], [3, 8, 9]] = true := rfl
  cnf_first_gate (vs := [2, 3, 7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W5_rim_p_1912) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km4 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W5_rim_p_1912) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1912) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1912) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1912) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1894) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1912) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1894) (fg_km2_d2 hn hn1_2 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1901) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1912) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1901) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1894)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896) (fg_km4 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1917) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1896)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1905) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1901) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1880)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1905) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885) (fg_km3 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1901) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1901) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1458)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1905) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1901) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1889)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1905) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_11 hr1_11 hr0_12 hr0_11 rfl (Or.inr ⟨rfl, hn0_12, rfl⟩) (Or.inr ⟨rfl, hn1_11, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1904) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1901) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1905) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1901) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_11 hr1_11 hr1_13 hr0_11 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn1_11, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1893)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1901) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_12 hr0_12 hr1_13 hr1_12 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn0_12, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1898) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1885)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1919 : FcLB (evalCNF [[11, 12], [2, 7, 8], [3, 8, 9], [12, 13, 14], [7, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1918

theorem s_W5_rim_p_1920 : FcLB (evalCNF [[1, 14], [11, 12], [2, 7, 8], [3, 8, 9], [12, 13, 14], [7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1919

theorem s_W5_rim_p_1921 : FcLB (evalCNF [[3, 8], [11, 12], [2, 7, 8], [7, 11, 13], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1889

theorem s_W5_rim_p_1922 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1923 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11], [13, 14], [7, 11, 13]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_74 s_W5_rim_p_1922

theorem s_W5_rim_p_1924 : FcLB (evalCNF [[7, 8], [13, 14], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1925 : FcLB (evalCNF [[7], [13, 14]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_58

theorem s_W5_rim_p_1926 : FcLB (evalCNF [[7, 8], [13, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1925

theorem s_W5_rim_p_1927 : FcLB (evalCNF [[11], [7, 8], [13, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1926

theorem s_W5_rim_p_1928 : FcLB (evalCNF [[7], [10, 11]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_225

theorem s_W5_rim_p_1929 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1928

theorem s_W5_rim_p_1930 : FcLB (evalCNF [[13], [7, 8], [10, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1929

theorem s_W5_rim_p_1931 : FcLB (evalCNF [[13], [7, 8]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1778

theorem s_W5_rim_p_1932 : FcLB (evalCNF [[11], [13], [7, 8]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1931

theorem s_W5_rim_p_1933 : FcLB (evalCNF [[7, 8], [10, 11], [13, 14], [7, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1924 s_W5_rim_p_220 s_W5_rim_p_1927 s_W5_rim_p_1930 s_W5_rim_p_1932

theorem s_W5_rim_p_1934 : FcLB (evalCNF [[7, 8], [10, 11], [13, 14], [3, 8, 10], [7, 11, 13]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1923 s_W5_rim_p_1933

theorem s_W5_rim_p_1935 : FcLB (evalCNF [[10, 11], [13, 14], [2, 7, 8], [3, 8, 10], [7, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1934

theorem s_W5_rim_p_1936 : FcLB (evalCNF [[8], [11, 13], [12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_196

theorem s_W5_rim_p_1937 : FcLB (evalCNF [[8, 10], [11, 13], [12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_196

theorem s_W5_rim_p_1938 : FcLB (evalCNF [[2, 8], [8, 10], [11, 13], [12, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1936 s_W5_rim_p_1937

theorem s_W5_rim_p_1939 : FcLB (evalCNF [[2, 8], [11, 13], [12, 13], [3, 8, 10], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1938

theorem s_W5_rim_p_1940 : FcLB (evalCNF [[2, 8], [11, 13], [3, 8, 10], [10, 11, 12], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1939

theorem s_W5_rim_p_1941 : FcLB (evalCNF [[7, 8], [7, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1942 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1943 : FcLB (evalCNF [[7, 13], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1944 : FcLB (evalCNF [[10], [13], [7, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1931

theorem s_W5_rim_p_1945 : FcLB (evalCNF [[7, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1006

theorem s_W5_rim_p_1946 : FcLB (evalCNF [[8], [7, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1945

theorem s_W5_rim_p_1947 : FcLB (evalCNF [[8], [12], [7, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1946

theorem s_W5_rim_p_1948 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]]) 7 :=
  have hn : isNormCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 false = [[8], [13], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [13], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 true = [[8, 10], [10, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 false = [[7], [10], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 true = [[7, 13], [10, 12], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 13], [10, 12], [12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 false = [[8], [12], [7, 13]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [7, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 true = [[7, 8], [7, 13], [12, 13]] := rfl
  have hr0_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 false = [[10], [13], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [13], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 true = [[7, 8], [7, 13], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [7, 13], [8, 10]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 false = [[7], [12], [8, 10]] := rfl
  have hn0_13 : isNormCNF [[7], [12], [8, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 true = [[7, 8], [8, 10], [10, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1828 rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_1943) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_790)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1947 rfl (le_of_ble rfl) s_W5_rim_p_1941) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1941) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1941)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1828 rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1942) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_790)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1828 rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_790) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_790)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1947 rfl (le_of_ble rfl) s_W5_rim_p_1941) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1941) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1943) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1941)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1944 rfl (le_of_ble rfl) s_W5_rim_p_1942) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1942) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1943) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1942)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1827 rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1943) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1947 rfl (le_of_ble rfl) s_W5_rim_p_1941) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1942) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1941) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1941)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1947 rfl (le_of_ble rfl) s_W5_rim_p_1941) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1941) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1941)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1944 rfl (le_of_ble rfl) s_W5_rim_p_1942) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1822) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1942) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1942)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1949 : FcLB (evalCNF [[7, 13], [8, 10], [10, 12], [12, 13], [2, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1948

theorem s_W5_rim_p_1950 : FcLB (evalCNF [[7, 13], [10, 12], [12, 13], [2, 7, 8], [3, 8, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1949

theorem s_W5_rim_p_1951 : FcLB (evalCNF [[7, 13], [10, 12], [2, 7, 8], [3, 8, 10], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1950

theorem s_W5_rim_p_1952 : FcLB (evalCNF [[12], [7, 8], [7, 11], [8, 10]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_31

theorem s_W5_rim_p_1953 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1954 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [12, 14], [10, 11, 12]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1952 s_W5_rim_p_1953

theorem s_W5_rim_p_1955 : FcLB (evalCNF [[8, 10], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1956 : FcLB (evalCNF [[7, 11], [8, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1957 : FcLB (evalCNF [[8, 10], [12, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_501

theorem s_W5_rim_p_1958 : FcLB (evalCNF [[11], [8, 10], [12, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1957

theorem s_W5_rim_p_1959 : FcLB (evalCNF [[7, 11], [8, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1356

theorem s_W5_rim_p_1960 : FcLB (evalCNF [[12], [7, 11], [8, 10]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1959

theorem s_W5_rim_p_1961 : FcLB (evalCNF [[11], [12], [8, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_672

theorem s_W5_rim_p_1962 : FcLB (evalCNF [[7, 11], [8, 10], [12, 14], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1955 s_W5_rim_p_1956 s_W5_rim_p_1958 s_W5_rim_p_1960 s_W5_rim_p_1961

theorem s_W5_rim_p_1963 : FcLB (evalCNF [[7, 11], [8, 10], [12, 14], [2, 7, 8], [10, 11, 12]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1954 s_W5_rim_p_1962

theorem s_W5_rim_p_1964 : FcLB (evalCNF [[7, 11], [12, 14], [2, 7, 8], [3, 8, 10], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1963

theorem s_W5_rim_p_1965 : FcLB (evalCNF [[7, 11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_203

theorem s_W5_rim_p_1966 : FcLB (evalCNF [[7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1965

theorem s_W5_rim_p_1967 : FcLB (evalCNF [[2, 7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1966

theorem s_W5_rim_p_1968 : FcLB (evalCNF [[10, 11], [13, 14], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1969 : FcLB (evalCNF [[2, 7], [13, 14], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1970 : FcLB (evalCNF [[10, 11], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_175

theorem s_W5_rim_p_1971 : FcLB (evalCNF [[7], [10, 11], [13, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1970

theorem s_W5_rim_p_1972 : FcLB (evalCNF [[2, 7], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1263

theorem s_W5_rim_p_1973 : FcLB (evalCNF [[11], [2, 7], [13, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1972

theorem s_W5_rim_p_1974 : FcLB (evalCNF [[7], [11], [13, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_166

theorem s_W5_rim_p_1975 : FcLB (evalCNF [[2, 7], [10, 11], [13, 14], [7, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1968 s_W5_rim_p_1969 s_W5_rim_p_1971 s_W5_rim_p_1973 s_W5_rim_p_1974

theorem s_W5_rim_p_1976 : FcLB (evalCNF [[2, 7], [3, 10], [10, 11], [13, 14], [7, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1975

theorem s_W5_rim_p_1977 : FcLB (evalCNF [[3, 10], [11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_189

theorem s_W5_rim_p_1978 : FcLB (evalCNF [[2], [3, 10], [11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1977

theorem s_W5_rim_p_1979 : FcLB (evalCNF [[7, 11], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1980 : FcLB (evalCNF [[3, 10], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1981 : FcLB (evalCNF [[7, 11], [12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1252

theorem s_W5_rim_p_1982 : FcLB (evalCNF [[10], [7, 11], [12, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1981

theorem s_W5_rim_p_1983 : FcLB (evalCNF [[3, 10], [12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1061

theorem s_W5_rim_p_1984 : FcLB (evalCNF [[11], [3, 10], [12, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1983

theorem s_W5_rim_p_1985 : FcLB (evalCNF [[11], [12, 14]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_500

theorem s_W5_rim_p_1986 : FcLB (evalCNF [[10], [11], [12, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1985

theorem s_W5_rim_p_1987 : FcLB (evalCNF [[3, 10], [7, 11], [12, 14], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1979 s_W5_rim_p_1980 s_W5_rim_p_1982 s_W5_rim_p_1984 s_W5_rim_p_1986

theorem s_W5_rim_p_1988 : FcLB (evalCNF [[2, 7], [3, 10], [7, 11], [12, 14], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1987

theorem s_W5_rim_p_1989 : FcLB (evalCNF [[2, 7], [7, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1990 : FcLB (evalCNF [[10], [2, 7], [7, 13], [12, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1989

theorem s_W5_rim_p_1991 : FcLB (evalCNF [[2, 7], [7, 13], [10, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1992 : FcLB (evalCNF [[2, 7], [3, 10], [7, 13], [10, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1990 s_W5_rim_p_1991

theorem s_W5_rim_p_1993 : FcLB (evalCNF [[2, 7], [3, 10], [7, 13], [10, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1992

theorem s_W5_rim_p_1994 : FcLB (evalCNF [[11, 12], [7, 11, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_341

theorem s_W5_rim_p_1995 : FcLB (evalCNF [[7, 11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1994

theorem s_W5_rim_p_1996 : FcLB (evalCNF [[3, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1995

theorem s_W5_rim_p_1997 : FcLB (evalCNF [[2, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1965

theorem s_W5_rim_p_1998 : FcLB (evalCNF [[2, 7], [3, 10], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1999 : FcLB (evalCNF [[2, 7], [11, 12], [7, 11, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_208

end FcKernel.Certs
