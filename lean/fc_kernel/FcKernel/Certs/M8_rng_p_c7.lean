import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0
import FcKernel.Certs.M8_rng_p_c1
import FcKernel.Certs.M8_rng_p_c2
import FcKernel.Certs.M8_rng_p_c3
import FcKernel.Certs.M8_rng_p_c4
import FcKernel.Certs.M8_rng_p_c5
import FcKernel.Certs.M8_rng_p_c6

namespace FcKernel.Certs

theorem s_M8_rng_p_1750 : FcLB (evalCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 9 :=
  have hn : isNormCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 8 false = [[9], [15], [10, 18], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 18], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 8 true = [[10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 9 false = [[8], [10, 17], [10, 18], [14, 17], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10, 17], [10, 18], [14, 17], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 9 true = [[8, 15], [10, 18], [14, 17], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 18], [14, 17], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 10 false = [[18], [8, 9], [8, 15], [9, 17], [14, 17]] := rfl
  have hn0_10 : isNormCNF [[18], [8, 9], [8, 15], [9, 17], [14, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 10 true = [[8, 9], [8, 15], [14, 17], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [14, 17], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 14 false = [[17], [8, 9], [8, 15], [10, 18], [15, 18]] := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 14 true = [[8, 9], [8, 15], [10, 18], [9, 10, 17]] := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 15 false = [[8], [10, 18], [14, 17], [14, 18], [9, 10, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [10, 18], [14, 17], [14, 18], [9, 10, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 15 true = [[8, 9], [10, 18], [14, 17], [9, 10, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [10, 18], [14, 17], [9, 10, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 17 false = [[14], [8, 9], [8, 15], [9, 10], [10, 18]] := rfl
  have hn0_17 : isNormCNF [[14], [8, 9], [8, 15], [9, 10], [10, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 17 true = [[8, 9], [8, 15], [10, 18], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 15], [10, 18], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 18 false = [[10], [8, 9], [8, 15], [14, 15], [14, 17]] := rfl
  have hn0_18 : isNormCNF [[10], [8, 9], [8, 15], [14, 15], [14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 18 true = [[8, 9], [8, 15], [14, 17], [9, 10, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 15], [14, 17], [9, 10, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 14, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1736) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1735) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1734) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1734) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1749) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1748) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1734) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1734) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1738) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1734) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1734)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_43)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1736) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1736) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1735) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1735)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1738) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1738) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_43)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_43)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_43)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1738) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1738) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1751 : FcLB (evalCNF [[10, 17], [10, 18], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1752 : FcLB (evalCNF [[15], [10, 17], [10, 18], [14, 17]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1751

theorem s_M8_rng_p_1753 : FcLB (evalCNF [[8, 15], [10, 17], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1752 s_M8_rng_p_44

theorem s_M8_rng_p_1754 : FcLB (evalCNF [[8, 15], [10, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_380

theorem s_M8_rng_p_1755 : FcLB (evalCNF [[14], [8, 15], [10, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1754

theorem s_M8_rng_p_1756 : FcLB (evalCNF [[18], [14, 17]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1711

theorem s_M8_rng_p_1757 : FcLB (evalCNF [[10, 18], [14, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1756

theorem s_M8_rng_p_1758 : FcLB (evalCNF [[15], [10, 18], [14, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1757

theorem s_M8_rng_p_1759 : FcLB (evalCNF [[14], [15], [10, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_643

theorem s_M8_rng_p_1760 : FcLB (evalCNF [[8, 15], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_928 s_M8_rng_p_1733 s_M8_rng_p_1755 s_M8_rng_p_1758 s_M8_rng_p_1759

theorem s_M8_rng_p_1761 : FcLB (evalCNF [[8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1753 s_M8_rng_p_1760

theorem s_M8_rng_p_1762 : FcLB (evalCNF [[8, 15], [10, 18], [14, 17], [8, 9, 16], [9, 10, 17], [14, 15, 18]]) 11 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1750 s_M8_rng_p_1761

theorem s_M8_rng_p_1763 : FcLB (evalCNF [[8, 15], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1762

theorem s_M8_rng_p_1764 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1590

theorem s_M8_rng_p_1765 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1764

theorem s_M8_rng_p_1766 : FcLB (evalCNF [[11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_597

theorem s_M8_rng_p_1767 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1766

theorem s_M8_rng_p_1768 : FcLB (evalCNF [[10, 17], [14, 17], [10, 11, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_93

theorem s_M8_rng_p_1769 : FcLB (evalCNF [[10, 17], [14, 17], [10, 11, 18], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1162 s_M8_rng_p_1768

theorem s_M8_rng_p_1770 : FcLB (evalCNF [[12], [10, 17], [14, 17], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1769

theorem s_M8_rng_p_1771 : FcLB (evalCNF [[10, 17], [14, 17], [14, 15, 18]]) 5 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1029

theorem s_M8_rng_p_1772 : FcLB (evalCNF [[10, 17], [14, 17], [10, 11, 18], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_44 s_M8_rng_p_1771

theorem s_M8_rng_p_1773 : FcLB (evalCNF [[10, 17], [11, 12], [14, 17], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1772

theorem s_M8_rng_p_1774 : FcLB (evalCNF [[10, 17], [11, 12], [12, 16], [14, 17], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1770 s_M8_rng_p_1773

theorem s_M8_rng_p_1775 : FcLB (evalCNF [[11, 12], [12, 16], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1774

theorem s_M8_rng_p_1776 : FcLB (evalCNF [[9, 10], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1677

theorem s_M8_rng_p_1777 : FcLB (evalCNF [[11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1776

theorem s_M8_rng_p_1778 : FcLB (evalCNF [[11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1777

theorem s_M8_rng_p_1779 : FcLB (evalCNF [[8, 15], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1761

theorem s_M8_rng_p_1780 : FcLB (evalCNF [[8, 15], [11, 12], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1779

theorem s_M8_rng_p_1781 : FcLB (evalCNF [[17], [8, 15], [11, 12], [11, 18], [12, 16], [15, 18], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1590

theorem s_M8_rng_p_1782 : FcLB (evalCNF [[9, 17], [12, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1783 : FcLB (evalCNF [[9, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1513

theorem s_M8_rng_p_1784 : FcLB (evalCNF [[8], [9, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1783

theorem s_M8_rng_p_1785 : FcLB (evalCNF [[8, 15], [9, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_921

theorem s_M8_rng_p_1786 : FcLB (evalCNF [[16], [8, 15], [9, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1785

theorem s_M8_rng_p_1787 : FcLB (evalCNF [[16], [9, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_971

theorem s_M8_rng_p_1788 : FcLB (evalCNF [[8], [16], [9, 17]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1787

theorem s_M8_rng_p_1789 : FcLB (evalCNF [[8, 15], [9, 17], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1782 s_M8_rng_p_1000 s_M8_rng_p_1784 s_M8_rng_p_1786 s_M8_rng_p_1788

theorem s_M8_rng_p_1790 : FcLB (evalCNF [[11], [8, 15], [9, 17], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1789

theorem s_M8_rng_p_1791 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1789

theorem s_M8_rng_p_1792 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1790 s_M8_rng_p_1791

theorem s_M8_rng_p_1793 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [8, 9, 16], [14, 15, 18]]) 12 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1781 s_M8_rng_p_1792

theorem s_M8_rng_p_1794 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1795 : FcLB (evalCNF [[16], [10, 11], [10, 17], [11, 12]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1794

theorem s_M8_rng_p_1796 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1797 : FcLB (evalCNF [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1795 s_M8_rng_p_1796

theorem s_M8_rng_p_1798 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1797

theorem s_M8_rng_p_1799 : FcLB (evalCNF [[10, 11], [10, 17], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1800 : FcLB (evalCNF [[15], [10, 11], [10, 17], [14, 17]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1799

theorem s_M8_rng_p_1801 : FcLB (evalCNF [[10, 11], [10, 17], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1802 : FcLB (evalCNF [[8, 15], [10, 11], [10, 17], [14, 15], [14, 17]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1800 s_M8_rng_p_1801

theorem s_M8_rng_p_1803 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [10, 17], [14, 15], [14, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1802

theorem s_M8_rng_p_1804 : FcLB (evalCNF [[17], [10, 11], [11, 12], [12, 16]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_411

theorem s_M8_rng_p_1805 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1806 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 16], [14, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1804 s_M8_rng_p_1805

theorem s_M8_rng_p_1807 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1806

theorem s_M8_rng_p_1808 : FcLB (evalCNF [[8], [10, 11], [11, 12], [12, 16]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1641

theorem s_M8_rng_p_1809 : FcLB (evalCNF [[8, 16], [10, 11], [11, 12], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1810 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1808 s_M8_rng_p_1809

theorem s_M8_rng_p_1811 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16], [14, 15]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1810

theorem s_M8_rng_p_1812 : FcLB (evalCNF [[8, 16], [11, 12], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1813 : FcLB (evalCNF [[15], [8, 16], [11, 12], [12, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1812

theorem s_M8_rng_p_1814 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1815 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1813 s_M8_rng_p_1814

theorem s_M8_rng_p_1816 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15], [14, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1815

theorem s_M8_rng_p_1817 : FcLB (evalCNF [[8, 16], [11, 12], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1818 : FcLB (evalCNF [[10], [8, 16], [11, 12], [12, 16]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1817

theorem s_M8_rng_p_1819 : FcLB (evalCNF [[8, 16], [10, 11], [11, 12], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1820 : FcLB (evalCNF [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1818 s_M8_rng_p_1819

theorem s_M8_rng_p_1821 : FcLB (evalCNF [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1820

theorem s_M8_rng_p_1822 : FcLB (evalCNF [[8, 15], [8, 16], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1823 : FcLB (evalCNF [[14], [8, 15], [8, 16], [12, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1822

theorem s_M8_rng_p_1824 : FcLB (evalCNF [[8, 15], [8, 16], [12, 16], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1825 : FcLB (evalCNF [[8, 15], [8, 16], [12, 16], [14, 15], [14, 17]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1823 s_M8_rng_p_1824

theorem s_M8_rng_p_1826 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [12, 16], [14, 15], [14, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1825

theorem s_M8_rng_p_1827 : FcLB (evalCNF [[14], [10, 11], [10, 17], [11, 12]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1226

theorem s_M8_rng_p_1828 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1829 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [14, 15], [14, 17]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1827 s_M8_rng_p_1828

theorem s_M8_rng_p_1830 : FcLB (evalCNF [[8, 15], [10, 11], [10, 17], [11, 12], [14, 15], [14, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1829

theorem s_M8_rng_p_1831 : FcLB (evalCNF [[17], [8, 16], [10, 11], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1819

theorem s_M8_rng_p_1832 : FcLB (evalCNF [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1831

theorem s_M8_rng_p_1833 : FcLB (evalCNF [[14], [10, 11], [10, 17], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1796

theorem s_M8_rng_p_1834 : FcLB (evalCNF [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1833

theorem s_M8_rng_p_1835 : FcLB (evalCNF [[8, 15], [8, 16], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1836 : FcLB (evalCNF [[12], [8, 15], [8, 16], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1835

theorem s_M8_rng_p_1837 : FcLB (evalCNF [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1836

theorem s_M8_rng_p_1838 : FcLB (evalCNF [[17], [8, 15], [8, 16], [12, 16], [14, 15]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1824

theorem s_M8_rng_p_1839 : FcLB (evalCNF [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1838

theorem s_M8_rng_p_1840 : FcLB (evalCNF [[14], [8, 15], [8, 16], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1814

theorem s_M8_rng_p_1841 : FcLB (evalCNF [[10], [14], [8, 15], [8, 16], [11, 12], [12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1840

theorem s_M8_rng_p_1842 : FcLB (evalCNF [[8, 15], [10, 17], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1843 : FcLB (evalCNF [[11], [8, 15], [10, 17], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1842

theorem s_M8_rng_p_1844 : FcLB (evalCNF [[11], [16], [8, 15], [10, 17], [14, 15], [14, 17]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1843

theorem s_M8_rng_p_1845 : FcLB (evalCNF [[15], [10, 11], [10, 17], [11, 12], [14, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1828

theorem s_M8_rng_p_1846 : FcLB (evalCNF [[15], [16], [10, 11], [10, 17], [11, 12], [14, 17]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1845

theorem s_M8_rng_p_1847 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]]) 11 :=
  have hn : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 8 false = [[15], [16], [10, 11], [10, 17], [11, 12], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [10, 11], [10, 17], [11, 12], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 8 true = [[10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 10 false = [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]] := rfl
  have hn0_10 : isNormCNF [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 10 true = [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15], [14, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 11 false = [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 11 true = [[8, 15], [8, 16], [10, 17], [12, 16], [14, 15], [14, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [8, 16], [10, 17], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 12 false = [[11], [16], [8, 15], [10, 17], [14, 15], [14, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 12 true = [[8, 15], [8, 16], [10, 11], [10, 17], [14, 15], [14, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 14 false = [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 14 true = [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16]] := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 15 false = [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 15 true = [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 16 false = [[8], [12], [10, 11], [10, 17], [14, 15], [14, 17]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [10, 11], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 16 true = [[8, 15], [10, 11], [10, 17], [11, 12], [14, 15], [14, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [10, 11], [10, 17], [11, 12], [14, 15], [14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 17 false = [[10], [14], [8, 15], [8, 16], [11, 12], [12, 16]] := rfl
  have hn0_17 : isNormCNF [[10], [14], [8, 15], [8, 16], [11, 12], [12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 17 true = [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 12, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1846 rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1846 rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1846 rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1832 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1846 rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1846 rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1846 rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1839 rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1844 rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1832 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1839 rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1839 rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1841 rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1844 rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1832 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1834 rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1837 rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1841 rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1832 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1844 rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1844 rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1841 rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1832 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1832 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1832 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1834 rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1841 rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1841 rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1848 : FcLB (evalCNF [[8, 15], [10, 11], [11, 12], [12, 16], [14, 15], [14, 17], [8, 9, 16], [9, 10, 17]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1847

theorem s_M8_rng_p_1849 : FcLB (evalCNF [[14, 17], [14, 18], [10, 11, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_190

theorem s_M8_rng_p_1850 : FcLB (evalCNF [[14, 17], [14, 18], [9, 10, 17], [10, 11, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1031 s_M8_rng_p_1849

theorem s_M8_rng_p_1851 : FcLB (evalCNF [[12], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1850

theorem s_M8_rng_p_1852 : FcLB (evalCNF [[11, 12], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1075

theorem s_M8_rng_p_1853 : FcLB (evalCNF [[11, 12], [12, 16], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1851 s_M8_rng_p_1852

theorem s_M8_rng_p_1854 : FcLB (evalCNF [[8], [11, 12], [12, 16], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1853

theorem s_M8_rng_p_1855 : FcLB (evalCNF [[9, 16], [11, 12], [12, 16], [14, 17], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1646

theorem s_M8_rng_p_1856 : FcLB (evalCNF [[15], [9, 16], [11, 12], [12, 16], [14, 17], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1855

theorem s_M8_rng_p_1857 : FcLB (evalCNF [[8, 9], [14, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1858 : FcLB (evalCNF [[8, 9], [10, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_87

theorem s_M8_rng_p_1859 : FcLB (evalCNF [[17], [8, 9], [10, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1858

theorem s_M8_rng_p_1860 : FcLB (evalCNF [[9], [14, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_52

theorem s_M8_rng_p_1861 : FcLB (evalCNF [[8, 9], [14, 17]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1860

theorem s_M8_rng_p_1862 : FcLB (evalCNF [[10], [8, 9], [14, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1861

theorem s_M8_rng_p_1863 : FcLB (evalCNF [[10], [17], [8, 9]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_81

theorem s_M8_rng_p_1864 : FcLB (evalCNF [[8, 9], [10, 18], [14, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_235 s_M8_rng_p_1857 s_M8_rng_p_1859 s_M8_rng_p_1862 s_M8_rng_p_1863

theorem s_M8_rng_p_1865 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1866 : FcLB (evalCNF [[18], [8, 9], [8, 15], [9, 17], [14, 17]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1865

theorem s_M8_rng_p_1867 : FcLB (evalCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 9 :=
  have hn : isNormCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 8 false = [[9], [15], [10, 18], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 18], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 8 true = [[10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 9 false = [[8], [10, 17], [10, 18], [14, 17], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10, 17], [10, 18], [14, 17], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 9 true = [[8, 15], [10, 18], [14, 17], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 18], [14, 17], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 10 false = [[18], [8, 9], [8, 15], [9, 17], [14, 17]] := rfl
  have hn0_10 : isNormCNF [[18], [8, 9], [8, 15], [9, 17], [14, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 10 true = [[8, 9], [8, 15], [14, 17], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [14, 17], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 14 false = [[17], [8, 9], [8, 15], [10, 18], [15, 18]] := rfl
  have hn0_14 : isNormCNF [[17], [8, 9], [8, 15], [10, 18], [15, 18]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 14 true = [[8, 9], [8, 15], [10, 18], [9, 10, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 15], [10, 18], [9, 10, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 15 false = [[8], [10, 18], [14, 17], [14, 18], [9, 10, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [10, 18], [14, 17], [14, 18], [9, 10, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 15 true = [[8, 9], [10, 18], [14, 17], [9, 10, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [10, 18], [14, 17], [9, 10, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 17 false = [[14], [8, 9], [8, 15], [9, 10], [10, 18]] := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 17 true = [[8, 9], [8, 15], [10, 18], [14, 15, 18]] := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 18 false = [[10], [8, 9], [8, 15], [14, 15], [14, 17]] := rfl
  have hn0_18 : isNormCNF [[10], [8, 9], [8, 15], [14, 15], [14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 18 true = [[8, 9], [8, 15], [14, 17], [9, 10, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 15], [14, 17], [9, 10, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 14, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_72) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_103) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1190) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1190)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1866) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1190) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1190)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1190) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1190)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_91) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1864) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1190) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1190)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1190) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1190)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1866) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1866) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_43)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_91) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1864) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_91) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1864)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1866) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1866) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_43)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1740) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1868 : FcLB (evalCNF [[8, 15], [14, 15], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1869 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 8 false = [[9], [15], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 8 true = [[9, 17], [14, 15], [14, 17]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 9 false = [[8], [17], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [17], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 9 true = [[8, 15], [14, 15], [14, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [14, 15], [14, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 14 false = [[15], [17], [8, 9]] := rfl
  have hn0_14 : isNormCNF [[15], [17], [8, 9]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 14 true = [[8, 9], [8, 15], [9, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 15], [9, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 15 false = [[8], [14], [9, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [9, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 15 true = [[8, 9], [9, 17], [14, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 17], [14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 17 false = [[9], [14], [8, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [14], [8, 15]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 17 true = [[8, 9], [8, 15], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 15], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 9, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1713 rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1713 rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1713 rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1713 rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1709 rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1715 rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1710 rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1715 rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1710 rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1710 rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1870 : FcLB (evalCNF [[8, 9], [8, 15], [14, 15], [14, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1869

theorem s_M8_rng_p_1871 : FcLB (evalCNF [[8, 9], [8, 15], [14, 17], [9, 10, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1870

theorem s_M8_rng_p_1872 : FcLB (evalCNF [[8, 9], [8, 15], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1867 s_M8_rng_p_1871

theorem s_M8_rng_p_1873 : FcLB (evalCNF [[12], [8, 9], [8, 15], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1872

theorem s_M8_rng_p_1874 : FcLB (evalCNF [[12], [8, 15], [10, 18], [14, 17], [8, 9, 16], [9, 10, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_105

theorem s_M8_rng_p_1875 : FcLB (evalCNF [[10, 11], [10, 17], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1876 : FcLB (evalCNF [[12], [10, 11], [10, 17], [14, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1875

theorem s_M8_rng_p_1877 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1878 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 16], [14, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1876 s_M8_rng_p_1877

theorem s_M8_rng_p_1879 : FcLB (evalCNF [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1878

theorem s_M8_rng_p_1880 : FcLB (evalCNF [[10, 17], [14, 15], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1881 : FcLB (evalCNF [[8], [10, 17], [14, 15], [14, 17]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1880

theorem s_M8_rng_p_1882 : FcLB (evalCNF [[8, 15], [10, 17], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1883 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [14, 15], [14, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1881 s_M8_rng_p_1882

theorem s_M8_rng_p_1884 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [12, 16], [14, 15], [14, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1883

theorem s_M8_rng_p_1885 : FcLB (evalCNF [[14], [10, 11], [10, 17], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1805

theorem s_M8_rng_p_1886 : FcLB (evalCNF [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1885

theorem s_M8_rng_p_1887 : FcLB (evalCNF [[15], [10, 11], [10, 17], [11, 12], [14, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1877

theorem s_M8_rng_p_1888 : FcLB (evalCNF [[15], [16], [10, 11], [10, 17], [11, 12], [14, 17]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1887

theorem s_M8_rng_p_1889 : FcLB (evalCNF [[11], [8, 15], [8, 16], [12, 16], [14, 15]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1824

theorem s_M8_rng_p_1890 : FcLB (evalCNF [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1889

theorem s_M8_rng_p_1891 : FcLB (evalCNF [[15], [8, 16], [10, 11], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1809

theorem s_M8_rng_p_1892 : FcLB (evalCNF [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1891

theorem s_M8_rng_p_1893 : FcLB (evalCNF [[10], [8, 15], [8, 16], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1835

theorem s_M8_rng_p_1894 : FcLB (evalCNF [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1893

theorem s_M8_rng_p_1895 : FcLB (evalCNF [[8], [10, 11], [10, 17], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1801

theorem s_M8_rng_p_1896 : FcLB (evalCNF [[8], [12], [10, 11], [10, 17], [14, 15], [14, 17]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1895

theorem s_M8_rng_p_1897 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]]) 11 :=
  have hn : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 8 false = [[15], [16], [10, 11], [10, 17], [11, 12], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [10, 11], [10, 17], [11, 12], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 8 true = [[10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 10 false = [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]] := rfl
  have hn0_10 : isNormCNF [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 10 true = [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15], [14, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 11 false = [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 11 true = [[8, 15], [8, 16], [10, 17], [12, 16], [14, 15], [14, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [8, 16], [10, 17], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 12 false = [[11], [16], [8, 15], [10, 17], [14, 15], [14, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 12 true = [[8, 15], [8, 16], [10, 11], [10, 17], [14, 15], [14, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 14 false = [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 14 true = [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 15 false = [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 15 true = [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 17]] := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 16 false = [[8], [12], [10, 11], [10, 17], [14, 15], [14, 17]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [10, 11], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 16 true = [[8, 15], [10, 11], [10, 17], [11, 12], [14, 15], [14, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [10, 11], [10, 17], [11, 12], [14, 15], [14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 17 false = [[10], [14], [8, 15], [8, 16], [11, 12], [12, 16]] := rfl
  have hn0_17 : isNormCNF [[10], [14], [8, 15], [8, 16], [11, 12], [12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 17 true = [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 12, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1888 rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1888 rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1892 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1896 rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1841 rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1807) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1890 rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1892 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1896 rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1841 rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1816) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1892 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1896 rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1892 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1896 rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1841 rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1803) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1896 rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1892 rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1798)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1896 rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1811) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1830)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1898 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [12, 16], [14, 17], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1897

theorem s_M8_rng_p_1899 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1617

theorem s_M8_rng_p_1900 : FcLB (evalCNF [[17], [8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1899

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_1901 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 14 :=
  have hn : isNormCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 8 false = [[15], [9, 16], [11, 12], [12, 16], [14, 17], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_8 : isNormCNF [[15], [9, 16], [11, 12], [12, 16], [14, 17], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 8 true = [[11, 12], [12, 16], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [12, 16], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 9 false = [[8, 15], [8, 16], [10, 17], [11, 12], [12, 16], [14, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hr1_9 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 9 true = [[8, 15], [11, 12], [12, 16], [14, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hr0_10 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 10 false = [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [8, 9, 16], [14, 15, 18]] := rfl
  have hn0_10 : isNormCNF [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 10 true = [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 11 false = [[12], [8, 15], [10, 18], [14, 17], [8, 9, 16], [9, 10, 17], [14, 15, 18]] := rfl
  have hn0_11 : isNormCNF [[12], [8, 15], [10, 18], [14, 17], [8, 9, 16], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 11 true = [[8, 15], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 12 false = [[11], [16], [8, 15], [14, 17], [9, 10, 17], [14, 15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [14, 17], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 12 true = [[8, 15], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 14 false = [[17], [8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_14 : isNormCNF [[17], [8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 14 true = [[8, 15], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 15 false = [[8], [11, 12], [12, 16], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_15 : isNormCNF [[8], [11, 12], [12, 16], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 15 true = [[11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 16 false = [[12], [8, 9], [8, 15], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[12], [8, 9], [8, 15], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 16 true = [[8, 15], [11, 12], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [11, 12], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 17 false = [[14], [8, 15], [9, 10], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_17 : isNormCNF [[14], [8, 15], [9, 10], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 17 true = [[8, 15], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 18 false = [[8, 15], [10, 11], [11, 12], [12, 16], [14, 15], [14, 17], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_18 : isNormCNF [[8, 15], [10, 11], [11, 12], [12, 16], [14, 15], [14, 17], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 18 true = [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [11, 12], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1856) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1775)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1898) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1732)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1874) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km3 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1763)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1854) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1778)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1765)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1848) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1793)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1874) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1763) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1720) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1763)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1854) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1778) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1854) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1778)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1765) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1848) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1874) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1848) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1720)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1854) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1778) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1763) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1763)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1765) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1848) (fg_km4 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1848) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1848) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1763)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1900) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1767)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1765) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1848) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1854) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1848) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1778)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1873) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1780)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1848) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_599) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1848) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1765)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1902 : FcLB (evalCNF [[11, 12], [12, 16], [14, 17], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1901

theorem s_M8_rng_p_1903 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 false = [[9], [15], [10, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 true = [[9, 10], [10, 18], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 false = [[8], [10], [15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 true = [[8, 15], [10, 18], [15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 18], [15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 false = [[9], [18], [8, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [8, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 true = [[8, 9], [8, 15], [15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 false = [[8], [18], [9, 10]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [9, 10]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 true = [[8, 9], [9, 10], [10, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 10], [10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 false = [[10], [15], [8, 9]] := rfl
  have hn0_18 : isNormCNF [[10], [15], [8, 9]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 true = [[8, 9], [8, 15], [9, 10]] := rfl
  cnf_first_gate (vs := [8, 9, 10, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_647 rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_644 rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_637)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_860 rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_861 rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_647 rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_647 rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_24)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_861 rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_860 rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_861 rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_861 rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1904 : FcLB (evalCNF [[8, 9], [8, 15], [10, 18], [15, 18], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1903

theorem s_M8_rng_p_1905 : FcLB (evalCNF [[8, 9], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1904

theorem s_M8_rng_p_1906 : FcLB (evalCNF [[8, 9], [15, 18], [0, 8, 15], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1905

theorem s_M8_rng_p_1907 : FcLB (evalCNF [[8, 9], [0, 8, 15], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1906

theorem s_M8_rng_p_1908 : FcLB (evalCNF [[0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1907

theorem s_M8_rng_p_1909 : FcLB (evalCNF [[0, 8], [12, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1910 : FcLB (evalCNF [[9, 10], [12, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_422

theorem s_M8_rng_p_1911 : FcLB (evalCNF [[8], [9, 10], [12, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1910

theorem s_M8_rng_p_1912 : FcLB (evalCNF [[16], [0, 8]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_775

theorem s_M8_rng_p_1913 : FcLB (evalCNF [[0, 8], [12, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1912

theorem s_M8_rng_p_1914 : FcLB (evalCNF [[9], [0, 8], [12, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1913

theorem s_M8_rng_p_1915 : FcLB (evalCNF [[8], [9], [12, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1513

theorem s_M8_rng_p_1916 : FcLB (evalCNF [[0, 8], [9, 10], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1694 s_M8_rng_p_1909 s_M8_rng_p_1911 s_M8_rng_p_1914 s_M8_rng_p_1915

theorem s_M8_rng_p_1917 : FcLB (evalCNF [[18], [0, 8], [9, 10], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1916

theorem s_M8_rng_p_1918 : FcLB (evalCNF [[0, 8], [9, 10], [12, 16], [14, 18], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1917

theorem s_M8_rng_p_1919 : FcLB (evalCNF [[0, 8], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1918

theorem s_M8_rng_p_1920 : FcLB (evalCNF [[9, 10], [10, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1921 : FcLB (evalCNF [[8], [9, 10], [10, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1920

theorem s_M8_rng_p_1922 : FcLB (evalCNF [[8, 9], [9, 10], [10, 18], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1923 : FcLB (evalCNF [[0, 8], [8, 9], [9, 10], [10, 18], [14, 18]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1921 s_M8_rng_p_1922

theorem s_M8_rng_p_1924 : FcLB (evalCNF [[0, 8], [9, 10], [10, 18], [14, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1923

theorem s_M8_rng_p_1925 : FcLB (evalCNF [[0, 8], [9, 10], [14, 18], [8, 9, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1924

theorem s_M8_rng_p_1926 : FcLB (evalCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1925

theorem s_M8_rng_p_1927 : FcLB (evalCNF [[11, 12], [14, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1928 : FcLB (evalCNF [[9, 10], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_441

theorem s_M8_rng_p_1929 : FcLB (evalCNF [[18], [9, 10], [11, 12]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1928

theorem s_M8_rng_p_1930 : FcLB (evalCNF [[11], [14, 18]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_437

theorem s_M8_rng_p_1931 : FcLB (evalCNF [[11, 12], [14, 18]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1930

theorem s_M8_rng_p_1932 : FcLB (evalCNF [[10], [11, 12], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1931

theorem s_M8_rng_p_1933 : FcLB (evalCNF [[10], [18], [11, 12]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_434

theorem s_M8_rng_p_1934 : FcLB (evalCNF [[9, 10], [11, 12], [14, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_459 s_M8_rng_p_1927 s_M8_rng_p_1929 s_M8_rng_p_1932 s_M8_rng_p_1933

theorem s_M8_rng_p_1935 : FcLB (evalCNF [[0], [9, 10], [11, 12], [14, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1934

theorem s_M8_rng_p_1936 : FcLB (evalCNF [[0, 8], [9, 10], [11, 12], [14, 18], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1935

theorem s_M8_rng_p_1937 : FcLB (evalCNF [[0, 8], [11, 12], [14, 18], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1936

theorem s_M8_rng_p_1938 : FcLB (evalCNF [[11, 12], [14, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1939 : FcLB (evalCNF [[11, 12], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_484

theorem s_M8_rng_p_1940 : FcLB (evalCNF [[10], [11, 12], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1939

theorem s_M8_rng_p_1941 : FcLB (evalCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1938 s_M8_rng_p_1014 s_M8_rng_p_1940 s_M8_rng_p_1022 s_M8_rng_p_1025

theorem s_M8_rng_p_1942 : FcLB (evalCNF [[16], [10, 17], [11, 12], [14, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1941

theorem s_M8_rng_p_1943 : FcLB (evalCNF [[10, 17], [11, 12], [12, 16], [14, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1941

theorem s_M8_rng_p_1944 : FcLB (evalCNF [[8, 16], [10, 17], [11, 12], [12, 16], [14, 18], [10, 11, 18]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1942 s_M8_rng_p_1943

theorem s_M8_rng_p_1945 : FcLB (evalCNF [[0, 8], [8, 16], [10, 17], [11, 12], [12, 16], [14, 18], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1944

theorem s_M8_rng_p_1946 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 false = [[10], [16], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 true = [[10, 11], [11, 12], [12, 16]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 false = [[9], [11], [12, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 true = [[9, 16], [11, 12], [12, 16]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [11, 12], [12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 false = [[10], [12], [9, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 16]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 true = [[9, 10], [9, 16], [12, 16]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [9, 16], [12, 16]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 false = [[11], [16], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 true = [[9, 10], [9, 16], [10, 11]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 16], [10, 11]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 false = [[9], [12], [10, 11]] := rfl
  have hn0_16 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 true = [[9, 10], [10, 11], [11, 12]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1642 rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1642 rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1642 rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1642 rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_424 rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_423 rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1643 rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_424 rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_410)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_424 rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_410)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1643 rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1947 : FcLB (evalCNF [[9, 10], [9, 16], [11, 12], [12, 16], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1946

theorem s_M8_rng_p_1948 : FcLB (evalCNF [[9, 16], [11, 12], [12, 16], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1947

theorem s_M8_rng_p_1949 : FcLB (evalCNF [[9, 16], [11, 12], [12, 16], [14, 18], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1948

theorem s_M8_rng_p_1950 : FcLB (evalCNF [[0], [9, 16], [11, 12], [12, 16], [14, 18], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1949

theorem s_M8_rng_p_1951 : FcLB (evalCNF [[0, 8], [9, 17], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1952 : FcLB (evalCNF [[0, 8], [9, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_776

theorem s_M8_rng_p_1953 : FcLB (evalCNF [[16], [0, 8], [9, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1952

theorem s_M8_rng_p_1954 : FcLB (evalCNF [[0, 8], [9, 17], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1782 s_M8_rng_p_1951 s_M8_rng_p_1784 s_M8_rng_p_1953 s_M8_rng_p_1788

theorem s_M8_rng_p_1955 : FcLB (evalCNF [[11], [0, 8], [9, 17], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1954

theorem s_M8_rng_p_1956 : FcLB (evalCNF [[0, 8], [9, 17], [11, 12], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1954

theorem s_M8_rng_p_1957 : FcLB (evalCNF [[0, 8], [9, 17], [11, 12], [11, 18], [12, 16], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1955 s_M8_rng_p_1956

theorem s_M8_rng_p_1958 : FcLB (evalCNF [[0, 8], [9, 17], [11, 12], [11, 18], [12, 16], [14, 18], [8, 9, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1957

theorem s_M8_rng_p_1959 : FcLB (evalCNF [[11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1777

theorem s_M8_rng_p_1960 : FcLB (evalCNF [[0, 8], [8, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1808 s_M8_rng_p_1809

theorem s_M8_rng_p_1961 : FcLB (evalCNF [[0, 8], [10, 11], [11, 12], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1960

theorem s_M8_rng_p_1962 : FcLB (evalCNF [[0, 8], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1961

theorem s_M8_rng_p_1963 : FcLB (evalCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1962

theorem s_M8_rng_p_1964 : FcLB (evalCNF [[0, 8], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1766

theorem s_M8_rng_p_1965 : FcLB (evalCNF [[0, 8], [10, 18], [14, 18], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1924

theorem s_M8_rng_p_1966 : FcLB (evalCNF [[12], [0, 8], [10, 18], [14, 18], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1965

theorem s_M8_rng_p_1967 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 false = [[10], [16], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 true = [[10, 11], [11, 12], [12, 16]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 false = [[9], [11], [12, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 true = [[9, 16], [11, 12], [12, 16]] := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 false = [[10], [12], [9, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 16]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 true = [[9, 10], [9, 16], [12, 16]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [9, 16], [12, 16]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 false = [[11], [16], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 true = [[9, 10], [9, 16], [10, 11]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 16], [10, 11]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 false = [[9], [12], [10, 11]] := rfl
  have hn0_16 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 true = [[9, 10], [10, 11], [11, 12]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1514 rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1515 rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1510 rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1511 rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1514 rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1514 rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1514 rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1515 rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1511 rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1511 rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1968 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1967

theorem s_M8_rng_p_1969 : FcLB (evalCNF [[10, 11], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1968

theorem s_M8_rng_p_1970 : FcLB (evalCNF [[0, 8], [10, 11], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1969

theorem s_M8_rng_p_1971 : FcLB (evalCNF [[14], [0, 8], [10, 11], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1970

theorem s_M8_rng_p_1972 : FcLB (evalCNF [[0, 8], [8, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1973 : FcLB (evalCNF [[18], [0, 8], [8, 9], [9, 10]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1972

theorem s_M8_rng_p_1974 : FcLB (evalCNF [[0, 8], [8, 9], [9, 10], [10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1975 : FcLB (evalCNF [[0, 8], [8, 9], [9, 10], [10, 18], [14, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1973 s_M8_rng_p_1974

theorem s_M8_rng_p_1976 : FcLB (evalCNF [[0, 8], [8, 9], [9, 10], [14, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1975

theorem s_M8_rng_p_1977 : FcLB (evalCNF [[0, 8], [8, 9], [14, 18], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1976

theorem s_M8_rng_p_1978 : FcLB (evalCNF [[12], [0, 8], [8, 9], [14, 18], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1977

theorem s_M8_rng_p_1979 : FcLB (evalCNF [[0, 8], [12, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1980 : FcLB (evalCNF [[0, 8], [9, 17], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1981 : FcLB (evalCNF [[0, 8], [12, 16]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1598

theorem s_M8_rng_p_1982 : FcLB (evalCNF [[9], [0, 8], [12, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1981

theorem s_M8_rng_p_1983 : FcLB (evalCNF [[8], [9, 17]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1542

theorem s_M8_rng_p_1984 : FcLB (evalCNF [[0, 8], [9, 17]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1983

theorem s_M8_rng_p_1985 : FcLB (evalCNF [[16], [0, 8], [9, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1984

theorem s_M8_rng_p_1986 : FcLB (evalCNF [[0, 8], [9, 17], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1979 s_M8_rng_p_1980 s_M8_rng_p_1982 s_M8_rng_p_1985 s_M8_rng_p_727

theorem s_M8_rng_p_1987 : FcLB (evalCNF [[0, 8], [9, 17], [11, 12], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1986

theorem s_M8_rng_p_1988 : FcLB (evalCNF [[0, 8], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1987

theorem s_M8_rng_p_1989 : FcLB (evalCNF [[18], [0, 8], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1988

theorem s_M8_rng_p_1990 : FcLB (evalCNF [[11, 12], [12, 16], [14, 18], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1943

theorem s_M8_rng_p_1991 : FcLB (evalCNF [[8], [11, 12], [12, 16], [14, 18], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1990

theorem s_M8_rng_p_1992 : FcLB (evalCNF [[0, 8], [9, 10], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_597

theorem s_M8_rng_p_1993 : FcLB (evalCNF [[0, 8], [9, 10], [11, 12], [12, 16], [14, 18], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1992

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_1994 : FcLB (evalCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 13 :=
  have hn : isNormCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 0 false = [[8], [11, 12], [12, 16], [14, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_0 : isNormCNF [[8], [11, 12], [12, 16], [14, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 0 true = [[11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_0 : isNormCNF [[11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 8 false = [[0], [9, 16], [11, 12], [12, 16], [14, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_8 : isNormCNF [[0], [9, 16], [11, 12], [12, 16], [14, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 8 true = [[11, 12], [12, 16], [14, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [12, 16], [14, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 9 false = [[0, 8], [8, 16], [10, 17], [11, 12], [12, 16], [14, 18], [10, 11, 18]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [8, 16], [10, 17], [11, 12], [12, 16], [14, 18], [10, 11, 18]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 9 true = [[0, 8], [11, 12], [12, 16], [14, 18], [10, 11, 18]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [11, 12], [12, 16], [14, 18], [10, 11, 18]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 10 false = [[0, 8], [9, 17], [11, 12], [11, 18], [12, 16], [14, 18], [8, 9, 16]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [9, 17], [11, 12], [11, 18], [12, 16], [14, 18], [8, 9, 16]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 10 true = [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 11 false = [[12], [0, 8], [10, 18], [14, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [0, 8], [10, 18], [14, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 11 true = [[0, 8], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 12 false = [[11], [16], [0, 8], [14, 18], [9, 10, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [0, 8], [14, 18], [9, 10, 17]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 12 true = [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 14 false = [[18], [0, 8], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [0, 8], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 14 true = [[0, 8], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_16 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 16 false = [[12], [0, 8], [8, 9], [14, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hr1_16 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 16 true = [[0, 8], [11, 12], [14, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hr0_17 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 17 false = [[0, 8], [9, 10], [11, 12], [12, 16], [14, 18], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_17 : isNormCNF [[0, 8], [9, 10], [11, 12], [12, 16], [14, 18], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_17 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 17 true = [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [10, 11, 18]] := rfl
  have hn1_17 : isNormCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 18 false = [[14], [0, 8], [10, 11], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [0, 8], [10, 11], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_18 : restrictCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 18 true = [[0, 8], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 8], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]] = true := rfl
  cnf_first_gate (vs := [0, 8, 9, 10, 11, 12, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rng_p_1959)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km2_d2 hn hn0_0 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959) (fg_km2_d2 hn hn1_0 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn0_0 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn1_0 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1991) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1959)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1966) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km3 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1989) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1964)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1963)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1971) (fg_km3 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1950)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1966) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1989) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1964)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1963) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1971) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1945)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1966) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926) (fg_km3 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1989) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1964)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1963) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1971) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1958)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1966) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1919) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1989) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1964) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1989) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1964)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1963) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1963)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1971) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1966) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1971) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1919)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1989) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1964) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1963) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1971) (fg_km4 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1971) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1926)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1963) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1963)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1989) (fg_km4 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1971) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1964) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_M8_rng_p_1964)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1978) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1937)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1993) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1963) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1963)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1995 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1313

theorem s_M8_rng_p_1996 : FcLB (evalCNF [[11, 12], [15, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1997 : FcLB (evalCNF [[10, 17], [15, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1998 : FcLB (evalCNF [[11, 12], [15, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_484

theorem s_M8_rng_p_1999 : FcLB (evalCNF [[10], [11, 12], [15, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1998

end FcKernel.Certs
