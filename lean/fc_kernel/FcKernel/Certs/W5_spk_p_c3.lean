import FcKernel.CertHelpers
import FcKernel.Certs.W5_spk_p_c0
import FcKernel.Certs.W5_spk_p_c1
import FcKernel.Certs.W5_spk_p_c2

namespace FcKernel.Certs

theorem s_W5_spk_p_750 : FcLB (evalCNF [[13], [6, 8], [4, 10, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_749

theorem s_W5_spk_p_751 : FcLB (evalCNF [[10, 11], [13, 14], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_752 : FcLB (evalCNF [[13, 14], [4, 10, 11], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_751

theorem s_W5_spk_p_753 : FcLB (evalCNF [[8], [13, 14], [4, 10, 11], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_752

theorem s_W5_spk_p_754 : FcLB (evalCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]]) 10 :=
  have hn : isNormCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] = true := rfl
  have hr0_4 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 4 false = [[6, 8], [10, 11], [13, 14], [8, 9, 10], [9, 11, 13]] := rfl
  have hn0_4 : isNormCNF [[6, 8], [10, 11], [13, 14], [8, 9, 10], [9, 11, 13]] = true := rfl
  have hr1_4 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 4 true = [[6, 8], [13, 14], [8, 9, 10], [9, 11, 13]] := rfl
  have hn1_4 : isNormCNF [[6, 8], [13, 14], [8, 9, 10], [9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 6 false = [[8], [13, 14], [4, 10, 11], [9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [13, 14], [4, 10, 11], [9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 6 true = [[13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 8 false = [[6], [9, 10], [13, 14], [4, 10, 11], [9, 11, 13]] := rfl
  have hn0_8 : isNormCNF [[6], [9, 10], [13, 14], [4, 10, 11], [9, 11, 13]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 8 true = [[13, 14], [4, 10, 11], [9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[13, 14], [4, 10, 11], [9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 9 false = [[6, 8], [8, 10], [11, 13], [13, 14], [4, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[6, 8], [8, 10], [11, 13], [13, 14], [4, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 9 true = [[6, 8], [13, 14], [4, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [13, 14], [4, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 10 false = [[4, 11], [6, 8], [8, 9], [13, 14], [9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[4, 11], [6, 8], [8, 9], [13, 14], [9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 10 true = [[6, 8], [13, 14], [9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [13, 14], [9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 11 false = [[4, 10], [6, 8], [9, 13], [13, 14], [8, 9, 10]] := rfl
  have hr1_11 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 11 true = [[6, 8], [13, 14], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [13, 14], [8, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 13 false = [[14], [6, 8], [9, 11], [4, 10, 11], [8, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[14], [6, 8], [9, 11], [4, 10, 11], [8, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 13 true = [[6, 8], [4, 10, 11], [8, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [4, 10, 11], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 14 false = [[13], [6, 8], [4, 10, 11], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[13], [6, 8], [4, 10, 11], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] 14 true = [[6, 8], [4, 10, 11], [8, 9, 10], [9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [4, 10, 11], [8, 9, 10], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [4, 6, 8, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_733) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_733)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_708) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_747) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_708) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_737)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_747) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_737)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_721) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_747) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_721) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_721)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_747) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_742) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_747) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_742) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_737)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_750) (fg_km2_d2 hn hn0_4 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_736) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_750) (fg_km2_d2 hn hn1_4 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_736)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_708) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_733) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_733) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_733) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_733)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_733) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_753) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_733) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_733)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_708) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_725)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_721) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_708) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_721) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_721)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_708) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_708) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_708) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_742) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_708)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_750) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_736) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_750) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_736)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_721) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_725)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_742) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_725) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_750) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_736)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_721) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_705)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_721) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_721) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_742) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_721)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_721) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_721) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_750) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_736)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_742) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_705)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_705) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_750) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_736)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_750) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_736) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_742) (fg_km2_d1 hn hr1_14 rfl (le_of_ble rfl) s_W5_spk_p_736)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_755 : FcLB (evalCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [0, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_754

theorem s_W5_spk_p_756 : FcLB (evalCNF [[0, 9], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_757 : FcLB (evalCNF [[0, 9], [6, 8], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_758 : FcLB (evalCNF [[9], [10, 12]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_247

theorem s_W5_spk_p_759 : FcLB (evalCNF [[0, 9], [10, 12]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_758

theorem s_W5_spk_p_760 : FcLB (evalCNF [[8], [0, 9], [10, 12]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_759

theorem s_W5_spk_p_761 : FcLB (evalCNF [[9], [6, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_63

theorem s_W5_spk_p_762 : FcLB (evalCNF [[0, 9], [6, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_761

theorem s_W5_spk_p_763 : FcLB (evalCNF [[10], [0, 9], [6, 8]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_762

theorem s_W5_spk_p_764 : FcLB (evalCNF [[0, 9]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_13

theorem s_W5_spk_p_765 : FcLB (evalCNF [[10], [0, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_764

theorem s_W5_spk_p_766 : FcLB (evalCNF [[8], [10], [0, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_765

theorem s_W5_spk_p_767 : FcLB (evalCNF [[0, 9], [6, 8], [10, 12], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_756 s_W5_spk_p_757 s_W5_spk_p_760 s_W5_spk_p_763 s_W5_spk_p_766

theorem s_W5_spk_p_768 : FcLB (evalCNF [[0, 9], [6, 8], [10, 12], [12, 14], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_767

theorem s_W5_spk_p_769 : FcLB (evalCNF [[9, 10], [0, 9, 11], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_291

theorem s_W5_spk_p_770 : FcLB (evalCNF [[9, 10], [12, 14], [0, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_769

theorem s_W5_spk_p_771 : FcLB (evalCNF [[6], [9, 10], [12, 14], [0, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_770

theorem s_W5_spk_p_772 : FcLB (evalCNF [[0, 11], [8, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_773 : FcLB (evalCNF [[0, 11], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_774 : FcLB (evalCNF [[11], [8, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_250

theorem s_W5_spk_p_775 : FcLB (evalCNF [[0, 11], [8, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_774

theorem s_W5_spk_p_776 : FcLB (evalCNF [[12], [0, 11], [8, 10]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_775

theorem s_W5_spk_p_777 : FcLB (evalCNF [[11], [12, 14]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_254

theorem s_W5_spk_p_778 : FcLB (evalCNF [[0, 11], [12, 14]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_777

theorem s_W5_spk_p_779 : FcLB (evalCNF [[10], [0, 11], [12, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_778

theorem s_W5_spk_p_780 : FcLB (evalCNF [[0, 11]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_90

theorem s_W5_spk_p_781 : FcLB (evalCNF [[10], [0, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_780

theorem s_W5_spk_p_782 : FcLB (evalCNF [[10], [12], [0, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_781

theorem s_W5_spk_p_783 : FcLB (evalCNF [[0, 11], [8, 10], [12, 14], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_772 s_W5_spk_p_773 s_W5_spk_p_776 s_W5_spk_p_779 s_W5_spk_p_782

theorem s_W5_spk_p_784 : FcLB (evalCNF [[0, 11], [6, 8], [8, 10], [12, 14], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_783

theorem s_W5_spk_p_785 : FcLB (evalCNF [[6, 8], [8, 9], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_786 : FcLB (evalCNF [[12], [6, 8], [8, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_785

theorem s_W5_spk_p_787 : FcLB (evalCNF [[6, 8], [8, 9], [9, 11], [11, 12], [12, 14]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_786 s_W5_spk_p_105

theorem s_W5_spk_p_788 : FcLB (evalCNF [[6, 8], [8, 9], [11, 12], [12, 14], [0, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_787

theorem s_W5_spk_p_789 : FcLB (evalCNF [[9, 10], [10, 11], [0, 9, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_743

theorem s_W5_spk_p_790 : FcLB (evalCNF [[10, 11], [0, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_789

theorem s_W5_spk_p_791 : FcLB (evalCNF [[0, 9, 11], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_790

theorem s_W5_spk_p_792 : FcLB (evalCNF [[12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_791

theorem s_W5_spk_p_793 : FcLB (evalCNF [[9, 10], [10, 11], [0, 9, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_98

theorem s_W5_spk_p_794 : FcLB (evalCNF [[9, 10], [0, 9, 11], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_793

theorem s_W5_spk_p_795 : FcLB (evalCNF [[0, 9, 11], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_794

theorem s_W5_spk_p_796 : FcLB (evalCNF [[6, 8], [0, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_795

theorem s_W5_spk_p_797 : FcLB (evalCNF [[6, 8], [12, 14], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_798 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 false = [[10], [11]] := rfl
  have hn0_9 : isNormCNF [[10], [11]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 true = [[10, 11]] := rfl
  have hn1_9 : isNormCNF [[10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 false = [[9], [11]] := rfl
  have hn0_10 : isNormCNF [[9], [11]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 true = [[9, 11]] := rfl
  have hn1_10 : isNormCNF [[9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 false = [[9], [10]] := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 true = [[9, 10]] := rfl
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_287) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_287) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_285) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_285)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_289) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_286) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_289) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_286)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_289) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_286) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_289) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_286)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_799 : FcLB (evalCNF [[9, 11], [10, 11], [8, 9, 10]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_798

theorem s_W5_spk_p_800 : FcLB (evalCNF [[10, 11], [0, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_799

theorem s_W5_spk_p_801 : FcLB (evalCNF [[6, 8], [10, 11], [0, 9, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_800

theorem s_W5_spk_p_802 : FcLB (evalCNF [[14], [6, 8], [10, 11], [0, 9, 11], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_801

theorem s_W5_spk_p_803 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_729

theorem s_W5_spk_p_804 : FcLB (evalCNF [[9, 11], [8, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_803

theorem s_W5_spk_p_805 : FcLB (evalCNF [[9, 11], [12, 14], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_804

theorem s_W5_spk_p_806 : FcLB (evalCNF [[6, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_805

theorem s_W5_spk_p_807 : FcLB (evalCNF [[6, 8], [9, 11], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_808 : FcLB (evalCNF [[6, 8], [0, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_807

theorem s_W5_spk_p_809 : FcLB (evalCNF [[12], [6, 8], [0, 9, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_808

theorem s_W5_spk_p_810 : FcLB (evalCNF [[9, 11], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_811 : FcLB (evalCNF [[12, 14], [0, 9, 11], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_810

theorem s_W5_spk_p_812 : FcLB (evalCNF [[8], [12, 14], [0, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_811

theorem s_W5_spk_p_813 : FcLB (evalCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_0 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 0 false = [[6, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_0 : isNormCNF [[6, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_0 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 0 true = [[6, 8], [12, 14], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_0 : isNormCNF [[6, 8], [12, 14], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 6 false = [[8], [12, 14], [0, 9, 11], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [12, 14], [0, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 6 true = [[12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 8 false = [[6], [9, 10], [12, 14], [0, 9, 11], [10, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[6], [9, 10], [12, 14], [0, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 8 true = [[12, 14], [0, 9, 11], [10, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[12, 14], [0, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 9 false = [[0, 11], [6, 8], [8, 10], [12, 14], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[0, 11], [6, 8], [8, 10], [12, 14], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 9 true = [[6, 8], [12, 14], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [12, 14], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 10 false = [[6, 8], [8, 9], [11, 12], [12, 14], [0, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[6, 8], [8, 9], [11, 12], [12, 14], [0, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 10 true = [[6, 8], [12, 14], [0, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [12, 14], [0, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 11 false = [[0, 9], [6, 8], [10, 12], [12, 14], [8, 9, 10]] := rfl
  have hr1_11 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 11 true = [[6, 8], [12, 14], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [12, 14], [8, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 12 false = [[14], [6, 8], [10, 11], [0, 9, 11], [8, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[14], [6, 8], [10, 11], [0, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 12 true = [[6, 8], [0, 9, 11], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [0, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 14 false = [[12], [6, 8], [0, 9, 11], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[12], [6, 8], [0, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 14 true = [[6, 8], [0, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [0, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [0, 6, 8, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_792) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_806) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_797)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_806) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_806) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_797)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_806) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km4 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_806) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_797)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn0_0 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_0 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_792) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_792) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_792) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_792) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_792) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_788)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_771)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_788)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_784)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_788) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km2_d1 hn hr1_14 rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_814 : FcLB (evalCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [4, 10, 11, 12]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_813

theorem s_W5_spk_p_815 : FcLB (evalCNF [[6, 8], [0, 9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_411

theorem s_W5_spk_p_816 : FcLB (evalCNF [[8], [11, 13], [12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_626

theorem s_W5_spk_p_817 : FcLB (evalCNF [[8, 10], [11, 13], [12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_626

theorem s_W5_spk_p_818 : FcLB (evalCNF [[6, 8], [8, 10], [11, 13], [12, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_816 s_W5_spk_p_817

theorem s_W5_spk_p_819 : FcLB (evalCNF [[6, 8], [8, 10], [11, 13], [12, 13], [4, 10, 11, 12]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_818

theorem s_W5_spk_p_820 : FcLB (evalCNF [[6, 8], [8, 10], [11, 13], [12, 13, 14], [4, 10, 11, 12]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_819

theorem s_W5_spk_p_821 : FcLB (evalCNF [[6, 8], [8, 10], [0, 11, 13], [12, 13, 14], [4, 10, 11, 12]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_820

theorem s_W5_spk_p_822 : FcLB (evalCNF [[11, 12], [12, 13], [9, 11, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_657

theorem s_W5_spk_p_823 : FcLB (evalCNF [[8], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_822

theorem s_W5_spk_p_824 : FcLB (evalCNF [[8, 9], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_822

theorem s_W5_spk_p_825 : FcLB (evalCNF [[6, 8], [8, 9], [11, 12], [12, 13], [9, 11, 13]]) 8 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_823 s_W5_spk_p_824

theorem s_W5_spk_p_826 : FcLB (evalCNF [[6, 8], [8, 9], [11, 12], [12, 13], [0, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_825

theorem s_W5_spk_p_827 : FcLB (evalCNF [[6, 8], [8, 9], [11, 12], [12, 13, 14], [0, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_826

theorem s_W5_spk_p_828 : FcLB (evalCNF [[6, 8], [8, 9], [4, 11, 12], [12, 13, 14], [0, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_827

theorem s_W5_spk_p_829 : FcLB (evalCNF [[8, 9, 10], [9, 11, 13], [12, 13, 14], [4, 10, 11, 12]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_294

theorem s_W5_spk_p_830 : FcLB (evalCNF [[6, 8], [8, 9, 10], [9, 11, 13], [12, 13, 14], [4, 10, 11, 12]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_829

theorem s_W5_spk_p_831 : FcLB (evalCNF [[8, 9, 10], [10, 11, 12], [12, 13, 14], [0, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_102

theorem s_W5_spk_p_832 : FcLB (evalCNF [[6, 8], [8, 9, 10], [10, 11, 12], [12, 13, 14], [0, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_831

theorem s_W5_spk_p_833 : FcLB (evalCNF [[11, 13], [4, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_603

theorem s_W5_spk_p_834 : FcLB (evalCNF [[0, 11, 13], [4, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_833

theorem s_W5_spk_p_835 : FcLB (evalCNF [[0, 11, 13], [12, 13, 14], [4, 10, 11, 12]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_834

theorem s_W5_spk_p_836 : FcLB (evalCNF [[12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_835

theorem s_W5_spk_p_837 : FcLB (evalCNF [[8], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_836

theorem s_W5_spk_p_838 : FcLB (evalCNF [[13], [9, 10]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_286

theorem s_W5_spk_p_839 : FcLB (evalCNF [[9, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_838

theorem s_W5_spk_p_840 : FcLB (evalCNF [[9, 13], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_841 : FcLB (evalCNF [[12, 13], [9, 11, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_840

theorem s_W5_spk_p_842 : FcLB (evalCNF [[13], [9, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_308

theorem s_W5_spk_p_843 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_844 : FcLB (evalCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
  have hn : isNormCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 false = [[10], [11, 13], [12, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [11, 13], [12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 true = [[12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 false = [[9], [11, 12], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 true = [[12, 13], [9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[12, 13], [9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 false = [[9, 10], [9, 13], [10, 12], [12, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [9, 13], [10, 12], [12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 true = [[9, 10], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 false = [[13], [9, 10], [10, 11]] := rfl
  have hr1_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 true = [[9, 10], [9, 11, 13]] := rfl
  have hr0_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 false = [[12], [9, 10], [9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [9, 10], [9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 true = [[9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_279) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_841) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_279) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_841)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_843) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_839) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_843) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_839)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_842) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_842) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_282) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_282) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_279) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_279) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_841) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_841)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_842) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_842) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_282) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_282) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_842) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_842) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_282) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_282) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_842) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_842) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_311) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_311)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_845 : FcLB (evalCNF [[11, 12], [12, 13], [9, 11, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_554

theorem s_W5_spk_p_846 : FcLB (evalCNF [[12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_845

theorem s_W5_spk_p_847 : FcLB (evalCNF [[12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_844 s_W5_spk_p_846

theorem s_W5_spk_p_848 : FcLB (evalCNF [[12, 13], [8, 9, 10], [10, 11, 12], [0, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_847

theorem s_W5_spk_p_849 : FcLB (evalCNF [[12, 13], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_848

theorem s_W5_spk_p_850 : FcLB (evalCNF [[6, 8], [12, 13], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_849

set_option maxHeartbeats 4000000 in
theorem s_W5_spk_p_851 : FcLB (evalCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]]) 13 :=
  have hn : isNormCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  have hr0_0 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 0 false = [[6, 8], [8, 9, 10], [9, 11, 13], [12, 13, 14], [4, 10, 11, 12]] := rfl
  have hn0_0 : isNormCNF [[6, 8], [8, 9, 10], [9, 11, 13], [12, 13, 14], [4, 10, 11, 12]] = true := rfl
  have hr1_0 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 0 true = [[6, 8], [8, 9, 10], [12, 13, 14], [4, 10, 11, 12]] := rfl
  have hn1_0 : isNormCNF [[6, 8], [8, 9, 10], [12, 13, 14], [4, 10, 11, 12]] = true := rfl
  have hr0_4 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 4 false = [[6, 8], [8, 9, 10], [10, 11, 12], [12, 13, 14], [0, 9, 11, 13]] := rfl
  have hn0_4 : isNormCNF [[6, 8], [8, 9, 10], [10, 11, 12], [12, 13, 14], [0, 9, 11, 13]] = true := rfl
  have hr1_4 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 4 true = [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13]] := rfl
  have hn1_4 : isNormCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 6 false = [[8], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 6 true = [[8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 8 false = [[6], [9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[6], [9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 8 true = [[12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 9 false = [[6, 8], [8, 10], [0, 11, 13], [12, 13, 14], [4, 10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[6, 8], [8, 10], [0, 11, 13], [12, 13, 14], [4, 10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 9 true = [[6, 8], [12, 13, 14], [4, 10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [12, 13, 14], [4, 10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 10 false = [[6, 8], [8, 9], [4, 11, 12], [12, 13, 14], [0, 9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[6, 8], [8, 9], [4, 11, 12], [12, 13, 14], [0, 9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 10 true = [[6, 8], [12, 13, 14], [0, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [12, 13, 14], [0, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 11 false = [[6, 8], [0, 9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[6, 8], [0, 9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 11 true = [[6, 8], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 12 false = [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [0, 9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [0, 9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 12 true = [[6, 8], [8, 9, 10], [0, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [8, 9, 10], [0, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 13 false = [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [4, 10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [4, 10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 13 true = [[6, 8], [8, 9, 10], [4, 10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [8, 9, 10], [4, 10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 14 false = [[6, 8], [12, 13], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hr1_14 : restrictCNF [[6, 8], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 14 true = [[6, 8], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [0, 4, 6, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W5_spk_p_830) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W5_spk_p_830) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W5_spk_p_832) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W5_spk_p_830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_837) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_837) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_830) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_830) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_830) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_830) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_828) (fg_km3 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_830) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km4 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_830) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km4 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_830) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km4 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn0_0 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn1_0 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_837) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_837) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_832) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_832) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km4 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_832) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_832) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_828) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_828)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_832) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_832) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km4 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_832) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn0_4 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn1_4 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_837) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_837) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_837) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_837) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_837) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_837) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_828) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_296)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_828) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_821)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_821) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_828) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_815)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_828) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_828) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_755)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_815) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_755) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_814)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_755)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_850) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_814)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_852 : FcLB (evalCNF [[6, 8], [12, 13, 14], [0, 9, 11, 13], [3, 8, 9, 10], [4, 10, 11, 12]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_851

theorem s_W5_spk_p_853 : FcLB (evalCNF [[6, 8], [11, 12], [12, 13], [3, 8, 9], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_825

theorem s_W5_spk_p_854 : FcLB (evalCNF [[3, 9], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_822

theorem s_W5_spk_p_855 : FcLB (evalCNF [[6], [3, 9], [11, 12], [12, 13], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_854

theorem s_W5_spk_p_856 : FcLB (evalCNF [[3, 9], [6, 7], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_857 : FcLB (evalCNF [[3, 9], [6, 7], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_856

theorem s_W5_spk_p_858 : FcLB (evalCNF [[6, 7], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_658

theorem s_W5_spk_p_859 : FcLB (evalCNF [[3], [6, 7], [11, 12], [12, 13], [7, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_858

theorem s_W5_spk_p_860 : FcLB (evalCNF [[3, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_636

theorem s_W5_spk_p_861 : FcLB (evalCNF [[6], [3, 9]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_860

theorem s_W5_spk_p_862 : FcLB (evalCNF [[3, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_861

theorem s_W5_spk_p_863 : FcLB (evalCNF [[12], [3, 9], [6, 7]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_862

theorem s_W5_spk_p_864 : FcLB (evalCNF [[3, 9], [6, 7], [11, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_863

theorem s_W5_spk_p_865 : FcLB (evalCNF [[3, 9], [6, 7], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_866 : FcLB (evalCNF [[12], [3, 9], [6, 7], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_865

theorem s_W5_spk_p_867 : FcLB (evalCNF [[11, 12], [12, 13], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_845

theorem s_W5_spk_p_868 : FcLB (evalCNF [[6, 7], [11, 12], [12, 13], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_867

theorem s_W5_spk_p_869 : FcLB (evalCNF [[11, 12], [12, 13], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_555

theorem s_W5_spk_p_870 : FcLB (evalCNF [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_869

theorem s_W5_spk_p_871 : FcLB (evalCNF [[3, 9]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_13

theorem s_W5_spk_p_872 : FcLB (evalCNF [[7], [3, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_871

theorem s_W5_spk_p_873 : FcLB (evalCNF [[3, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_872

theorem s_W5_spk_p_874 : FcLB (evalCNF [[11], [3, 9], [6, 7]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_873

theorem s_W5_spk_p_875 : FcLB (evalCNF [[11], [13], [3, 9], [6, 7]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_874

theorem s_W5_spk_p_876 : FcLB (evalCNF [[12], [3, 9], [6, 7], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_856

theorem s_W5_spk_p_877 : FcLB (evalCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 3 false = [[9], [6, 7], [11, 12], [12, 13]] := rfl
  have hn0_3 : isNormCNF [[9], [6, 7], [11, 12], [12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 3 true = [[6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 6 false = [[7], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_6 : isNormCNF [[7], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 6 true = [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 7 false = [[6], [3, 9], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[6], [3, 9], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 7 true = [[3, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 9 false = [[3], [6, 7], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3], [6, 7], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 9 true = [[6, 7], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 11 false = [[12], [3, 9], [6, 7], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [3, 9], [6, 7], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 11 true = [[3, 9], [6, 7], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 9], [6, 7], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 12 false = [[11], [13], [3, 9], [6, 7]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [3, 9], [6, 7]] = true := rfl
  have hr1_12 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 12 true = [[3, 9], [6, 7], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[3, 9], [6, 7], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 13 false = [[12], [3, 9], [6, 7], [7, 9, 11]] := rfl
  have hr1_13 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 13 true = [[3, 9], [6, 7], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[3, 9], [6, 7], [11, 12]] = true := rfl
  cnf_first_gate (vs := [3, 6, 7, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_870) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_870) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_868) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_870)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_868)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_spk_p_868)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_868) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_868) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_868)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_868) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_857) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_868) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_868) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_868)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_870)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km4 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_870)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km3 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_870) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_870) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_870)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_870) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_857) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_870) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km3 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_870) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_870)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_855) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_855)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_857) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_859) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_859)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_857) (fg_km6 hn hn1_11 hr1_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_875 rfl (le_of_ble rfl) s_W5_spk_p_857) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km6 hn hn1_11 hr1_11 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_864 rfl (le_of_ble rfl) s_W5_spk_p_866)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km6 hn hn0_12 hr0_12 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_864 rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_857)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_878 : FcLB (evalCNF [[8, 9], [6, 7, 8], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_458

theorem s_W5_spk_p_879 : FcLB (evalCNF [[3, 8, 9], [6, 7, 8], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_878

theorem s_W5_spk_p_880 : FcLB (evalCNF [[3, 8, 9], [6, 7, 8], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_879

theorem s_W5_spk_p_881 : FcLB (evalCNF [[8], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_658

theorem s_W5_spk_p_882 : FcLB (evalCNF [[7, 8], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_658

theorem s_W5_spk_p_883 : FcLB (evalCNF [[3, 8], [7, 8], [11, 12], [12, 13], [7, 11, 13]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_881 s_W5_spk_p_882

theorem s_W5_spk_p_884 : FcLB (evalCNF [[3, 8], [11, 12], [12, 13], [6, 7, 8], [7, 11, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_883

theorem s_W5_spk_p_885 : FcLB (evalCNF [[7, 9], [3, 8, 9], [6, 7, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_497

theorem s_W5_spk_p_886 : FcLB (evalCNF [[12], [7, 9], [3, 8, 9], [6, 7, 8]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_885

theorem s_W5_spk_p_887 : FcLB (evalCNF [[11, 12], [12, 13], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_658

theorem s_W5_spk_p_888 : FcLB (evalCNF [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_887

theorem s_W5_spk_p_889 : FcLB (evalCNF [[11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_888

theorem s_W5_spk_p_890 : FcLB (evalCNF [[11, 12], [12, 13], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_822

theorem s_W5_spk_p_891 : FcLB (evalCNF [[7, 8], [11, 12], [12, 13], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_890

theorem s_W5_spk_p_892 : FcLB (evalCNF [[11, 12], [12, 13], [6, 7, 8], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_891

theorem s_W5_spk_p_893 : FcLB (evalCNF [[7, 8], [3, 8, 9], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_418

theorem s_W5_spk_p_894 : FcLB (evalCNF [[3, 8, 9], [6, 7, 8], [7, 9, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_893

theorem s_W5_spk_p_895 : FcLB (evalCNF [[3, 8, 9], [6, 7, 8], [7, 9, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_459

theorem s_W5_spk_p_896 : FcLB (evalCNF [[12], [3, 8, 9], [6, 7, 8], [7, 9, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_895

theorem s_W5_spk_p_897 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_417

theorem s_W5_spk_p_898 : FcLB (evalCNF [[7, 8], [3, 8, 9], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_897

theorem s_W5_spk_p_899 : FcLB (evalCNF [[3, 8, 9], [6, 7, 8], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_898

theorem s_W5_spk_p_900 : FcLB (evalCNF [[12], [3, 8, 9], [6, 7, 8], [7, 9, 11]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_879

theorem s_W5_spk_p_901 : FcLB (evalCNF [[12], [7, 8], [8, 9], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_475

theorem s_W5_spk_p_902 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_474

theorem s_W5_spk_p_903 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_902

theorem s_W5_spk_p_904 : FcLB (evalCNF [[8], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_845

theorem s_W5_spk_p_905 : FcLB (evalCNF [[12], [7, 8], [8, 9], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_902

theorem s_W5_spk_p_906 : FcLB (evalCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 8 :=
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
  cnf_first_gate (vs := [7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_903)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_904)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_869)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_903) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_903) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_869) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_903)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km3 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_869) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_869) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_869)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_903) (fg_km4 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_903) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_903)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_556)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_903)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_901)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km3 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_903) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_903) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_903)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_907 : FcLB (evalCNF [[7, 8], [11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_906

theorem s_W5_spk_p_908 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_897

theorem s_W5_spk_p_909 : FcLB (evalCNF [[12], [7, 8], [8, 9], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_897

theorem s_W5_spk_p_910 : FcLB (evalCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 8 :=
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
  cnf_first_gate (vs := [7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_867)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_556)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_908) (fg_km4 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_908) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_904) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_909) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_904)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_867)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_867)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_908) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_908) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_867) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_909) (fg_km3 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_867) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_867) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_867)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_556) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_909) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_556)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_419) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_909) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_419)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_909) (fg_km3 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_908) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_908) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_908)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_911 : FcLB (evalCNF [[8, 9], [11, 12], [12, 13], [6, 7, 8], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_910

theorem s_W5_spk_p_912 : FcLB (evalCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]]) 11 :=
  have hn : isNormCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 3 false = [[8, 9], [11, 12], [12, 13], [6, 7, 8], [7, 9, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[8, 9], [11, 12], [12, 13], [6, 7, 8], [7, 9, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 3 true = [[11, 12], [12, 13], [6, 7, 8], [7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[11, 12], [12, 13], [6, 7, 8], [7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 6 false = [[7, 8], [11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[7, 8], [11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 6 true = [[11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[11, 12], [12, 13], [3, 8, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 7 false = [[6, 8], [11, 12], [12, 13], [3, 8, 9], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [11, 12], [12, 13], [3, 8, 9], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 7 true = [[11, 12], [12, 13], [3, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[11, 12], [12, 13], [3, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 8 false = [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn0_8 : isNormCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr1_8 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 8 true = [[11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 9 false = [[3, 8], [11, 12], [12, 13], [6, 7, 8], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3, 8], [11, 12], [12, 13], [6, 7, 8], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 9 true = [[11, 12], [12, 13], [6, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [12, 13], [6, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 11 false = [[12], [3, 8, 9], [6, 7, 8], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [3, 8, 9], [6, 7, 8], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 11 true = [[12, 13], [3, 8, 9], [6, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [3, 8, 9], [6, 7, 8]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 12 false = [[11], [13], [3, 8, 9], [6, 7, 8]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [3, 8, 9], [6, 7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 12 true = [[3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 13 false = [[12], [3, 8, 9], [6, 7, 8], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [3, 8, 9], [6, 7, 8], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [7, 9, 11, 13]] 13 true = [[11, 12], [3, 8, 9], [6, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [3, 8, 9], [6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [3, 6, 7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_892) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_892) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_892) (fg_km4 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_877)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_892) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_884)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_892) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_892) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_911) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_892) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_892)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_907) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_853)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_877) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_907) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_877) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_877)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_907) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_896) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_907) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_896) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_907) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_889) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_907) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_907) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_889) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_889)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_877) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_853)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_884)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_896) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_853)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_853) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_900) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_853)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_877) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_884)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_896) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_877) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_896) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_877)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_877) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880) (fg_km3 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_877) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_877) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_877) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_900) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_877)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_896) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_884)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_884) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_900) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_884)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_896) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_11 hr1_11 hr0_12 hr0_11 rfl (Or.inr ⟨rfl, hn0_12, rfl⟩) (Or.inr ⟨rfl, hn1_11, rfl⟩) rfl (le_of_ble rfl) s_W5_spk_p_894) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_880)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_896) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_896) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_900) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_11 hr1_11 hr1_13 hr0_11 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn1_11, rfl⟩) rfl (le_of_ble rfl) s_W5_spk_p_886)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_900) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_12 hr0_12 hr1_13 hr1_12 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn0_12, rfl⟩) rfl (le_of_ble rfl) s_W5_spk_p_899) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_880) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_880)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_913 : FcLB (evalCNF [[11, 12], [12, 13], [3, 8, 9], [6, 7, 8], [0, 7, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_912

theorem s_W5_spk_p_914 : FcLB (evalCNF [[12, 13], [3, 8, 9], [4, 11, 12], [6, 7, 8], [0, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_913

theorem s_W5_spk_p_915 : FcLB (evalCNF [[3, 8, 9], [4, 11, 12], [6, 7, 8], [12, 13, 14], [0, 7, 9, 11, 13]]) 14 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_914

theorem s_W5_spk_p_916 : FcLB (evalCNF [[3, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_917 : FcLB (evalCNF [[7], [3, 10], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_916

theorem s_W5_spk_p_918 : FcLB (evalCNF [[3, 10], [7, 13], [10, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_919 : FcLB (evalCNF [[3, 10], [6, 7], [7, 13], [10, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_917 s_W5_spk_p_918

theorem s_W5_spk_p_920 : FcLB (evalCNF [[3, 10], [6, 7], [7, 13], [10, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_919

theorem s_W5_spk_p_921 : FcLB (evalCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_922 : FcLB (evalCNF [[12, 13], [7, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_555

theorem s_W5_spk_p_923 : FcLB (evalCNF [[6, 7], [12, 13], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_922

theorem s_W5_spk_p_924 : FcLB (evalCNF [[3, 10], [6, 7], [12, 13], [7, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_923

theorem s_W5_spk_p_925 : FcLB (evalCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  have hn : isNormCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 3 false = [[10], [6, 7], [7, 11, 13], [12, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[10], [6, 7], [7, 11, 13], [12, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 3 true = [[6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 6 false = [[7], [3, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[7], [3, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 6 true = [[3, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 10], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 7 false = [[6], [3, 10], [11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [3, 10], [11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 7 true = [[3, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[3, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 10 false = [[3], [6, 7], [11, 12], [7, 11, 13], [12, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[3], [6, 7], [11, 12], [7, 11, 13], [12, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 10 true = [[6, 7], [7, 11, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [7, 11, 13], [12, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 11 false = [[3, 10], [6, 7], [7, 13], [10, 12], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[3, 10], [6, 7], [7, 13], [10, 12], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 11 true = [[3, 10], [6, 7], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[3, 10], [6, 7], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 12 false = [[3, 10], [6, 7], [10, 11], [13, 14], [7, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[3, 10], [6, 7], [10, 11], [13, 14], [7, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 12 true = [[3, 10], [6, 7], [7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[3, 10], [6, 7], [7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 13 false = [[3, 10], [6, 7], [7, 11], [12, 14], [10, 11, 12]] := rfl
  have hr1_13 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 13 true = [[3, 10], [6, 7], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[3, 10], [6, 7], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 14 false = [[3, 10], [6, 7], [12, 13], [7, 11, 13], [10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[3, 10], [6, 7], [12, 13], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 14 true = [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [3, 6, 7, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_655) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_655) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_655) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_655) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_655) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn1_14 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_667) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_655) (fg_km1_d2 hn hn1_14 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_655)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_654) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_654) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_670) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_654) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_654)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_661)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_920)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_629) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_924) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_921)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_920)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_661) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_924) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_921)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_920)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_920) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_924) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_921)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_620) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_924) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_620)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_644) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_924) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_644)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_926 : FcLB (evalCNF [[9, 10], [10, 11], [13, 14], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_99

theorem s_W5_spk_p_927 : FcLB (evalCNF [[6], [9, 10], [10, 11], [13, 14], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_926

theorem s_W5_spk_p_928 : FcLB (evalCNF [[6, 7], [13, 14], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_929 : FcLB (evalCNF [[6, 7], [13, 14], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_928

theorem s_W5_spk_p_930 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_98

theorem s_W5_spk_p_931 : FcLB (evalCNF [[6, 7], [9, 10], [10, 11], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_930

theorem s_W5_spk_p_932 : FcLB (evalCNF [[14], [6, 7], [9, 10], [10, 11], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_931

theorem s_W5_spk_p_933 : FcLB (evalCNF [[6, 7], [13, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_139

theorem s_W5_spk_p_934 : FcLB (evalCNF [[10], [6, 7], [13, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_933

theorem s_W5_spk_p_935 : FcLB (evalCNF [[6, 7], [9, 10], [13, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_934

theorem s_W5_spk_p_936 : FcLB (evalCNF [[10], [6, 7], [13, 14], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_480

theorem s_W5_spk_p_937 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_744

theorem s_W5_spk_p_938 : FcLB (evalCNF [[6, 7], [9, 10], [10, 11], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_937

theorem s_W5_spk_p_939 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_743

theorem s_W5_spk_p_940 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_939

theorem s_W5_spk_p_941 : FcLB (evalCNF [[9, 10], [10, 11], [13, 14], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_940

theorem s_W5_spk_p_942 : FcLB (evalCNF [[6, 7], [13, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_567

theorem s_W5_spk_p_943 : FcLB (evalCNF [[9], [6, 7], [13, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_942

theorem s_W5_spk_p_944 : FcLB (evalCNF [[9], [11], [6, 7], [13, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_943

theorem s_W5_spk_p_945 : FcLB (evalCNF [[10], [6, 7], [13, 14], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_928

theorem s_W5_spk_p_946 : FcLB (evalCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 6 false = [[7], [9, 10], [10, 11], [13, 14]] := rfl
  have hn0_6 : isNormCNF [[7], [9, 10], [10, 11], [13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 6 true = [[9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 7 false = [[6], [9, 10], [10, 11], [13, 14], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[6], [9, 10], [10, 11], [13, 14], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 7 true = [[9, 10], [10, 11], [13, 14]] := rfl
  have hn1_7 : isNormCNF [[9, 10], [10, 11], [13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 9 false = [[10], [6, 7], [13, 14], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [6, 7], [13, 14], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 9 true = [[6, 7], [10, 11], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [10, 11], [13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 10 false = [[9], [11], [6, 7], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [6, 7], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 10 true = [[6, 7], [13, 14], [7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 11 false = [[10], [6, 7], [13, 14], [7, 9, 13]] := rfl
  have hr1_11 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 11 true = [[6, 7], [9, 10], [13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [9, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 13 false = [[14], [6, 7], [9, 10], [10, 11], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[14], [6, 7], [9, 10], [10, 11], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 13 true = [[6, 7], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [9, 10], [10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 14 false = [[13], [6, 7], [9, 10], [10, 11]] := rfl
  have hn0_14 : isNormCNF [[13], [6, 7], [9, 10], [10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 14 true = [[6, 7], [9, 10], [10, 11], [7, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [9, 10], [10, 11], [7, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_941)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_945) (fg_km3 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_941) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_941) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_941)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_941) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_929) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_941) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_929)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km3 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_941) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_941)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km4 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_941)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_941) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_938) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_941) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_941)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_945) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_929)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km3 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_927) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_938)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_945) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_929) (fg_km6 hn hn1_9 hr1_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_944 rfl (le_of_ble rfl) s_W5_spk_p_929) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_929)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km6 hn hn1_9 hr1_9 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_935 rfl (le_of_ble rfl) s_W5_spk_p_936)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_945) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_938) (fg_km4 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_938) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_938)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km6 hn hn0_10 hr0_10 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_935 rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_929)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_929) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_929)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_938) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_938) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_929) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_929)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_932)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_936) (fg_km4 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_938) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_938)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_932) (fg_km2_d1 hn hr1_14 rfl (le_of_ble rfl) s_W5_spk_p_938)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_947 : FcLB (evalCNF [[6, 7], [10, 11], [13, 14], [3, 9, 10], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_946

theorem s_W5_spk_p_948 : FcLB (evalCNF [[3, 10], [7, 11], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_949 : FcLB (evalCNF [[3, 10], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_950 : FcLB (evalCNF [[10], [7, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_632

theorem s_W5_spk_p_951 : FcLB (evalCNF [[3, 10], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_950

theorem s_W5_spk_p_952 : FcLB (evalCNF [[12], [3, 10], [7, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_951

theorem s_W5_spk_p_953 : FcLB (evalCNF [[10], [12, 14]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_254

theorem s_W5_spk_p_954 : FcLB (evalCNF [[3, 10], [12, 14]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_953

theorem s_W5_spk_p_955 : FcLB (evalCNF [[11], [3, 10], [12, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_954

theorem s_W5_spk_p_956 : FcLB (evalCNF [[3, 10]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_92

theorem s_W5_spk_p_957 : FcLB (evalCNF [[11], [3, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_956

theorem s_W5_spk_p_958 : FcLB (evalCNF [[11], [12], [3, 10]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_957

theorem s_W5_spk_p_959 : FcLB (evalCNF [[3, 10], [7, 11], [12, 14], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_948 s_W5_spk_p_949 s_W5_spk_p_952 s_W5_spk_p_955 s_W5_spk_p_958

theorem s_W5_spk_p_960 : FcLB (evalCNF [[3, 10], [6, 7], [7, 11], [12, 14], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_959

theorem s_W5_spk_p_961 : FcLB (evalCNF [[10, 11], [3, 9, 10], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_939

theorem s_W5_spk_p_962 : FcLB (evalCNF [[6, 7], [10, 11], [3, 9, 10], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_961

theorem s_W5_spk_p_963 : FcLB (evalCNF [[14], [6, 7], [10, 11], [3, 9, 10], [7, 9, 11]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_962

theorem s_W5_spk_p_964 : FcLB (evalCNF [[3, 9], [11, 12], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_965 : FcLB (evalCNF [[3, 9], [6, 7], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_966 : FcLB (evalCNF [[9], [11, 12]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_262

theorem s_W5_spk_p_967 : FcLB (evalCNF [[3, 9], [11, 12]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_966

theorem s_W5_spk_p_968 : FcLB (evalCNF [[7], [3, 9], [11, 12]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_967

theorem s_W5_spk_p_969 : FcLB (evalCNF [[9], [6, 7]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_613

theorem s_W5_spk_p_970 : FcLB (evalCNF [[3, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_969

theorem s_W5_spk_p_971 : FcLB (evalCNF [[11], [3, 9], [6, 7]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_970

theorem s_W5_spk_p_972 : FcLB (evalCNF [[11], [3, 9]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_871

theorem s_W5_spk_p_973 : FcLB (evalCNF [[7], [11], [3, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_972

theorem s_W5_spk_p_974 : FcLB (evalCNF [[3, 9], [6, 7], [11, 12], [7, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_964 s_W5_spk_p_965 s_W5_spk_p_968 s_W5_spk_p_971 s_W5_spk_p_973

theorem s_W5_spk_p_975 : FcLB (evalCNF [[3, 9], [6, 7], [11, 12], [12, 14], [7, 9, 11]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_974

theorem s_W5_spk_p_976 : FcLB (evalCNF [[9, 10], [10, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_977 : FcLB (evalCNF [[7], [9, 10], [10, 12], [12, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_976

theorem s_W5_spk_p_978 : FcLB (evalCNF [[7, 9], [9, 10], [10, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_979 : FcLB (evalCNF [[6, 7], [7, 9], [9, 10], [10, 12], [12, 14]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_977 s_W5_spk_p_978

theorem s_W5_spk_p_980 : FcLB (evalCNF [[6, 7], [7, 9], [10, 12], [12, 14], [3, 9, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_979

theorem s_W5_spk_p_981 : FcLB (evalCNF [[9, 11], [10, 11], [3, 9, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_738

theorem s_W5_spk_p_982 : FcLB (evalCNF [[9, 11], [3, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_981

theorem s_W5_spk_p_983 : FcLB (evalCNF [[3, 9, 10], [7, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_982

theorem s_W5_spk_p_984 : FcLB (evalCNF [[6, 7], [3, 9, 10], [7, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_983

theorem s_W5_spk_p_985 : FcLB (evalCNF [[9, 11], [10, 11], [3, 9, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_798

theorem s_W5_spk_p_986 : FcLB (evalCNF [[10, 11], [3, 9, 10], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_985

theorem s_W5_spk_p_987 : FcLB (evalCNF [[3, 9, 10], [7, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_986

theorem s_W5_spk_p_988 : FcLB (evalCNF [[12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_987

theorem s_W5_spk_p_989 : FcLB (evalCNF [[6, 7], [12, 14], [7, 9, 11], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_990 : FcLB (evalCNF [[9, 11], [3, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_803

theorem s_W5_spk_p_991 : FcLB (evalCNF [[9, 11], [12, 14], [3, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_990

theorem s_W5_spk_p_992 : FcLB (evalCNF [[6], [9, 11], [12, 14], [3, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_991

theorem s_W5_spk_p_993 : FcLB (evalCNF [[9, 10], [7, 9, 11], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_930

theorem s_W5_spk_p_994 : FcLB (evalCNF [[6, 7], [9, 10], [7, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_993

theorem s_W5_spk_p_995 : FcLB (evalCNF [[6, 7], [9, 10], [12, 14], [7, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_994

theorem s_W5_spk_p_996 : FcLB (evalCNF [[9, 10], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_997 : FcLB (evalCNF [[12, 14], [3, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_996

theorem s_W5_spk_p_998 : FcLB (evalCNF [[7], [12, 14], [3, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_997

theorem s_W5_spk_p_999 : FcLB (evalCNF [[6, 7], [9, 10], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
