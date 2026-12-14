import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3
import FcKernel.Certs.M8_rim_p_c4
import FcKernel.Certs.M8_rim_p_c5
import FcKernel.Certs.M8_rim_p_c6
import FcKernel.Certs.M8_rim_p_c7
import FcKernel.Certs.M8_rim_p_c8
import FcKernel.Certs.M8_rim_p_c9
import FcKernel.Certs.M8_rim_p_c10
import FcKernel.Certs.M8_rim_p_c11
import FcKernel.Certs.M8_rim_p_c12
import FcKernel.Certs.M8_rim_p_c13
import FcKernel.Certs.M8_rim_p_c14

namespace FcKernel.Certs

theorem s_M8_rim_p_3750 : FcLB (evalCNF [[17], [3, 10], [10, 11], [11, 12]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3749

theorem s_M8_rim_p_3751 : FcLB (evalCNF [[3, 10], [10, 11], [11, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3752 : FcLB (evalCNF [[3, 10], [8, 17], [10, 11], [11, 12], [12, 17]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3750 s_M8_rim_p_3751

theorem s_M8_rim_p_3753 : FcLB (evalCNF [[3, 10], [8, 17], [10, 11], [11, 12], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3752

theorem s_M8_rim_p_3754 : FcLB (evalCNF [[3, 10], [8, 17], [10, 11], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3753

theorem s_M8_rim_p_3755 : FcLB (evalCNF [[14], [3, 10], [8, 17], [10, 11], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3754

theorem s_M8_rim_p_3756 : FcLB (evalCNF [[3, 10], [11, 16], [13, 14], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2441

theorem s_M8_rim_p_3757 : FcLB (evalCNF [[3, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3756

theorem s_M8_rim_p_3758 : FcLB (evalCNF [[17], [3, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3757

theorem s_M8_rim_p_3759 : FcLB (evalCNF [[8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3731

theorem s_M8_rim_p_3760 : FcLB (evalCNF [[10], [8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3759

theorem s_M8_rim_p_3761 : FcLB (evalCNF [[3, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1327

theorem s_M8_rim_p_3762 : FcLB (evalCNF [[3, 10], [8, 17], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3761

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3763 : FcLB (evalCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  have hn : isNormCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_3 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 3 false = [[10], [8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_3 : isNormCNF [[10], [8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_3 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 3 true = [[8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_3 : isNormCNF [[8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 8 false = [[17], [3, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_8 : isNormCNF [[17], [3, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_8 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 8 true = [[3, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_8 : isNormCNF [[3, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 10 false = [[3], [8, 17], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[3], [8, 17], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 10 true = [[8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 11 false = [[3, 10], [8, 17], [10, 15], [12, 16], [13, 14], [14, 15], [12, 13, 17]] := rfl
  have hn0_11 : isNormCNF [[3, 10], [8, 17], [10, 15], [12, 16], [13, 14], [14, 15], [12, 13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 11 true = [[3, 10], [8, 17], [13, 14], [14, 15], [12, 13, 17]] := rfl
  have hn1_11 : isNormCNF [[3, 10], [8, 17], [13, 14], [14, 15], [12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 12 false = [[3, 10], [8, 17], [11, 16], [13, 14], [13, 17], [14, 15], [10, 11, 15]] := rfl
  have hn0_12 : isNormCNF [[3, 10], [8, 17], [11, 16], [13, 14], [13, 17], [14, 15], [10, 11, 15]] = true := rfl
  have hr1_12 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 12 true = [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15]] := rfl
  have hn1_12 : isNormCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15]] = true := rfl
  have hr0_13 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 13 false = [[14], [3, 10], [8, 17], [12, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[14], [3, 10], [8, 17], [12, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 13 true = [[3, 10], [8, 17], [14, 15], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[3, 10], [8, 17], [14, 15], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 14 false = [[13], [15], [3, 10], [8, 17], [11, 12, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [3, 10], [8, 17], [11, 12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 14 true = [[3, 10], [8, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[3, 10], [8, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 15 false = [[14], [3, 10], [8, 17], [10, 11], [11, 12, 16], [12, 13, 17]] := rfl
  have hr1_15 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 15 true = [[3, 10], [8, 17], [13, 14], [11, 12, 16], [12, 13, 17]] := rfl
  have hr0_16 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 16 false = [[3, 10], [8, 17], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] := rfl
  have hn0_16 : isNormCNF [[3, 10], [8, 17], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr1_16 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 16 true = [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] := rfl
  have hn1_16 : isNormCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 17 false = [[8], [3, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_17 : isNormCNF [[8], [3, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 17 true = [[3, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[3, 10], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [3, 8, 10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_M8_rim_p_3740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km2_d2 hn hn0_3 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740) (fg_km2_d2 hn hn1_3 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn0_3 hr0_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725) (fg_km2_d2 hn hn1_3 hr1_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn1_3 hr1_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn1_16 hr0_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn0_16 hr1_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740) (fg_km1_d2 hn hn1_16 hr1_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn1_17 hr0_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3760) (fg_km1_d2 hn hn0_17 hr1_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740) (fg_km1_d2 hn hn1_17 hr1_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3740)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3758) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3745)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3758) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3745)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3758) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3745)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3758) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3758) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3745) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3745)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3758) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3745) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3744) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3744)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3758) (fg_km4 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3748) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3745) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_M8_rim_p_3745)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3747) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km3 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3744)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3748) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3738)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3747) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3744) (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3748) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3733)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3747) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3744) (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3748) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3739)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3747) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3707) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3744) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3744)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3748) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3747) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3748) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3707)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3744) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3748) (fg_km4 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3748) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3714)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3755) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3725)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3762) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3744) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3744)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3764 : FcLB (evalCNF [[9, 17], [13, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1256

theorem s_M8_rim_p_3765 : FcLB (evalCNF [[12], [9, 17], [13, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3764

theorem s_M8_rim_p_3766 : FcLB (evalCNF [[9, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1872

theorem s_M8_rim_p_3767 : FcLB (evalCNF [[13], [9, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3766

theorem s_M8_rim_p_3768 : FcLB (evalCNF [[12], [13], [9, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1250

theorem s_M8_rim_p_3769 : FcLB (evalCNF [[9, 17], [12, 16], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1977 s_M8_rim_p_180 s_M8_rim_p_3765 s_M8_rim_p_3767 s_M8_rim_p_3768

theorem s_M8_rim_p_3770 : FcLB (evalCNF [[15], [9, 17], [12, 16], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3769

theorem s_M8_rim_p_3771 : FcLB (evalCNF [[9, 17], [12, 16], [13, 14], [14, 15], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3769

theorem s_M8_rim_p_3772 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [13, 14], [14, 15], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3770 s_M8_rim_p_3771

theorem s_M8_rim_p_3773 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [13, 14], [14, 15], [3, 9, 10], [12, 13, 17]]) 12 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_288 s_M8_rim_p_3772

theorem s_M8_rim_p_3774 : FcLB (evalCNF [[10, 15], [12, 16], [13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3773

theorem s_M8_rim_p_3775 : FcLB (evalCNF [[9], [11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1189

theorem s_M8_rim_p_3776 : FcLB (evalCNF [[9, 10], [11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1189

theorem s_M8_rim_p_3777 : FcLB (evalCNF [[8, 9], [9, 10], [11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3775 s_M8_rim_p_3776

theorem s_M8_rim_p_3778 : FcLB (evalCNF [[8, 9], [9, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3777

theorem s_M8_rim_p_3779 : FcLB (evalCNF [[8, 9], [12, 13], [13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3778

theorem s_M8_rim_p_3780 : FcLB (evalCNF [[9], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3735

theorem s_M8_rim_p_3781 : FcLB (evalCNF [[9, 17], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3735

theorem s_M8_rim_p_3782 : FcLB (evalCNF [[3, 9], [9, 17], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 11 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3780 s_M8_rim_p_3781

theorem s_M8_rim_p_3783 : FcLB (evalCNF [[3, 9], [9, 17], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3782

theorem s_M8_rim_p_3784 : FcLB (evalCNF [[3, 9], [11, 15], [13, 14], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3783

theorem s_M8_rim_p_3785 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 9 false = [[10], [17], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[10], [17], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 9 true = [[10, 15], [13, 14], [13, 17], [14, 15]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 10 false = [[9], [15], [13, 14], [13, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [15], [13, 14], [13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 10 true = [[9, 17], [13, 14], [13, 17], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 13 false = [[14], [17], [9, 10], [10, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [17], [9, 10], [10, 15]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 13 true = [[9, 10], [9, 17], [10, 15], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 17], [10, 15], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 14 false = [[13], [15], [9, 10], [9, 17]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [9, 10], [9, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 14 true = [[9, 10], [9, 17], [10, 15], [13, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 17], [10, 15], [13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 15 false = [[10], [14], [9, 17], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[10], [14], [9, 17], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 15 true = [[9, 10], [9, 17], [13, 14], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 17], [13, 14], [13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 17 false = [[9], [13], [10, 15], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [13], [10, 15], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 17 true = [[9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3690 rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3690 rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3690 rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3690 rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3690 rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3684)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_276 rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_270)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3687 rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_285 rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3641 rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3687 rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_285 rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_276 rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_270)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3687 rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3687 rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3683)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_285 rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_271)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3786 : FcLB (evalCNF [[9, 10], [9, 17], [13, 14], [13, 17], [14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3785

theorem s_M8_rim_p_3787 : FcLB (evalCNF [[9, 10], [9, 17], [11, 16], [13, 14], [13, 17], [14, 15], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3786

theorem s_M8_rim_p_3788 : FcLB (evalCNF [[9, 10], [11, 16], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3789 : FcLB (evalCNF [[9, 10], [14, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1757

theorem s_M8_rim_p_3790 : FcLB (evalCNF [[11], [9, 10], [14, 15]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3789

theorem s_M8_rim_p_3791 : FcLB (evalCNF [[9, 10], [11, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2438

theorem s_M8_rim_p_3792 : FcLB (evalCNF [[15], [9, 10], [11, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3791

theorem s_M8_rim_p_3793 : FcLB (evalCNF [[11], [15], [9, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1731

theorem s_M8_rim_p_3794 : FcLB (evalCNF [[9, 10], [11, 16], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3477 s_M8_rim_p_3788 s_M8_rim_p_3790 s_M8_rim_p_3792 s_M8_rim_p_3793

theorem s_M8_rim_p_3795 : FcLB (evalCNF [[13], [9, 10], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3794

theorem s_M8_rim_p_3796 : FcLB (evalCNF [[9, 10], [11, 16], [13, 14], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3794

theorem s_M8_rim_p_3797 : FcLB (evalCNF [[9, 10], [11, 16], [13, 14], [13, 17], [14, 15], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3795 s_M8_rim_p_3796

theorem s_M8_rim_p_3798 : FcLB (evalCNF [[9, 10], [11, 16], [13, 14], [13, 17], [14, 15], [8, 9, 17], [10, 11, 15]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3787 s_M8_rim_p_3797

theorem s_M8_rim_p_3799 : FcLB (evalCNF [[11, 16], [13, 14], [13, 17], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3798

theorem s_M8_rim_p_3800 : FcLB (evalCNF [[3, 9], [12, 16], [13, 14], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_360

theorem s_M8_rim_p_3801 : FcLB (evalCNF [[12, 16], [13, 14], [3, 9, 10], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3800

theorem s_M8_rim_p_3802 : FcLB (evalCNF [[13, 14], [3, 9, 10], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3801

theorem s_M8_rim_p_3803 : FcLB (evalCNF [[14], [10, 11], [3, 9, 10], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3699

theorem s_M8_rim_p_3804 : FcLB (evalCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3645

theorem s_M8_rim_p_3805 : FcLB (evalCNF [[13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3745

theorem s_M8_rim_p_3806 : FcLB (evalCNF [[9, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3654

theorem s_M8_rim_p_3807 : FcLB (evalCNF [[13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3806

theorem s_M8_rim_p_3808 : FcLB (evalCNF [[9, 10], [9, 17], [12, 17], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3280

theorem s_M8_rim_p_3809 : FcLB (evalCNF [[9, 10], [12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3808

theorem s_M8_rim_p_3810 : FcLB (evalCNF [[12, 17], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3809

theorem s_M8_rim_p_3811 : FcLB (evalCNF [[14], [12, 17], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3810

theorem s_M8_rim_p_3812 : FcLB (evalCNF [[11, 16], [14, 15], [3, 9, 10], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2315

theorem s_M8_rim_p_3813 : FcLB (evalCNF [[9, 17], [11, 16], [14, 15], [3, 9, 10], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3812

theorem s_M8_rim_p_3814 : FcLB (evalCNF [[11, 16], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3813

theorem s_M8_rim_p_3815 : FcLB (evalCNF [[14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3814

theorem s_M8_rim_p_3816 : FcLB (evalCNF [[11, 12], [13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1301

theorem s_M8_rim_p_3817 : FcLB (evalCNF [[14], [9, 10], [9, 17], [11, 12], [12, 17], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_581

theorem s_M8_rim_p_3818 : FcLB (evalCNF [[9, 10], [9, 17], [11, 12], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1295

theorem s_M8_rim_p_3819 : FcLB (evalCNF [[9, 10], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_792

theorem s_M8_rim_p_3820 : FcLB (evalCNF [[15], [9, 10], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3819

theorem s_M8_rim_p_3821 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1146 s_M8_rim_p_1290 s_M8_rim_p_1447 s_M8_rim_p_3820 s_M8_rim_p_1450

theorem s_M8_rim_p_3822 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3821

theorem s_M8_rim_p_3823 : FcLB (evalCNF [[9, 10], [11, 12], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3824 : FcLB (evalCNF [[9, 10], [11, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2428

theorem s_M8_rim_p_3825 : FcLB (evalCNF [[15], [9, 10], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3824

theorem s_M8_rim_p_3826 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3477 s_M8_rim_p_3823 s_M8_rim_p_3790 s_M8_rim_p_3825 s_M8_rim_p_3793

theorem s_M8_rim_p_3827 : FcLB (evalCNF [[9, 10], [9, 17], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 17) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3817 s_M8_rim_p_1272 s_M8_rim_p_3818 s_M8_rim_p_3822 s_M8_rim_p_3826

theorem s_M8_rim_p_3828 : FcLB (evalCNF [[9, 10], [9, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3827

theorem s_M8_rim_p_3829 : FcLB (evalCNF [[9, 17], [13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3828

theorem s_M8_rim_p_3830 : FcLB (evalCNF [[17], [11, 12]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_539

theorem s_M8_rim_p_3831 : FcLB (evalCNF [[9, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3830

theorem s_M8_rim_p_3832 : FcLB (evalCNF [[13], [9, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3831

theorem s_M8_rim_p_3833 : FcLB (evalCNF [[9, 17], [11, 12], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1977 s_M8_rim_p_833 s_M8_rim_p_3765 s_M8_rim_p_3832 s_M8_rim_p_3768

theorem s_M8_rim_p_3834 : FcLB (evalCNF [[9, 10], [9, 17], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 10) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1238 s_M8_rim_p_1234 s_M8_rim_p_1247 s_M8_rim_p_1240 s_M8_rim_p_3833

theorem s_M8_rim_p_3835 : FcLB (evalCNF [[9, 10], [9, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3834

theorem s_M8_rim_p_3836 : FcLB (evalCNF [[9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3835

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3837 : FcLB (evalCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 15 :=
  have hn : isNormCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_3 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 3 false = [[9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_3 : isNormCNF [[9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_3 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 3 true = [[13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_3 : isNormCNF [[13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 8 false = [[9, 17], [13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_8 : isNormCNF [[9, 17], [13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 8 true = [[13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_8 : isNormCNF [[13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 9 false = [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_9 : isNormCNF [[3, 10], [8, 17], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 9 true = [[13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_9 : isNormCNF [[13, 14], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 10 false = [[3, 9], [11, 15], [13, 14], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[3, 9], [11, 15], [13, 14], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 10 true = [[13, 14], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_10 : isNormCNF [[13, 14], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 11 false = [[10, 15], [12, 16], [13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_11 : isNormCNF [[10, 15], [12, 16], [13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 11 true = [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_11 : isNormCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 12 false = [[11, 16], [13, 14], [13, 17], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15]] := rfl
  have hr1_12 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 12 true = [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15]] := rfl
  have hn1_12 : isNormCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 13 false = [[14], [12, 17], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[14], [12, 17], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 13 true = [[14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 14 false = [[13], [15], [3, 9, 10], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [3, 9, 10], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 14 true = [[3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 15 false = [[14], [10, 11], [3, 9, 10], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [10, 11], [3, 9, 10], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 15 true = [[13, 14], [3, 9, 10], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_15 : isNormCNF [[13, 14], [3, 9, 10], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 16 false = [[11, 12], [13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [12, 13, 17]] := rfl
  have hn0_16 : isNormCNF [[11, 12], [13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr1_16 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 16 true = [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [12, 13, 17]] := rfl
  have hn1_16 : isNormCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 17 false = [[8, 9], [12, 13], [13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_17 : isNormCNF [[8, 9], [12, 13], [13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [14, 15], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] 17 true = [[13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_3836) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_3836) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3836) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3836) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3836) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3807)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3836) (fg_km2_d2 hn hn0_3 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3807) (fg_km2_d2 hn hn1_3 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km1_d2 hn hn1_15 hr0_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3836) (fg_km2_d2 hn hn1_3 hr1_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km1_d2 hn hn1_15 hr1_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3816) (fg_km2_d2 hn hn0_3 hr0_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3804) (fg_km2_d2 hn hn1_3 hr1_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3816) (fg_km2_d2 hn hn1_3 hr1_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3804)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km1_d2 hn hn1_17 hr0_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3836) (fg_km2_d2 hn hn1_3 hr1_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km1_d2 hn hn1_17 hr1_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3807)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_M8_rim_p_3829) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3805) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km3 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3816) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3804)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3763) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km3 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3816) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3784)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_M8_rim_p_3816) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3774)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_M8_rim_p_3816) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3799)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700) (fg_km5 hn hn0_14 hr1_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3815 rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km6 hn hn1_13 hr1_13 hr1_15 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3802 rfl (le_of_ble rfl) s_M8_rim_p_3803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3816) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3811) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km6 hn hn0_14 hr0_14 hr1_15 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3802 rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3816) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3804) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km4 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3700)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3816) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3803) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3816) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3779) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3804)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3838 : FcLB (evalCNF [[13, 14], [14, 15], [1, 8, 16], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 17 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3696 s_M8_rim_p_3837

theorem s_M8_rim_p_3839 : FcLB (evalCNF [[13, 14], [14, 15], [1, 8, 16], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3838

theorem s_M8_rim_p_3840 : FcLB (evalCNF [[13, 14], [14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [6, 12, 13, 17]]) 19 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3839

theorem s_M8_rim_p_3841 : FcLB (evalCNF [[14, 15], [1, 8, 16], [3, 9, 10], [7, 13, 14], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [6, 12, 13, 17]]) 20 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3840

theorem s_M8_rim_p_3842 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [3, 9, 10], [7, 13, 14], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [6, 12, 13, 17]]) 21 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3841

theorem s_M8_rim_p_3843 : FcLB (evalCNF [[12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2250

theorem s_M8_rim_p_3844 : FcLB (evalCNF [[12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3843

theorem s_M8_rim_p_3845 : FcLB (evalCNF [[8, 16], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3844

theorem s_M8_rim_p_3846 : FcLB (evalCNF [[9, 18], [12, 13], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2993 s_M8_rim_p_2232 s_M8_rim_p_3031 s_M8_rim_p_2237 s_M8_rim_p_2238

theorem s_M8_rim_p_3847 : FcLB (evalCNF [[8], [9, 18], [12, 13], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3846

theorem s_M8_rim_p_3848 : FcLB (evalCNF [[8, 9], [9, 18], [12, 13], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3846

theorem s_M8_rim_p_3849 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [14, 15], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3847 s_M8_rim_p_3848

theorem s_M8_rim_p_3850 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3849

theorem s_M8_rim_p_3851 : FcLB (evalCNF [[12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2243

theorem s_M8_rim_p_3852 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2794

theorem s_M8_rim_p_3853 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3852

theorem s_M8_rim_p_3854 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3072

theorem s_M8_rim_p_3855 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3854

theorem s_M8_rim_p_3856 : FcLB (evalCNF [[10, 15], [14, 15], [9, 10, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2140

theorem s_M8_rim_p_3857 : FcLB (evalCNF [[10, 15], [14, 15], [9, 10, 18], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_255 s_M8_rim_p_3856

theorem s_M8_rim_p_3858 : FcLB (evalCNF [[8], [10, 15], [14, 15], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3857

theorem s_M8_rim_p_3859 : FcLB (evalCNF [[8, 9], [10, 15], [14, 15], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_244

theorem s_M8_rim_p_3860 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [14, 15], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3858 s_M8_rim_p_3859

theorem s_M8_rim_p_3861 : FcLB (evalCNF [[8, 9], [8, 16], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3860

theorem s_M8_rim_p_3862 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3016

theorem s_M8_rim_p_3863 : FcLB (evalCNF [[8, 9], [8, 16], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3862

theorem s_M8_rim_p_3864 : FcLB (evalCNF [[12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2112

theorem s_M8_rim_p_3865 : FcLB (evalCNF [[8, 9], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3864

theorem s_M8_rim_p_3866 : FcLB (evalCNF [[15], [8, 9], [8, 16], [9, 18], [12, 13], [13, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2794

theorem s_M8_rim_p_3867 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3866 s_M8_rim_p_2806

theorem s_M8_rim_p_3868 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_153

theorem s_M8_rim_p_3869 : FcLB (evalCNF [[9, 10], [10, 15], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3870 : FcLB (evalCNF [[13], [9, 10], [10, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3869

theorem s_M8_rim_p_3871 : FcLB (evalCNF [[9, 10], [10, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3870 s_M8_rim_p_273

theorem s_M8_rim_p_3872 : FcLB (evalCNF [[9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3871

theorem s_M8_rim_p_3873 : FcLB (evalCNF [[15], [8, 9], [8, 16], [9, 10]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2903

theorem s_M8_rim_p_3874 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3875 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [14, 15]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3873 s_M8_rim_p_3874

theorem s_M8_rim_p_3876 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3875

theorem s_M8_rim_p_3877 : FcLB (evalCNF [[12], [8, 9], [8, 16], [9, 10]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2967

theorem s_M8_rim_p_3878 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3877 s_M8_rim_p_3675

theorem s_M8_rim_p_3879 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16], [13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3878

theorem s_M8_rim_p_3880 : FcLB (evalCNF [[8, 9], [8, 16], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3881 : FcLB (evalCNF [[13], [8, 9], [8, 16], [12, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3880

theorem s_M8_rim_p_3882 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3881 s_M8_rim_p_103

theorem s_M8_rim_p_3883 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3882

theorem s_M8_rim_p_3884 : FcLB (evalCNF [[8, 9], [9, 10], [10, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3885 : FcLB (evalCNF [[14], [8, 9], [9, 10], [10, 15]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3884

theorem s_M8_rim_p_3886 : FcLB (evalCNF [[8, 9], [9, 10], [10, 15], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3887 : FcLB (evalCNF [[8, 9], [9, 10], [10, 15], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3885 s_M8_rim_p_3886

theorem s_M8_rim_p_3888 : FcLB (evalCNF [[8, 9], [9, 10], [10, 15], [12, 13], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3887

theorem s_M8_rim_p_3889 : FcLB (evalCNF [[15], [8, 9], [8, 16], [9, 10], [12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_7

theorem s_M8_rim_p_3890 : FcLB (evalCNF [[13], [15], [8, 9], [8, 16], [9, 10], [12, 16]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3889

theorem s_M8_rim_p_3891 : FcLB (evalCNF [[15], [8, 16], [12, 13], [12, 16], [13, 14]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2

theorem s_M8_rim_p_3892 : FcLB (evalCNF [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3891

theorem s_M8_rim_p_3893 : FcLB (evalCNF [[14], [8, 9], [8, 16], [12, 13], [12, 16]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_103

theorem s_M8_rim_p_3894 : FcLB (evalCNF [[10], [14], [8, 9], [8, 16], [12, 13], [12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3893

theorem s_M8_rim_p_3895 : FcLB (evalCNF [[13], [8, 9], [9, 10], [10, 15], [14, 15]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3886

theorem s_M8_rim_p_3896 : FcLB (evalCNF [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3895

theorem s_M8_rim_p_3897 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 8 false = [[9], [16], [10, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 8 true = [[9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 9 false = [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 9 true = [[8, 16], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 10 false = [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 10 true = [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 12 false = [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 12 true = [[8, 9], [8, 16], [9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 13 false = [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 13 true = [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 14 false = [[13], [15], [8, 9], [8, 16], [9, 10], [12, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 9], [8, 16], [9, 10], [12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 14 true = [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16]] := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 15 false = [[10], [14], [8, 9], [8, 16], [12, 13], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[10], [14], [8, 9], [8, 16], [12, 13], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 15 true = [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16], [13, 14]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 16 false = [[8], [12], [9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 16 true = [[8, 9], [9, 10], [10, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 12, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_50 rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_50 rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3896 rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_50 rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3890 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3894 rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_50 rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3892 rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3896 rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3672 rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3890 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3894 rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3670 rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3896 rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3892 rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3890 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3894 rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3892 rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3896 rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3890 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3896 rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3896 rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3890 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3894 rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3672 rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_9)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3890 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3890 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3894 rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3898 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3897

theorem s_M8_rim_p_3899 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 false = [[9], [16], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 true = [[9, 10], [10, 11], [11, 16]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 false = [[8], [10], [11, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [11, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 true = [[8, 16], [10, 11], [11, 16]] := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 false = [[9], [11], [8, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 true = [[8, 9], [8, 16], [11, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [11, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 false = [[10], [16], [8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 true = [[8, 9], [8, 16], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 16], [9, 10]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 false = [[8], [11], [9, 10]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 10]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 true = [[8, 9], [9, 10], [10, 11]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3021 rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_425)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3022 rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3572 rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3022 rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3021 rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_425)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3021 rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_425)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3021 rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_425)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3572 rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3571 rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3572 rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3900 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [11, 16], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3899

theorem s_M8_rim_p_3901 : FcLB (evalCNF [[8, 9], [8, 16], [11, 16], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3900

theorem s_M8_rim_p_3902 : FcLB (evalCNF [[8, 9], [8, 16], [11, 16], [14, 15], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3901

theorem s_M8_rim_p_3903 : FcLB (evalCNF [[13], [8, 9], [8, 16], [11, 16], [14, 15], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3902

theorem s_M8_rim_p_3904 : FcLB (evalCNF [[8], [10, 18], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2557

theorem s_M8_rim_p_3905 : FcLB (evalCNF [[14], [8, 9], [8, 16], [9, 10], [10, 15]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3874

theorem s_M8_rim_p_3906 : FcLB (evalCNF [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3905

theorem s_M8_rim_p_3907 : FcLB (evalCNF [[10], [12, 13], [12, 16], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_17

theorem s_M8_rim_p_3908 : FcLB (evalCNF [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3907

theorem s_M8_rim_p_3909 : FcLB (evalCNF [[12], [9, 10], [10, 15], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_273

theorem s_M8_rim_p_3910 : FcLB (evalCNF [[8], [12], [9, 10], [10, 15], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3909

theorem s_M8_rim_p_3911 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 8 false = [[9], [16], [10, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 8 true = [[9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 9 false = [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 9 true = [[8, 16], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 10 false = [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 10 true = [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 12 false = [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 12 true = [[8, 9], [8, 16], [9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 13 false = [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 13 true = [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16], [14, 15]] := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 14 false = [[13], [15], [8, 9], [8, 16], [9, 10], [12, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 9], [8, 16], [9, 10], [12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 14 true = [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 15 false = [[10], [14], [8, 9], [8, 16], [12, 13], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[10], [14], [8, 9], [8, 16], [12, 13], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 15 true = [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16], [13, 14]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 16 false = [[8], [12], [9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 16 true = [[8, 9], [9, 10], [10, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 12, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3908 rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_43 rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_46 rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3906 rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3677 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3894 rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3910 rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3872) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3908 rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3908 rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3906 rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3677 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3908 rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3910 rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3664) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_46 rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3906 rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3677 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3894 rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3910 rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3883) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3906 rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3677 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3894 rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3910 rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3876) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3906 rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3906 rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3906 rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3666)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3677 rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3910 rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3868) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3910 rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3879) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3888)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3912 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [12, 13], [12, 16], [14, 15], [9, 10, 18], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3911

theorem s_M8_rim_p_3913 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 false = [[9], [16], [12, 13], [13, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [12, 13], [13, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 true = [[9, 18], [12, 13], [12, 16], [13, 18]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 false = [[8], [18], [12, 13], [12, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [18], [12, 13], [12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 true = [[8, 16], [12, 13], [12, 16], [13, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 false = [[13], [16], [8, 9], [9, 18]] := rfl
  have hn0_12 : isNormCNF [[13], [16], [8, 9], [9, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 true = [[8, 9], [8, 16], [9, 18], [13, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [9, 18], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 false = [[12], [18], [8, 9], [8, 16]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [8, 9], [8, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 true = [[8, 9], [8, 16], [9, 18], [12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 16], [9, 18], [12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 false = [[8], [12], [9, 18], [13, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [9, 18], [13, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 true = [[8, 9], [9, 18], [12, 13], [13, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 18], [12, 13], [13, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 false = [[9], [13], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [13], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 true = [[8, 9], [8, 16], [12, 13], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [12, 13], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 12, 13, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2607 rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2607 rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2607 rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2607 rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2607 rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_168 rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2604 rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_171 rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2610 rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2604 rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_168 rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2610 rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2604 rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2604 rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2610 rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3914 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [12, 16], [13, 18], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3913

theorem s_M8_rim_p_3915 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3914

theorem s_M8_rim_p_3916 : FcLB (evalCNF [[15], [8, 9], [8, 16], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3915

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3917 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 14 :=
  have hn : isNormCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 8 false = [[9], [16], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 8 true = [[12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 9 false = [[8], [10, 18], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10, 18], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 9 true = [[8, 16], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 10 false = [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 10 true = [[8, 9], [8, 16], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 11 false = [[8, 9], [8, 16], [10, 15], [12, 13], [12, 16], [14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 11 true = [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 12 false = [[13], [8, 9], [8, 16], [11, 16], [14, 15], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_12 : isNormCNF [[13], [8, 9], [8, 16], [11, 16], [14, 15], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 12 true = [[8, 9], [8, 16], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 13 false = [[12], [8, 9], [8, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [8, 9], [8, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 13 true = [[8, 9], [8, 16], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 16], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 14 false = [[15], [8, 9], [8, 16], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [8, 9], [8, 16], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 14 true = [[8, 9], [8, 16], [12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 16], [12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 15 false = [[14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16]] := rfl
  have hn0_15 : isNormCNF [[14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 15 true = [[8, 9], [8, 16], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 16], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 16 false = [[8], [11, 12], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11, 12], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 16 true = [[8, 9], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 18 false = [[8, 9], [8, 16], [9, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_18 : isNormCNF [[8, 9], [8, 16], [9, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 18 true = [[8, 9], [8, 16], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 14, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3904) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3845) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3851) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3851)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3851)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3863) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3851) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3851)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3853) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3853)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3898) (fg_km4 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3898) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3898) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3851)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3904) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3845)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3863) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3863)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3853) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3853)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3898) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3904) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3898) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3845)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3863)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3853)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3898) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3867)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3912) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3850)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3903) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3861)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3853) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3853)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3898) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3898) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3863)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3916) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3855)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3898) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3898) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3853)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1192) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3865)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3918 : FcLB (evalCNF [[8, 9], [8, 16], [14, 15], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3917

theorem s_M8_rim_p_3919 : FcLB (evalCNF [[11, 12], [12, 13], [13, 18], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_547

theorem s_M8_rim_p_3920 : FcLB (evalCNF [[11, 12], [13, 18], [6, 12, 13], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3919

theorem s_M8_rim_p_3921 : FcLB (evalCNF [[11, 12], [6, 12, 13], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3920

theorem s_M8_rim_p_3922 : FcLB (evalCNF [[6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3921

theorem s_M8_rim_p_3923 : FcLB (evalCNF [[16], [6, 12]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3401

theorem s_M8_rim_p_3924 : FcLB (evalCNF [[6, 12], [8, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3923

theorem s_M8_rim_p_3925 : FcLB (evalCNF [[11], [6, 12], [8, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3924

theorem s_M8_rim_p_3926 : FcLB (evalCNF [[6, 12], [8, 16], [10, 11], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2278 s_M8_rim_p_3511 s_M8_rim_p_3152 s_M8_rim_p_3925 s_M8_rim_p_2636

theorem s_M8_rim_p_3927 : FcLB (evalCNF [[18], [6, 12], [8, 16], [10, 11], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3926

theorem s_M8_rim_p_3928 : FcLB (evalCNF [[6, 12], [8, 16], [10, 11], [14, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3927

theorem s_M8_rim_p_3929 : FcLB (evalCNF [[6, 12], [8, 16], [14, 18], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3928

theorem s_M8_rim_p_3930 : FcLB (evalCNF [[10, 11], [10, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3931 : FcLB (evalCNF [[12], [10, 11], [10, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3930

theorem s_M8_rim_p_3932 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3933 : FcLB (evalCNF [[6, 12], [10, 11], [10, 18], [11, 12], [14, 18]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3931 s_M8_rim_p_3932

theorem s_M8_rim_p_3934 : FcLB (evalCNF [[6, 12], [10, 11], [10, 18], [14, 18], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3933

theorem s_M8_rim_p_3935 : FcLB (evalCNF [[6, 12], [10, 11], [14, 18], [9, 10, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3934

theorem s_M8_rim_p_3936 : FcLB (evalCNF [[6, 12], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3935

theorem s_M8_rim_p_3937 : FcLB (evalCNF [[8, 9], [14, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3938 : FcLB (evalCNF [[8, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_610

theorem s_M8_rim_p_3939 : FcLB (evalCNF [[18], [8, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3938

theorem s_M8_rim_p_3940 : FcLB (evalCNF [[9], [14, 18]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_316

theorem s_M8_rim_p_3941 : FcLB (evalCNF [[8, 9], [14, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3940

theorem s_M8_rim_p_3942 : FcLB (evalCNF [[10], [8, 9], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3941

theorem s_M8_rim_p_3943 : FcLB (evalCNF [[10], [18], [8, 9]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1619

theorem s_M8_rim_p_3944 : FcLB (evalCNF [[8, 9], [10, 11], [14, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_744 s_M8_rim_p_3937 s_M8_rim_p_3939 s_M8_rim_p_3942 s_M8_rim_p_3943

theorem s_M8_rim_p_3945 : FcLB (evalCNF [[6], [8, 9], [10, 11], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3944

theorem s_M8_rim_p_3946 : FcLB (evalCNF [[6, 12], [8, 9], [10, 11], [14, 18], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3945

theorem s_M8_rim_p_3947 : FcLB (evalCNF [[6, 12], [8, 9], [14, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3946

theorem s_M8_rim_p_3948 : FcLB (evalCNF [[8, 9], [14, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3949 : FcLB (evalCNF [[8, 9], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_304

theorem s_M8_rim_p_3950 : FcLB (evalCNF [[10], [8, 9], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3949

theorem s_M8_rim_p_3951 : FcLB (evalCNF [[8, 9], [10, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3948 s_M8_rim_p_1769 s_M8_rim_p_3950 s_M8_rim_p_1773 s_M8_rim_p_1776

theorem s_M8_rim_p_3952 : FcLB (evalCNF [[16], [8, 9], [10, 15], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3951

theorem s_M8_rim_p_3953 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3951

theorem s_M8_rim_p_3954 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [12, 16], [14, 18], [9, 10, 18]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3952 s_M8_rim_p_3953

theorem s_M8_rim_p_3955 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [10, 15], [12, 16], [14, 18], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3954

theorem s_M8_rim_p_3956 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 false = [[9], [16], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 true = [[9, 10], [10, 11], [11, 16]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 false = [[8], [10], [11, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [11, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 true = [[8, 16], [10, 11], [11, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 11], [11, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 false = [[9], [11], [8, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 true = [[8, 9], [8, 16], [11, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [11, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 false = [[10], [16], [8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 true = [[8, 9], [8, 16], [9, 10]] := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 false = [[8], [11], [9, 10]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 10]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 true = [[8, 9], [9, 10], [10, 11]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3021 rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_425)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3022 rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3572 rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3571 rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3021 rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_425)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3572 rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3021 rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_425)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3572 rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3571 rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3572 rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3957 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3956

theorem s_M8_rim_p_3958 : FcLB (evalCNF [[8, 9], [8, 16], [11, 16], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3957

theorem s_M8_rim_p_3959 : FcLB (evalCNF [[8, 9], [8, 16], [11, 16], [14, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3958

theorem s_M8_rim_p_3960 : FcLB (evalCNF [[6], [8, 9], [8, 16], [11, 16], [14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3959

theorem s_M8_rim_p_3961 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [9, 18], [11, 15], [14, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3408

theorem s_M8_rim_p_3962 : FcLB (evalCNF [[8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3862

theorem s_M8_rim_p_3963 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [9, 10], [12, 16]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3877 s_M8_rim_p_3675

theorem s_M8_rim_p_3964 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [9, 10], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3963

theorem s_M8_rim_p_3965 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [9, 10, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3964

theorem s_M8_rim_p_3966 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3965

theorem s_M8_rim_p_3967 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3854

theorem s_M8_rim_p_3968 : FcLB (evalCNF [[6, 12], [10, 18], [14, 18], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3934

theorem s_M8_rim_p_3969 : FcLB (evalCNF [[8], [6, 12], [10, 18], [14, 18], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3968

theorem s_M8_rim_p_3970 : FcLB (evalCNF [[14], [6, 12], [8, 9], [8, 16], [9, 10], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3485

theorem s_M8_rim_p_3971 : FcLB (evalCNF [[6, 12], [10, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3972 : FcLB (evalCNF [[18], [6, 12], [10, 11], [11, 12]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3971

theorem s_M8_rim_p_3973 : FcLB (evalCNF [[6, 12], [10, 11], [10, 18], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3974 : FcLB (evalCNF [[6, 12], [10, 11], [10, 18], [11, 12], [14, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3972 s_M8_rim_p_3973

theorem s_M8_rim_p_3975 : FcLB (evalCNF [[6, 12], [10, 11], [11, 12], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3974

theorem s_M8_rim_p_3976 : FcLB (evalCNF [[6, 12], [11, 12], [14, 18], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3975

theorem s_M8_rim_p_3977 : FcLB (evalCNF [[8], [6, 12], [11, 12], [14, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3976

theorem s_M8_rim_p_3978 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3502

theorem s_M8_rim_p_3979 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3978

theorem s_M8_rim_p_3980 : FcLB (evalCNF [[18], [6, 12], [8, 9], [8, 16], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3979

theorem s_M8_rim_p_3981 : FcLB (evalCNF [[8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3953

theorem s_M8_rim_p_3982 : FcLB (evalCNF [[12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3981

theorem s_M8_rim_p_3983 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3072

theorem s_M8_rim_p_3984 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [10, 11], [14, 18], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3983

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3985 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  have hn : isNormCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_6 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 6 false = [[12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_6 : isNormCNF [[12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_6 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 6 true = [[8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_6 : isNormCNF [[8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_8 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 8 false = [[9], [16], [6, 12], [14, 18], [10, 11, 15]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [6, 12], [14, 18], [10, 11, 15]] = true := rfl
  have hr1_8 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 8 true = [[6, 12], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_8 : isNormCNF [[6, 12], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 9 false = [[8], [6, 12], [10, 18], [14, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [6, 12], [10, 18], [14, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 9 true = [[6, 12], [8, 16], [14, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[6, 12], [8, 16], [14, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 10 false = [[6, 12], [8, 9], [8, 16], [9, 18], [11, 15], [14, 18], [11, 12, 16]] := rfl
  have hn0_10 : isNormCNF [[6, 12], [8, 9], [8, 16], [9, 18], [11, 15], [14, 18], [11, 12, 16]] = true := rfl
  have hr1_10 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 10 true = [[6, 12], [8, 9], [8, 16], [14, 18], [11, 12, 16]] := rfl
  have hn1_10 : isNormCNF [[6, 12], [8, 9], [8, 16], [14, 18], [11, 12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 11 false = [[6, 12], [8, 9], [8, 16], [10, 15], [12, 16], [14, 18], [9, 10, 18]] := rfl
  have hn0_11 : isNormCNF [[6, 12], [8, 9], [8, 16], [10, 15], [12, 16], [14, 18], [9, 10, 18]] = true := rfl
  have hr1_11 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 11 true = [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18]] := rfl
  have hn1_11 : isNormCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18]] = true := rfl
  have hr0_12 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 12 false = [[6], [8, 9], [8, 16], [11, 16], [14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_12 : isNormCNF [[6], [8, 9], [8, 16], [11, 16], [14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_12 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 12 true = [[8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_14 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 14 false = [[18], [6, 12], [8, 9], [8, 16], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_14 : isNormCNF [[18], [6, 12], [8, 9], [8, 16], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 14 true = [[6, 12], [8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_14 : isNormCNF [[6, 12], [8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 15 false = [[6, 12], [8, 9], [8, 16], [10, 11], [14, 18], [9, 10, 18], [11, 12, 16]] := rfl
  have hn0_15 : isNormCNF [[6, 12], [8, 9], [8, 16], [10, 11], [14, 18], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 15 true = [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [11, 12, 16]] := rfl
  have hn1_15 : isNormCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 16 false = [[8], [6, 12], [11, 12], [14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hr1_16 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 16 true = [[6, 12], [8, 9], [14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hr0_18 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 18 false = [[14], [6, 12], [8, 9], [8, 16], [9, 10], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [6, 12], [8, 9], [8, 16], [9, 10], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 18 true = [[6, 12], [8, 9], [8, 16], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_18 : isNormCNF [[6, 12], [8, 9], [8, 16], [10, 11, 15], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 11, 12, 14, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km4 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_M8_rim_p_3962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn0_6 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn1_6 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn1_18 hr0_6 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3982) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962) (fg_km1_d2 hn hn1_18 hr1_6 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3962)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3969) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3929) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3980) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3967) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3966) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3970) (fg_km4 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3970) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3936)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3929)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3929)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3929)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3980) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3967) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3980) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3967)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3966) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3970) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3970) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3929)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3980) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3967)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3966) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3970) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3961)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3980) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3967)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3966) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3970) (fg_km3 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3955)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3980) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3970) (fg_km3 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3960)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3966) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3980) (fg_km4 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3970) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3967) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_M8_rim_p_3967)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3984) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3966) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3966)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3977) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3947)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3986 : FcLB (evalCNF [[8, 9], [13, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_304

theorem s_M8_rim_p_3987 : FcLB (evalCNF [[10], [8, 9], [13, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3986

theorem s_M8_rim_p_3988 : FcLB (evalCNF [[10, 15], [13, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_645

theorem s_M8_rim_p_3989 : FcLB (evalCNF [[9], [10, 15], [13, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3988

theorem s_M8_rim_p_3990 : FcLB (evalCNF [[9], [10], [13, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_295

theorem s_M8_rim_p_3991 : FcLB (evalCNF [[8, 9], [10, 15], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_759 s_M8_rim_p_59 s_M8_rim_p_3987 s_M8_rim_p_3989 s_M8_rim_p_3990

theorem s_M8_rim_p_3992 : FcLB (evalCNF [[16], [8, 9], [10, 15], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3991

theorem s_M8_rim_p_3993 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3991

theorem s_M8_rim_p_3994 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [12, 16], [13, 18], [9, 10, 18]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3992 s_M8_rim_p_3993

theorem s_M8_rim_p_3995 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [12, 16], [13, 18], [6, 12, 13], [9, 10, 18]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_174 s_M8_rim_p_3994

theorem s_M8_rim_p_3996 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [12, 16], [6, 12, 13], [9, 10, 18], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3995

theorem s_M8_rim_p_3997 : FcLB (evalCNF [[13], [8, 9], [8, 16], [9, 10], [10, 11], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2972

theorem s_M8_rim_p_3998 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [12, 13], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2972

theorem s_M8_rim_p_3999 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [12, 13], [13, 14], [11, 12, 16]]) 11 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3997 s_M8_rim_p_3998

end FcKernel.Certs
