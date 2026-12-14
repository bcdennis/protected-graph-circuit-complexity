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

namespace FcKernel.Certs

theorem s_M8_rim_p_2750 : FcLB (evalCNF [[18], [8, 16], [8, 17], [11, 15], [11, 16], [13, 17], [14, 15]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2749

theorem s_M8_rim_p_2751 : FcLB (evalCNF [[9, 17], [9, 18], [11, 15], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1072

theorem s_M8_rim_p_2752 : FcLB (evalCNF [[16], [9, 17], [9, 18], [11, 15], [13, 17], [14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2751

theorem s_M8_rim_p_2753 : FcLB (evalCNF [[8], [9, 18], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1083

theorem s_M8_rim_p_2754 : FcLB (evalCNF [[8], [11], [9, 18], [13, 17], [14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2753

theorem s_M8_rim_p_2755 : FcLB (evalCNF [[15], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_390

theorem s_M8_rim_p_2756 : FcLB (evalCNF [[15], [16], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2755

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2757 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]]) 12 :=
  have hn : isNormCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 8 false = [[16], [9, 17], [9, 18], [11, 15], [13, 17], [14, 15], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [9, 17], [9, 18], [11, 15], [13, 17], [14, 15], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 8 true = [[9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 9 false = [[18], [8, 16], [8, 17], [11, 15], [11, 16], [13, 17], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[18], [8, 16], [8, 17], [11, 15], [11, 16], [13, 17], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 9 true = [[8, 16], [11, 15], [11, 16], [13, 17], [14, 15], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [11, 15], [11, 16], [13, 17], [14, 15], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 11 false = [[15], [16], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[15], [16], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 11 true = [[8, 16], [9, 18], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [9, 18], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 13 false = [[17], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] := rfl
  have hn0_13 : isNormCNF [[17], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 13 true = [[8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [8, 9, 17]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [8, 9, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 14 false = [[15], [8, 16], [9, 18], [11, 16], [13, 17], [13, 18], [8, 9, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [8, 16], [9, 18], [11, 16], [13, 17], [13, 18], [8, 9, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 14 true = [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [8, 9, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [8, 9, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 15 false = [[11], [14], [8, 16], [9, 18], [13, 17], [8, 9, 17]] := rfl
  have hr1_15 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 15 true = [[8, 16], [9, 18], [11, 16], [13, 17], [8, 9, 17], [13, 14, 18]] := rfl
  have hr0_16 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 16 false = [[8], [11], [9, 18], [13, 17], [14, 15], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 18], [13, 17], [14, 15], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 16 true = [[9, 18], [11, 15], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 18], [11, 15], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 17 false = [[13], [8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[13], [8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 17 true = [[8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 18 false = [[9], [8, 16], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] := rfl
  have hn0_18 : isNormCNF [[9], [8, 16], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] 18 true = [[8, 16], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2752) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2752) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2724) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2724)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2747) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2704) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2747) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2704)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2754) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2712) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2754) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2712)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2730) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2717) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2730) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2752) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2752) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2724) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2724)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2747) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2704) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2747) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2704)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2754) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2712) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2754) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2712)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2730) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2730) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2750) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2750) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2721) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2721)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2756) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2698)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2754) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2712) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2754) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2712)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2730) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2717) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2730) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2747) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2747) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2704) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2704)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2741) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2720)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2739) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2711)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2730) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2717) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2730) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2754) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2754) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2712) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2712)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2730) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2730) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2717) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2717)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2758 : FcLB (evalCNF [[15], [8, 16], [9, 18], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2613

theorem s_M8_rim_p_2759 : FcLB (evalCNF [[15], [9, 17], [9, 18], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_264

theorem s_M8_rim_p_2760 : FcLB (evalCNF [[9, 17], [9, 18], [12, 13, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1425

theorem s_M8_rim_p_2761 : FcLB (evalCNF [[9, 17], [9, 18], [12, 13, 17], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_197 s_M8_rim_p_2760

theorem s_M8_rim_p_2762 : FcLB (evalCNF [[9, 17], [9, 18], [14, 15], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2761

theorem s_M8_rim_p_2763 : FcLB (evalCNF [[9, 17], [9, 18], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2759 s_M8_rim_p_2762

theorem s_M8_rim_p_2764 : FcLB (evalCNF [[16], [9, 17], [9, 18], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2763

theorem s_M8_rim_p_2765 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 false = [[12], [15], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 true = [[12, 13], [13, 14], [14, 15]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 false = [[11], [13], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 true = [[11, 15], [13, 14], [14, 15]] := rfl
  have hn1_12 : isNormCNF [[11, 15], [13, 14], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 false = [[12], [14], [11, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 true = [[11, 12], [11, 15], [14, 15]] := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 false = [[13], [15], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 true = [[11, 12], [11, 15], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 15], [12, 13]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 false = [[11], [14], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2516 rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_20)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1268 rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2516 rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_20)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2516 rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_20)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1268 rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1269 rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2515 rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1268 rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_943)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1268 rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_943)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1269 rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2766 : FcLB (evalCNF [[11, 15], [12, 13], [13, 14], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2765

theorem s_M8_rim_p_2767 : FcLB (evalCNF [[11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2766

theorem s_M8_rim_p_2768 : FcLB (evalCNF [[8, 16], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2767

theorem s_M8_rim_p_2769 : FcLB (evalCNF [[9], [8, 16], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2768

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2770 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  have hn : isNormCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 8 false = [[16], [9, 17], [9, 18], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hr1_8 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 8 true = [[9, 18], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hr0_9 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 9 false = [[18], [8, 16], [8, 17], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_9 : isNormCNF [[18], [8, 16], [8, 17], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 9 true = [[8, 16], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 11 false = [[15], [8, 16], [9, 18], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[15], [8, 16], [9, 18], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 11 true = [[8, 16], [9, 18], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [9, 18], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 12 false = [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 12 true = [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 13 false = [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 13 true = [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 14 false = [[15], [8, 16], [9, 18], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [8, 16], [9, 18], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 14 true = [[8, 16], [9, 18], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [9, 18], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 15 false = [[11], [14], [8, 16], [9, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [8, 16], [9, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 15 true = [[8, 16], [9, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [9, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 16 false = [[8], [9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 16 true = [[9, 18], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 18], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 17 false = [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 17 true = [[8, 16], [9, 18], [11, 15], [14, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [9, 18], [11, 15], [14, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 18 false = [[9], [8, 16], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[9], [8, 16], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [9, 18], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 18 true = [[8, 16], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2764) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2590)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2688)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2757) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2758) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2757) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2758) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2697) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2697) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2758) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2585) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2591) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2591)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2758) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2757) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2697) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2697) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2757) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614) (fg_km4 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2591) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2591)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2757) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2697) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km3 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2697) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2697) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2697) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2697) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2591) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693) (fg_km3 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2614)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2693) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2591)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2769) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2599)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2771 : FcLB (evalCNF [[9, 18], [11, 15], [14, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2770

theorem s_M8_rim_p_2772 : FcLB (evalCNF [[8, 16], [11, 15], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2637

theorem s_M8_rim_p_2773 : FcLB (evalCNF [[8, 16], [11, 15], [13, 18], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2772

theorem s_M8_rim_p_2774 : FcLB (evalCNF [[15], [8, 16], [9, 18], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2695

theorem s_M8_rim_p_2775 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2703

theorem s_M8_rim_p_2776 : FcLB (evalCNF [[15], [9, 18], [13, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_881

theorem s_M8_rim_p_2777 : FcLB (evalCNF [[9, 18], [11, 15], [13, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2776

theorem s_M8_rim_p_2778 : FcLB (evalCNF [[9, 18], [12, 13], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2779 : FcLB (evalCNF [[11], [9, 18], [12, 13], [13, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2778

theorem s_M8_rim_p_2780 : FcLB (evalCNF [[9, 18], [11, 12], [12, 13], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2781 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [12, 13], [13, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2779 s_M8_rim_p_2780

theorem s_M8_rim_p_2782 : FcLB (evalCNF [[9, 18], [11, 15], [12, 13], [13, 18], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2781

theorem s_M8_rim_p_2783 : FcLB (evalCNF [[9, 18], [11, 15], [13, 18], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2782

theorem s_M8_rim_p_2784 : FcLB (evalCNF [[11], [8, 16], [9, 18], [13, 17], [13, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2577

theorem s_M8_rim_p_2785 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [13, 18], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2784 s_M8_rim_p_2740

theorem s_M8_rim_p_2786 : FcLB (evalCNF [[18], [8, 16], [8, 17], [11, 15], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2104

theorem s_M8_rim_p_2787 : FcLB (evalCNF [[18], [11, 12], [11, 15], [12, 13]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1264

theorem s_M8_rim_p_2788 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2789 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [12, 13], [13, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2787 s_M8_rim_p_2788

theorem s_M8_rim_p_2790 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2789

theorem s_M8_rim_p_2791 : FcLB (evalCNF [[8], [9, 18], [11, 12], [11, 15], [13, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2790

theorem s_M8_rim_p_2792 : FcLB (evalCNF [[18], [8, 16], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2596

theorem s_M8_rim_p_2793 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]]) 8 :=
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
  cnf_first_gate (vs := [8, 9, 12, 13, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_168 rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2610 rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_168 rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_168 rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_159)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2610 rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2794 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [13, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2793

theorem s_M8_rim_p_2795 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [13, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2794

theorem s_M8_rim_p_2796 : FcLB (evalCNF [[8, 16], [9, 18], [13, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_881

theorem s_M8_rim_p_2797 : FcLB (evalCNF [[11], [8, 16], [9, 18], [13, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2796

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2798 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 12 :=
  have hn : isNormCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 8 false = [[16], [9, 17], [9, 18], [11, 15], [13, 18], [12, 13, 17]] := rfl
  have hn0_8 : isNormCNF [[16], [9, 17], [9, 18], [11, 15], [13, 18], [12, 13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 8 true = [[9, 18], [11, 15], [13, 18], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [11, 15], [13, 18], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 9 false = [[18], [8, 16], [8, 17], [11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_9 : isNormCNF [[18], [8, 16], [8, 17], [11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 9 true = [[8, 16], [11, 15], [13, 18], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [11, 15], [13, 18], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 11 false = [[15], [8, 16], [9, 18], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hr1_11 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 11 true = [[8, 16], [9, 18], [13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [9, 18], [13, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 12 false = [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [13, 18], [8, 9, 17]] := rfl
  have hn0_12 : isNormCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [13, 18], [8, 9, 17]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 12 true = [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 13 false = [[18], [8, 16], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[18], [8, 16], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 13 true = [[8, 16], [9, 18], [11, 15], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [9, 18], [11, 15], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 15 false = [[11], [8, 16], [9, 18], [13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [8, 16], [9, 18], [13, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 15 true = [[8, 16], [9, 18], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [9, 18], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 16 false = [[8], [9, 18], [11, 12], [11, 15], [13, 18], [12, 13, 17]] := rfl
  have hn0_16 : isNormCNF [[8], [9, 18], [11, 12], [11, 15], [13, 18], [12, 13, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 16 true = [[9, 18], [11, 15], [13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 18], [11, 15], [13, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 17 false = [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [13, 18], [11, 12, 16]] := rfl
  have hn0_17 : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [13, 18], [11, 12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 17 true = [[8, 16], [9, 18], [11, 15], [13, 18], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [9, 18], [11, 15], [13, 18], [11, 12, 16]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 18 false = [[9], [13], [8, 16], [11, 15], [11, 12, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [13], [8, 16], [11, 15], [11, 12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [9, 18], [11, 15], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 18 true = [[8, 16], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 12, 13, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2783)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2783)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2792) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2775) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2792) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2775)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2791) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2777) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2791) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2777)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2795) (fg_km4 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2795) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2795) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2783)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2597) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2597) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2783) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2597)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2786) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2773)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2792) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km3 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_M8_rim_p_2696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2791) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2795) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km3 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2774) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2597)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2792) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2791) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2795) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km3 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2785) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2597)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2792) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2792) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2775) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2792) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2792) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2775) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2792) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2792) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2775) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2775)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2797) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2696)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2795) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2791) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2795) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2791) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2597) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2777) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2597)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rim_p_2795) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2597) (fg_km4 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2597) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2597)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2799 : FcLB (evalCNF [[9, 18], [11, 15], [13, 18], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2798

theorem s_M8_rim_p_2800 : FcLB (evalCNF [[9, 18], [11, 15], [11, 16], [13, 17], [1, 8, 16], [8, 9, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2720

theorem s_M8_rim_p_2801 : FcLB (evalCNF [[8, 16], [11, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2635

theorem s_M8_rim_p_2802 : FcLB (evalCNF [[12], [8, 16], [11, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2801

theorem s_M8_rim_p_2803 : FcLB (evalCNF [[8, 16], [11, 15], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2655 s_M8_rim_p_2007 s_M8_rim_p_2802 s_M8_rim_p_2010 s_M8_rim_p_2003

theorem s_M8_rim_p_2804 : FcLB (evalCNF [[9], [8, 16], [11, 15], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2803

theorem s_M8_rim_p_2805 : FcLB (evalCNF [[8, 9], [8, 16], [11, 15], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2803

theorem s_M8_rim_p_2806 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2804 s_M8_rim_p_2805

theorem s_M8_rim_p_2807 : FcLB (evalCNF [[8, 9], [9, 18], [11, 15], [12, 13], [1, 8, 16], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2806

theorem s_M8_rim_p_2808 : FcLB (evalCNF [[1, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1279

theorem s_M8_rim_p_2809 : FcLB (evalCNF [[11], [1, 16]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2808

theorem s_M8_rim_p_2810 : FcLB (evalCNF [[1, 16], [11, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2809

theorem s_M8_rim_p_2811 : FcLB (evalCNF [[12], [1, 16], [11, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2810

theorem s_M8_rim_p_2812 : FcLB (evalCNF [[1, 16], [11, 15], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1996 s_M8_rim_p_1995 s_M8_rim_p_2657 s_M8_rim_p_2811 s_M8_rim_p_2660

theorem s_M8_rim_p_2813 : FcLB (evalCNF [[9], [1, 16], [11, 15], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2812

theorem s_M8_rim_p_2814 : FcLB (evalCNF [[1, 16], [9, 17], [11, 15], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2812

theorem s_M8_rim_p_2815 : FcLB (evalCNF [[1, 16], [9, 17], [9, 18], [11, 15], [12, 17], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2813 s_M8_rim_p_2814

theorem s_M8_rim_p_2816 : FcLB (evalCNF [[1, 16], [9, 17], [9, 18], [11, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2815

theorem s_M8_rim_p_2817 : FcLB (evalCNF [[11, 15], [12, 13]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_858

theorem s_M8_rim_p_2818 : FcLB (evalCNF [[16], [11, 15], [12, 13]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2817

theorem s_M8_rim_p_2819 : FcLB (evalCNF [[1, 16], [11, 15], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2007 s_M8_rim_p_1995 s_M8_rim_p_2818 s_M8_rim_p_2811 s_M8_rim_p_2660

theorem s_M8_rim_p_2820 : FcLB (evalCNF [[11, 15], [12, 13], [1, 8, 16], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2819

theorem s_M8_rim_p_2821 : FcLB (evalCNF [[11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2820

theorem s_M8_rim_p_2822 : FcLB (evalCNF [[8, 17], [12, 16], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2823 : FcLB (evalCNF [[8, 17], [12, 16], [1, 8, 16], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2100 s_M8_rim_p_2822

theorem s_M8_rim_p_2824 : FcLB (evalCNF [[8, 17], [1, 8, 16], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2823

theorem s_M8_rim_p_2825 : FcLB (evalCNF [[8, 17], [11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2824

theorem s_M8_rim_p_2826 : FcLB (evalCNF [[18], [8, 17], [11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2825

theorem s_M8_rim_p_2827 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2828 : FcLB (evalCNF [[11], [8, 9], [8, 16], [9, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2827

theorem s_M8_rim_p_2829 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2830 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2828 s_M8_rim_p_2829

theorem s_M8_rim_p_2831 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2830

theorem s_M8_rim_p_2832 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2831

theorem s_M8_rim_p_2833 : FcLB (evalCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2832

theorem s_M8_rim_p_2834 : FcLB (evalCNF [[11, 15], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2638

theorem s_M8_rim_p_2835 : FcLB (evalCNF [[11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2834

theorem s_M8_rim_p_2836 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_954

theorem s_M8_rim_p_2837 : FcLB (evalCNF [[9, 18], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2836

theorem s_M8_rim_p_2838 : FcLB (evalCNF [[9, 18], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2837

theorem s_M8_rim_p_2839 : FcLB (evalCNF [[9, 18], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2622

theorem s_M8_rim_p_2840 : FcLB (evalCNF [[9, 18], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2839

theorem s_M8_rim_p_2841 : FcLB (evalCNF [[8, 17], [12, 16], [1, 8, 16], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_139 s_M8_rim_p_341

theorem s_M8_rim_p_2842 : FcLB (evalCNF [[12, 16], [1, 8, 16], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2841

theorem s_M8_rim_p_2843 : FcLB (evalCNF [[9, 18], [12, 16], [1, 8, 16], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2842

theorem s_M8_rim_p_2844 : FcLB (evalCNF [[15], [9, 18], [12, 16], [1, 8, 16], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2843

theorem s_M8_rim_p_2845 : FcLB (evalCNF [[9, 18], [12, 17], [1, 8, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1688

theorem s_M8_rim_p_2846 : FcLB (evalCNF [[9, 18], [1, 8, 16], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2845

theorem s_M8_rim_p_2847 : FcLB (evalCNF [[11], [9, 18], [1, 8, 16], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2846

theorem s_M8_rim_p_2848 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2655 s_M8_rim_p_1996 s_M8_rim_p_2802 s_M8_rim_p_2001 s_M8_rim_p_2003

theorem s_M8_rim_p_2849 : FcLB (evalCNF [[8, 16], [11, 15], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2848

theorem s_M8_rim_p_2850 : FcLB (evalCNF [[11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2849

theorem s_M8_rim_p_2851 : FcLB (evalCNF [[9], [11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2850

theorem s_M8_rim_p_2852 : FcLB (evalCNF [[9, 18], [11, 15], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2839

theorem s_M8_rim_p_2853 : FcLB (evalCNF [[8, 16], [9, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2709

theorem s_M8_rim_p_2854 : FcLB (evalCNF [[9, 18], [1, 8, 16], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2853

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2855 : FcLB (evalCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 13 :=
  have hn : isNormCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_1 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 1 false = [[8, 16], [9, 18], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_1 : isNormCNF [[8, 16], [9, 18], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_1 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 1 true = [[9, 18], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_1 : isNormCNF [[9, 18], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 8 false = [[1, 16], [9, 17], [9, 18], [11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_8 : isNormCNF [[1, 16], [9, 17], [9, 18], [11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 8 true = [[9, 18], [11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 9 false = [[18], [8, 17], [11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_9 : isNormCNF [[18], [8, 17], [11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 9 true = [[11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_9 : isNormCNF [[11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 11 false = [[15], [9, 18], [12, 16], [1, 8, 16], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_11 : isNormCNF [[15], [9, 18], [12, 16], [1, 8, 16], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 11 true = [[9, 18], [1, 8, 16], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 18], [1, 8, 16], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 12 false = [[9, 18], [11, 15], [11, 16], [13, 17], [1, 8, 16], [8, 9, 17]] := rfl
  have hn0_12 : isNormCNF [[9, 18], [11, 15], [11, 16], [13, 17], [1, 8, 16], [8, 9, 17]] = true := rfl
  have hr1_12 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 12 true = [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17]] := rfl
  have hn1_12 : isNormCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17]] = true := rfl
  have hr0_13 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 13 false = [[9, 18], [11, 15], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[9, 18], [11, 15], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 13 true = [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 15 false = [[11], [9, 18], [1, 8, 16], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [9, 18], [1, 8, 16], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 15 true = [[9, 18], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 18], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 16 false = [[1, 8], [9, 18], [11, 12], [11, 15], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 8], [9, 18], [11, 12], [11, 15], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_16 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 16 true = [[9, 18], [11, 15], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 18], [11, 15], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 17 false = [[8, 9], [9, 18], [11, 15], [12, 13], [1, 8, 16], [11, 12, 16]] := rfl
  have hn0_17 : isNormCNF [[8, 9], [9, 18], [11, 15], [12, 13], [1, 8, 16], [11, 12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 17 true = [[9, 18], [11, 15], [1, 8, 16], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[9, 18], [11, 15], [1, 8, 16], [11, 12, 16]] = true := rfl
  have hr0_18 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 18 false = [[9], [11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[9], [11, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] 18 true = [[11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]] := rfl
  cnf_first_gate (vs := [1, 8, 9, 11, 12, 13, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2838) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2838) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2838)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2838) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2838)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2838)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km2_d2 hn hn0_1 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km2_d2 hn hn1_1 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2847) (fg_km2_d2 hn hn0_1 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2840) (fg_km2_d2 hn hn1_1 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2847) (fg_km2_d2 hn hn1_1 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km2_d2 hn hn1_1 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km4 hn hn1_1 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2598) (fg_km2_d2 hn hn1_1 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2838)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn0_1 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835) (fg_km2_d2 hn hn1_1 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn1_1 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2826) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2816) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2826) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2816)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2844) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2816) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2844) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2816)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2816) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2847) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2840) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2847) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2816) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km4 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2816) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2826) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2826) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2844) (fg_km5 hn hn1_11 hr1_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2821 rfl (le_of_ble rfl) s_M8_rim_p_2826)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2826) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2847) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2840) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2847) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2826) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2826) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835) (fg_km5 hn hn0_18 hr1_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2821 rfl (le_of_ble rfl) s_M8_rim_p_2826) (fg_km2_d1 hn hr1_18 rfl (le_of_ble rfl) s_M8_rim_p_2835)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2844) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2847) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2840) (fg_km5 hn hn0_15 hr1_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2854 rfl (le_of_ble rfl) s_M8_rim_p_2844) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_M8_rim_p_2840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2844) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2844) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km4 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833) (fg_km2_d1 hn hr0_13 rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2847) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2800) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_M8_rim_p_2852) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2833) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2847) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2847) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2851) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2835)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2856 : FcLB (evalCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2799 s_M8_rim_p_2855

theorem s_M8_rim_p_2857 : FcLB (evalCNF [[9, 18], [11, 15], [0, 14, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 17 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2771 s_M8_rim_p_2856

theorem s_M8_rim_p_2858 : FcLB (evalCNF [[9, 18], [11, 15], [0, 14, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 18 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2857

theorem s_M8_rim_p_2859 : FcLB (evalCNF [[9, 18], [11, 15], [0, 14, 15], [1, 8, 16], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17], [7, 13, 14, 18]]) 19 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2858

theorem s_M8_rim_p_2860 : FcLB (evalCNF [[9, 18], [11, 15], [0, 14, 15], [1, 8, 16], [11, 12, 16], [2, 8, 9, 17], [6, 12, 13, 17], [7, 13, 14, 18]]) 20 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2859

theorem s_M8_rim_p_2861 : FcLB (evalCNF [[11, 15], [0, 14, 15], [1, 8, 16], [3, 9, 18], [11, 12, 16], [2, 8, 9, 17], [6, 12, 13, 17], [7, 13, 14, 18]]) 21 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2860

theorem s_M8_rim_p_2862 : FcLB (evalCNF [[10, 11], [10, 18], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2863 : FcLB (evalCNF [[13], [10, 11], [10, 18], [11, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2862

theorem s_M8_rim_p_2864 : FcLB (evalCNF [[10, 11], [10, 18], [11, 16], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2865 : FcLB (evalCNF [[10, 11], [10, 18], [11, 16], [13, 17], [13, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2863 s_M8_rim_p_2864

theorem s_M8_rim_p_2866 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [13, 17], [13, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_463 s_M8_rim_p_2189

theorem s_M8_rim_p_2867 : FcLB (evalCNF [[10], [8, 16], [8, 17], [11, 16]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2145

theorem s_M8_rim_p_2868 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2869 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2867 s_M8_rim_p_2868

theorem s_M8_rim_p_2870 : FcLB (evalCNF [[16], [10, 11], [10, 18], [13, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_533

theorem s_M8_rim_p_2871 : FcLB (evalCNF [[10, 11], [10, 18], [11, 16], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2872 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [11, 16], [13, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2870 s_M8_rim_p_2871

theorem s_M8_rim_p_2873 : FcLB (evalCNF [[18], [8, 16], [10, 11], [11, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_425

theorem s_M8_rim_p_2874 : FcLB (evalCNF [[17], [18], [8, 16], [10, 11], [11, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2873

theorem s_M8_rim_p_2875 : FcLB (evalCNF [[13], [8, 16], [8, 17], [11, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2145

theorem s_M8_rim_p_2876 : FcLB (evalCNF [[10], [13], [8, 16], [8, 17], [11, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2875

theorem s_M8_rim_p_2877 : FcLB (evalCNF [[16], [17], [10, 11], [10, 18], [13, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2870

theorem s_M8_rim_p_2878 : FcLB (evalCNF [[8], [11], [10, 18], [13, 17], [13, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_442

theorem s_M8_rim_p_2879 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]]) 10 :=
  have hn : isNormCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 8 false = [[16], [17], [10, 11], [10, 18], [13, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [17], [10, 11], [10, 18], [13, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 8 true = [[10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] := rfl
  have hr0_10 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 10 false = [[11], [18], [8, 16], [8, 17], [13, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [18], [8, 16], [8, 17], [13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 10 true = [[8, 16], [8, 17], [11, 16], [13, 17], [13, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [8, 17], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 11 false = [[10], [16], [8, 17], [13, 17], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 17], [13, 17], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 11 true = [[8, 16], [8, 17], [10, 18], [13, 17], [13, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [8, 17], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 13 false = [[17], [18], [8, 16], [10, 11], [11, 16]] := rfl
  have hn0_13 : isNormCNF [[17], [18], [8, 16], [10, 11], [11, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 13 true = [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 16 false = [[8], [11], [10, 18], [13, 17], [13, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 16 true = [[8, 17], [10, 11], [10, 18], [13, 17], [13, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 17], [10, 11], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 17 false = [[8], [13], [10, 11], [10, 18], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[8], [13], [10, 11], [10, 18], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 17 true = [[8, 16], [10, 11], [10, 18], [11, 16], [13, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [10, 11], [10, 18], [11, 16], [13, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 18 false = [[10], [13], [8, 16], [8, 17], [11, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [13], [8, 16], [8, 17], [11, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 18 true = [[8, 16], [8, 17], [10, 11], [11, 16], [13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [8, 17], [10, 11], [11, 16], [13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 13, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2877 rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2877 rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2877 rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2869) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2877 rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2877 rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2877 rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_461 rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2874 rfl (le_of_ble rfl) s_M8_rim_p_2869) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2869) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2869)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2878 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_459 rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2876 rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_461 rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2869) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_461 rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_461 rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2876 rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2878 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2869) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2874 rfl (le_of_ble rfl) s_M8_rim_p_2869) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2869) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2869)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2876 rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2869) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2878 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2876 rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2876 rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2880 : FcLB (evalCNF [[8, 16], [10, 11], [11, 16], [13, 17], [13, 18], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2879

theorem s_M8_rim_p_2881 : FcLB (evalCNF [[8, 16], [10, 11], [13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2880

theorem s_M8_rim_p_2882 : FcLB (evalCNF [[10, 11], [13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2077

theorem s_M8_rim_p_2883 : FcLB (evalCNF [[10, 11], [13, 18], [1, 8, 16], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2881 s_M8_rim_p_2882

theorem s_M8_rim_p_2884 : FcLB (evalCNF [[10, 11], [13, 18], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2883

theorem s_M8_rim_p_2885 : FcLB (evalCNF [[0], [10, 11], [13, 18], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]]) 16 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2884

theorem s_M8_rim_p_2886 : FcLB (evalCNF [[8, 17], [13, 17], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2887 : FcLB (evalCNF [[10], [8, 17], [13, 17], [13, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2886

theorem s_M8_rim_p_2888 : FcLB (evalCNF [[8, 17], [10, 18], [13, 17], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2889 : FcLB (evalCNF [[8, 17], [10, 11], [10, 18], [13, 17], [13, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2887 s_M8_rim_p_2888

theorem s_M8_rim_p_2890 : FcLB (evalCNF [[11], [10, 18], [13, 17], [13, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_441

theorem s_M8_rim_p_2891 : FcLB (evalCNF [[8], [11], [10, 18], [13, 17], [13, 18]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2890

theorem s_M8_rim_p_2892 : FcLB (evalCNF [[16], [8, 17], [13, 17], [13, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2886

theorem s_M8_rim_p_2893 : FcLB (evalCNF [[10], [16], [8, 17], [13, 17], [13, 18]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2892

theorem s_M8_rim_p_2894 : FcLB (evalCNF [[8], [13], [10, 11], [10, 18], [11, 16]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2863

theorem s_M8_rim_p_2895 : FcLB (evalCNF [[11], [18], [8, 16], [8, 17], [13, 17]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2172

theorem s_M8_rim_p_2896 : FcLB (evalCNF [[17], [18], [8, 16], [10, 11], [11, 16]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_426

theorem s_M8_rim_p_2897 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]]) 10 :=
  have hn : isNormCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 8 false = [[16], [17], [10, 11], [10, 18], [13, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [17], [10, 11], [10, 18], [13, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 8 true = [[10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 10 false = [[11], [18], [8, 16], [8, 17], [13, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [18], [8, 16], [8, 17], [13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 10 true = [[8, 16], [8, 17], [11, 16], [13, 17], [13, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [8, 17], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 11 false = [[10], [16], [8, 17], [13, 17], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 17], [13, 17], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 11 true = [[8, 16], [8, 17], [10, 18], [13, 17], [13, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [8, 17], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 13 false = [[17], [18], [8, 16], [10, 11], [11, 16]] := rfl
  have hn0_13 : isNormCNF [[17], [18], [8, 16], [10, 11], [11, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 13 true = [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 16 false = [[8], [11], [10, 18], [13, 17], [13, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 16 true = [[8, 17], [10, 11], [10, 18], [13, 17], [13, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 17], [10, 11], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 17 false = [[8], [13], [10, 11], [10, 18], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[8], [13], [10, 11], [10, 18], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 17 true = [[8, 16], [10, 11], [10, 18], [11, 16], [13, 18]] := rfl
  have hr0_18 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 18 false = [[10], [13], [8, 16], [8, 17], [11, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [13], [8, 16], [8, 17], [11, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 18 true = [[8, 16], [8, 17], [10, 11], [11, 16], [13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [8, 17], [10, 11], [11, 16], [13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 13, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2895 rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_436)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2893 rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_444)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2896 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2891 rfl (le_of_ble rfl) s_M8_rim_p_2889) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2889) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2889)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2894 rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_464 rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2893 rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_444)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2896 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2891 rfl (le_of_ble rfl) s_M8_rim_p_2889) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2889) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2889)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2894 rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_464 rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2893 rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_444)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2893 rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2889) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_444)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2894 rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2893 rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_444)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2896 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2889) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2894 rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_464 rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2894 rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2889) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_464 rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2889) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2894 rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2872)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2898 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2897

theorem s_M8_rim_p_2899 : FcLB (evalCNF [[0, 14], [8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2898

theorem s_M8_rim_p_2900 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2901 : FcLB (evalCNF [[8, 9], [8, 16], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2902 : FcLB (evalCNF [[9, 10], [10, 11], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2903 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2904 : FcLB (evalCNF [[16], [8, 9]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_398

theorem s_M8_rim_p_2905 : FcLB (evalCNF [[10], [16], [8, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2904

theorem s_M8_rim_p_2906 : FcLB (evalCNF [[9], [11], [8, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_509

theorem s_M8_rim_p_2907 : FcLB (evalCNF [[9], [16], [10, 11]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_610

theorem s_M8_rim_p_2908 : FcLB (evalCNF [[8], [11], [9, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1292

theorem s_M8_rim_p_2909 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]]) 7 :=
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
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 false = [[10], [16], [8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 true = [[8, 9], [8, 16], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 16], [9, 10]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 false = [[8], [11], [9, 10]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 10]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 true = [[8, 9], [9, 10], [10, 11]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2907 rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2906 rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2907 rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2907 rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2906 rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2905 rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2908 rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2906 rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2906 rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2905 rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2910 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [11, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2909

theorem s_M8_rim_p_2911 : FcLB (evalCNF [[13], [8, 16], [9, 10], [10, 11], [11, 16], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2910

theorem s_M8_rim_p_2912 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [11, 16], [13, 17], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2910

theorem s_M8_rim_p_2913 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [11, 16], [13, 14], [13, 17], [8, 9, 17]]) 11 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2911 s_M8_rim_p_2912

theorem s_M8_rim_p_2914 : FcLB (evalCNF [[0, 14], [8, 16], [9, 10], [10, 11], [11, 16], [13, 14], [13, 17], [8, 9, 17]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2913

theorem s_M8_rim_p_2915 : FcLB (evalCNF [[0, 14], [10, 11], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1538

theorem s_M8_rim_p_2916 : FcLB (evalCNF [[0, 14], [10, 18]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1381

theorem s_M8_rim_p_2917 : FcLB (evalCNF [[13], [0, 14], [10, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2916

theorem s_M8_rim_p_2918 : FcLB (evalCNF [[0, 14], [10, 18], [13, 17], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1507 s_M8_rim_p_1506 s_M8_rim_p_2917 s_M8_rim_p_1558 s_M8_rim_p_1500

theorem s_M8_rim_p_2919 : FcLB (evalCNF [[11], [0, 14], [10, 18], [13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2918

theorem s_M8_rim_p_2920 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2918

theorem s_M8_rim_p_2921 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [11, 16], [13, 17], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2919 s_M8_rim_p_2920

theorem s_M8_rim_p_2922 : FcLB (evalCNF [[0, 14], [10, 11], [11, 16], [13, 17], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2921

theorem s_M8_rim_p_2923 : FcLB (evalCNF [[0, 14], [8, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1538

theorem s_M8_rim_p_2924 : FcLB (evalCNF [[0, 14], [8, 16], [8, 17], [13, 14], [13, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1541 s_M8_rim_p_1542

theorem s_M8_rim_p_2925 : FcLB (evalCNF [[0, 14], [8, 16], [13, 14], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2924

theorem s_M8_rim_p_2926 : FcLB (evalCNF [[0, 14], [8, 16], [13, 17], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2925

theorem s_M8_rim_p_2927 : FcLB (evalCNF [[0, 14], [8, 16], [11, 16], [13, 17], [8, 9, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2926

theorem s_M8_rim_p_2928 : FcLB (evalCNF [[0, 14], [8, 16], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2710

theorem s_M8_rim_p_2929 : FcLB (evalCNF [[11], [0, 14], [8, 16], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2928

theorem s_M8_rim_p_2930 : FcLB (evalCNF [[8, 16], [10, 11], [11, 16], [8, 9, 17], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2910

theorem s_M8_rim_p_2931 : FcLB (evalCNF [[14], [8, 16], [10, 11], [11, 16], [8, 9, 17], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2930

theorem s_M8_rim_p_2932 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [11, 16], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2931

theorem s_M8_rim_p_2933 : FcLB (evalCNF [[0], [8, 16], [10, 11], [11, 16], [13, 17], [13, 18], [8, 9, 17], [9, 10, 18]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2880

theorem s_M8_rim_p_2934 : FcLB (evalCNF [[17], [8, 16], [10, 11], [11, 16]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_449

theorem s_M8_rim_p_2935 : FcLB (evalCNF [[17], [18], [8, 16], [10, 11], [11, 16]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2934

theorem s_M8_rim_p_2936 : FcLB (evalCNF [[13], [10, 11], [10, 18], [11, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_437

theorem s_M8_rim_p_2937 : FcLB (evalCNF [[8], [13], [10, 11], [10, 18], [11, 16]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2936

theorem s_M8_rim_p_2938 : FcLB (evalCNF [[8], [11], [10, 18], [13, 17], [13, 18]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_446

theorem s_M8_rim_p_2939 : FcLB (evalCNF [[16], [17], [10, 11], [10, 18], [13, 18]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_430

theorem s_M8_rim_p_2940 : FcLB (evalCNF [[10], [16], [8, 17], [13, 17], [13, 18]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2887

theorem s_M8_rim_p_2941 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]]) 10 :=
  have hn : isNormCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 8 false = [[16], [17], [10, 11], [10, 18], [13, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [17], [10, 11], [10, 18], [13, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 8 true = [[10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 10 false = [[11], [18], [8, 16], [8, 17], [13, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [18], [8, 16], [8, 17], [13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 10 true = [[8, 16], [8, 17], [11, 16], [13, 17], [13, 18]] := rfl
  have hr0_11 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 11 false = [[10], [16], [8, 17], [13, 17], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 17], [13, 17], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 11 true = [[8, 16], [8, 17], [10, 18], [13, 17], [13, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [8, 17], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 13 false = [[17], [18], [8, 16], [10, 11], [11, 16]] := rfl
  have hn0_13 : isNormCNF [[17], [18], [8, 16], [10, 11], [11, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 13 true = [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 16 false = [[8], [11], [10, 18], [13, 17], [13, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 16 true = [[8, 17], [10, 11], [10, 18], [13, 17], [13, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 17], [10, 11], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 17 false = [[8], [13], [10, 11], [10, 18], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[8], [13], [10, 11], [10, 18], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 17 true = [[8, 16], [10, 11], [10, 18], [11, 16], [13, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [10, 11], [10, 18], [11, 16], [13, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 18 false = [[10], [13], [8, 16], [8, 17], [11, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [13], [8, 16], [8, 17], [11, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 18 true = [[8, 16], [8, 17], [10, 11], [11, 16], [13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [8, 17], [10, 11], [11, 16], [13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 13, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2895 rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2940 rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2935 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2938 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2937 rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2939 rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2865)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2895 rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2895 rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2895 rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2895 rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2895 rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2866)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2940 rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2938 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2937 rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2940 rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2168)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2938 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2937 rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2935 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2937 rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2938 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2937 rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2193) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_452)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2942 : FcLB (evalCNF [[8, 16], [10, 11], [11, 16], [13, 17], [13, 18], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2941

theorem s_M8_rim_p_2943 : FcLB (evalCNF [[8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2942

theorem s_M8_rim_p_2944 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 false = [[9], [16], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 true = [[9, 10], [10, 11], [11, 16]] := rfl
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
  have hn1_11 : isNormCNF [[8, 9], [8, 16], [9, 10]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 false = [[8], [11], [9, 10]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 10]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 true = [[8, 9], [9, 10], [10, 11]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2907 rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2907 rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2907 rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2907 rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2906 rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2905 rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2908 rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2906 rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2906 rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2908 rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2945 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2944

theorem s_M8_rim_p_2946 : FcLB (evalCNF [[14], [8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2945

theorem s_M8_rim_p_2947 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2946

theorem s_M8_rim_p_2948 : FcLB (evalCNF [[13], [0, 14], [8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2947

theorem s_M8_rim_p_2949 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [11, 16], [14, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_450 s_M8_rim_p_451

theorem s_M8_rim_p_2950 : FcLB (evalCNF [[8, 16], [10, 11], [11, 16], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2949

theorem s_M8_rim_p_2951 : FcLB (evalCNF [[8, 16], [10, 11], [11, 16], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2950

theorem s_M8_rim_p_2952 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [11, 16], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2951

theorem s_M8_rim_p_2953 : FcLB (evalCNF [[0, 14], [13, 17], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1568

theorem s_M8_rim_p_2954 : FcLB (evalCNF [[8], [0, 14], [13, 17], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2953

theorem s_M8_rim_p_2955 : FcLB (evalCNF [[8], [11], [0, 14], [13, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2954

theorem s_M8_rim_p_2956 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [11, 16], [14, 18], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2950

theorem s_M8_rim_p_2957 : FcLB (evalCNF [[17], [0, 14], [8, 16], [10, 11], [11, 16], [14, 18], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2956

theorem s_M8_rim_p_2958 : FcLB (evalCNF [[8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2930

theorem s_M8_rim_p_2959 : FcLB (evalCNF [[14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2958

theorem s_M8_rim_p_2960 : FcLB (evalCNF [[0, 14], [9, 17], [13, 17], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2062

theorem s_M8_rim_p_2961 : FcLB (evalCNF [[0, 14], [9, 17], [10, 11], [13, 17], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2960

theorem s_M8_rim_p_2962 : FcLB (evalCNF [[16], [0, 14], [9, 17], [10, 11], [13, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2961

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2963 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 14 :=
  have hn : isNormCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 0 false = [[14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_0 : isNormCNF [[14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_0 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 0 true = [[8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_0 : isNormCNF [[8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 8 false = [[16], [0, 14], [9, 17], [10, 11], [13, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [0, 14], [9, 17], [10, 11], [13, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 8 true = [[0, 14], [10, 11], [11, 16], [13, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[0, 14], [10, 11], [11, 16], [13, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 9 false = [[0, 14], [8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[0, 14], [8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 9 true = [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 10 false = [[11], [0, 14], [8, 16], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[11], [0, 14], [8, 16], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 10 true = [[0, 14], [8, 16], [11, 16], [13, 17], [8, 9, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[0, 14], [8, 16], [11, 16], [13, 17], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 11 false = [[10], [16], [0, 14], [13, 17], [8, 9, 17], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [0, 14], [13, 17], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 11 true = [[0, 14], [8, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[0, 14], [8, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 13 false = [[17], [0, 14], [8, 16], [10, 11], [11, 16], [14, 18], [9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[17], [0, 14], [8, 16], [10, 11], [11, 16], [14, 18], [9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 13 true = [[0, 14], [8, 16], [10, 11], [11, 16], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[0, 14], [8, 16], [10, 11], [11, 16], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_14 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 14 false = [[0], [8, 16], [10, 11], [11, 16], [13, 17], [13, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_14 : isNormCNF [[0], [8, 16], [10, 11], [11, 16], [13, 17], [13, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_14 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 14 true = [[8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_16 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 16 false = [[8], [11], [0, 14], [13, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [0, 14], [13, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 16 true = [[0, 14], [10, 11], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hr0_17 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 17 false = [[13], [0, 14], [8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]] := rfl
  have hn0_17 : isNormCNF [[13], [0, 14], [8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]] = true := rfl
  have hr1_17 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 17 true = [[0, 14], [8, 16], [10, 11], [11, 16], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[0, 14], [8, 16], [10, 11], [11, 16], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 18 false = [[0, 14], [8, 16], [9, 10], [10, 11], [11, 16], [13, 14], [13, 17], [8, 9, 17]] := rfl
  have hn0_18 : isNormCNF [[0, 14], [8, 16], [9, 10], [10, 11], [11, 16], [13, 14], [13, 17], [8, 9, 17]] = true := rfl
  have hr1_18 : restrictCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] 18 true = [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [8, 9, 17]] = true := rfl
  cnf_first_gate (vs := [0, 8, 9, 10, 11, 13, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km2_d2 hn hn0_0 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943) (fg_km2_d2 hn hn1_0 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km4 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rim_p_2943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km2_d2 hn hn0_0 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943) (fg_km2_d2 hn hn1_0 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2959) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2943)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km6 hn hn0_8 hr0_8 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2927 rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2922)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2962 rfl (le_of_ble rfl) s_M8_rim_p_2922) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2922) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2957 rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2922) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2922) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2922)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2955 rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2922) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km6 hn hn0_8 hr0_8 hr1_17 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2952 rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km4 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2922) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2922)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km3 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km3 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km3 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2899)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km5 hn hn0_11 hr1_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2927 rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km5 hn hn0_13 hr1_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2927 rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km6 hn hn1_10 hr1_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2955 rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km5 hn hn1_17 hr1_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2927 rfl (le_of_ble rfl) s_M8_rim_p_2929)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2929) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2957 rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km4 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2955 rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km6 hn hn0_11 hr0_11 hr1_17 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2952 rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km4 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km4 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2955 rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km5 hn hn1_17 hr0_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2957 rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km4 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2932)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km3 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2933) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km5 hn hn1_17 hr0_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2955 rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km4 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2915)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914) (fg_km4 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2914)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2964 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [11, 16], [13, 17], [9, 10, 18], [13, 14, 18], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2963

theorem s_M8_rim_p_2965 : FcLB (evalCNF [[0, 14], [10, 11], [11, 16], [13, 17], [1, 8, 16], [9, 10, 18], [13, 14, 18], [2, 8, 9, 17]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2964

theorem s_M8_rim_p_2966 : FcLB (evalCNF [[8, 9], [8, 16], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2967 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2968 : FcLB (evalCNF [[8], [11, 16]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2298

theorem s_M8_rim_p_2969 : FcLB (evalCNF [[8], [10], [11, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2968

theorem s_M8_rim_p_2970 : FcLB (evalCNF [[9], [11], [8, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2635

theorem s_M8_rim_p_2971 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]]) 7 :=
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
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 false = [[10], [16], [8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 true = [[8, 9], [8, 16], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 16], [9, 10]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 false = [[8], [11], [9, 10]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 10]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 true = [[8, 9], [9, 10], [10, 11]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2969 rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2970 rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2907 rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2908 rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2970 rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2969 rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2908 rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2970 rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2970 rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2908 rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2972 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2971

theorem s_M8_rim_p_2973 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2972

theorem s_M8_rim_p_2974 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_514 s_M8_rim_p_2973

theorem s_M8_rim_p_2975 : FcLB (evalCNF [[14], [8, 16], [9, 10], [10, 11], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2974

theorem s_M8_rim_p_2976 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [13, 14], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2974

theorem s_M8_rim_p_2977 : FcLB (evalCNF [[0, 14], [8, 16], [9, 10], [10, 11], [13, 14], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2975 s_M8_rim_p_2976

theorem s_M8_rim_p_2978 : FcLB (evalCNF [[0, 14], [8, 16], [9, 10], [10, 11], [13, 14], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2977

theorem s_M8_rim_p_2979 : FcLB (evalCNF [[0, 14], [9, 10], [10, 11], [13, 14], [1, 8, 16], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2978

theorem s_M8_rim_p_2980 : FcLB (evalCNF [[10, 11], [14, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2981 : FcLB (evalCNF [[10, 11], [14, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_317

theorem s_M8_rim_p_2982 : FcLB (evalCNF [[9], [10, 11], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2981

theorem s_M8_rim_p_2983 : FcLB (evalCNF [[8, 9], [10, 11], [14, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1618 s_M8_rim_p_2980 s_M8_rim_p_1621 s_M8_rim_p_2982 s_M8_rim_p_611

theorem s_M8_rim_p_2984 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2983

theorem s_M8_rim_p_2985 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2984

theorem s_M8_rim_p_2986 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [10, 11], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2985

theorem s_M8_rim_p_2987 : FcLB (evalCNF [[0, 14], [12, 13], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2988 : FcLB (evalCNF [[0, 14], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1512

theorem s_M8_rim_p_2989 : FcLB (evalCNF [[18], [0, 14], [12, 13]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2988

theorem s_M8_rim_p_2990 : FcLB (evalCNF [[0, 14], [10, 18], [12, 13], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2987 s_M8_rim_p_2231 s_M8_rim_p_2989 s_M8_rim_p_2549 s_M8_rim_p_2550

theorem s_M8_rim_p_2991 : FcLB (evalCNF [[0, 14], [12, 13], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2990

theorem s_M8_rim_p_2992 : FcLB (evalCNF [[0, 14], [8, 9], [12, 13], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2991

theorem s_M8_rim_p_2993 : FcLB (evalCNF [[9, 18], [12, 13], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2994 : FcLB (evalCNF [[9, 18], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1077

theorem s_M8_rim_p_2995 : FcLB (evalCNF [[14], [9, 18], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2994

theorem s_M8_rim_p_2996 : FcLB (evalCNF [[0, 14], [9, 18], [12, 13], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2987 s_M8_rim_p_2993 s_M8_rim_p_2989 s_M8_rim_p_2995 s_M8_rim_p_2550

theorem s_M8_rim_p_2997 : FcLB (evalCNF [[0, 14], [12, 13], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2996

theorem s_M8_rim_p_2998 : FcLB (evalCNF [[0, 14], [10, 11], [12, 13], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2997

theorem s_M8_rim_p_2999 : FcLB (evalCNF [[9], [0, 14], [12, 13], [13, 14, 18]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2987

end FcKernel.Certs
