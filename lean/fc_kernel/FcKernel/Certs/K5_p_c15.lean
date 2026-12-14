import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c10
import FcKernel.Certs.K5_p_c12
import FcKernel.Certs.K5_p_c13
import FcKernel.Certs.K5_p_c14

namespace FcKernel.Certs

theorem s_K5_p_3750 : FcLB (evalCNF [[8, 11], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_3751 : FcLB (evalCNF [[9, 11], [8, 11, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3750

theorem s_K5_p_3752 : FcLB (evalCNF [[6], [9, 11], [11, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1030

theorem s_K5_p_3753 : FcLB (evalCNF [[6, 9], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_3754 : FcLB (evalCNF [[9, 11], [6, 9, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3753

theorem s_K5_p_3755 : FcLB (evalCNF [[11], [6, 8], [6, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1173

theorem s_K5_p_3756 : FcLB (evalCNF [[6, 8], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_3757 : FcLB (evalCNF [[6, 8], [8, 11, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3756

theorem s_K5_p_3758 : FcLB (evalCNF [[9], [6, 8], [8, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1175

theorem s_K5_p_3759 : FcLB (evalCNF [[6, 8], [6, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_3760 : FcLB (evalCNF [[6, 8], [6, 9, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3759

theorem s_K5_p_3761 : FcLB (evalCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]]) 6 :=
  have hn : isNormCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] 6 false = [[8], [9, 11], [9, 13]] := rfl
  have hr1_6 : restrictCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] 6 true = [[9, 11], [8, 11, 13]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] 8 false = [[6], [9, 11], [11, 13]] := rfl
  have hn0_8 : isNormCNF [[6], [9, 11], [11, 13]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] 8 true = [[9, 11], [6, 9, 13]] := rfl
  have hn1_8 : isNormCNF [[9, 11], [6, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] 9 false = [[11], [6, 8], [6, 13]] := rfl
  have hn0_9 : isNormCNF [[11], [6, 8], [6, 13]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] 9 true = [[6, 8], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] 11 false = [[9], [6, 8], [8, 13]] := rfl
  have hn0_11 : isNormCNF [[9], [6, 8], [8, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] 11 true = [[6, 8], [6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] 13 false = [[6, 8], [6, 9], [8, 11], [9, 11]] := rfl
  have hn0_13 : isNormCNF [[6, 8], [6, 9], [8, 11], [9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] 13 true = [[6, 8], [9, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [9, 11]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3751) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3751)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3751) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3751)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3751) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3751)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3751) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3751)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3752) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3752) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3754) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3752) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3752) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3754) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3752) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3752) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3754) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3754)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3755) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3755) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3757) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3755) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3755) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3757) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3757)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3758) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3758) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3760) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3760)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_3762 : FcLB (evalCNF [[6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3761 s_K5_p_98

theorem s_K5_p_3763 : FcLB (evalCNF [[6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3762

theorem s_K5_p_3764 : FcLB (evalCNF [[6, 8], [1, 9, 11], [6, 9, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3763

theorem s_K5_p_3765 : FcLB (evalCNF [[0, 6, 8], [1, 9, 11], [6, 9, 12, 13], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3764

theorem s_K5_p_3766 : FcLB (evalCNF [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3761

theorem s_K5_p_3767 : FcLB (evalCNF [[3], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3761

theorem s_K5_p_3768 : FcLB (evalCNF [[3, 14], [9, 11], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3769 : FcLB (evalCNF [[6], [3, 14], [9, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3768

theorem s_K5_p_3770 : FcLB (evalCNF [[3], [9, 11], [9, 13]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1028

theorem s_K5_p_3771 : FcLB (evalCNF [[3, 14], [9, 11], [9, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3770

theorem s_K5_p_3772 : FcLB (evalCNF [[8], [3, 14], [9, 11], [9, 13]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3771

theorem s_K5_p_3773 : FcLB (evalCNF [[3, 14], [9, 11], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1659

theorem s_K5_p_3774 : FcLB (evalCNF [[3, 14], [6, 8], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3775 : FcLB (evalCNF [[3, 14], [6, 8], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3774

theorem s_K5_p_3776 : FcLB (evalCNF [[3, 14], [6, 8], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3777 : FcLB (evalCNF [[9], [3, 14], [6, 8], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3776

theorem s_K5_p_3778 : FcLB (evalCNF [[6, 8], [6, 9], [9, 11], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3779 : FcLB (evalCNF [[3, 14], [6, 8], [6, 9], [9, 11], [8, 11, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_855 s_K5_p_3778

theorem s_K5_p_3780 : FcLB (evalCNF [[3], [6, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3753

theorem s_K5_p_3781 : FcLB (evalCNF [[3, 14], [6, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3780

theorem s_K5_p_3782 : FcLB (evalCNF [[3, 14], [9, 11], [6, 9, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3781

theorem s_K5_p_3783 : FcLB (evalCNF [[3], [6, 8], [6, 13]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1173

theorem s_K5_p_3784 : FcLB (evalCNF [[3, 14], [6, 8], [6, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3783

theorem s_K5_p_3785 : FcLB (evalCNF [[11], [3, 14], [6, 8], [6, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3784

theorem s_K5_p_3786 : FcLB (evalCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 3 false = [[14], [6, 8], [9, 11], [6, 9, 13]] := rfl
  have hn0_3 : isNormCNF [[14], [6, 8], [9, 11], [6, 9, 13]] = true := rfl
  have hr1_3 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 3 true = [[6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hr0_6 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 6 false = [[8], [3, 14], [9, 11], [9, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [3, 14], [9, 11], [9, 13]] = true := rfl
  have hr1_6 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 6 true = [[3, 14], [9, 11], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 14], [9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 8 false = [[6], [3, 14], [9, 11], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [3, 14], [9, 11], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 8 true = [[3, 14], [9, 11], [6, 9, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 14], [9, 11], [6, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 9 false = [[11], [3, 14], [6, 8], [6, 13]] := rfl
  have hn0_9 : isNormCNF [[11], [3, 14], [6, 8], [6, 13]] = true := rfl
  have hr1_9 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 9 true = [[3, 14], [6, 8], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[3, 14], [6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 11 false = [[9], [3, 14], [6, 8], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[9], [3, 14], [6, 8], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 11 true = [[3, 14], [6, 8], [6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 14], [6, 8], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 13 false = [[3, 14], [6, 8], [6, 9], [9, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[3, 14], [6, 8], [6, 9], [9, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 13 true = [[3, 14], [6, 8], [9, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 14], [6, 8], [9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 14 false = [[3], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[3, 14], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13, 14]] 14 true = [[6, 8], [9, 11], [6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [9, 11], [6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [3, 6, 8, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3766) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3766) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3766) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3766) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3766) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_122) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3766) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3766)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3769) (fg_km5 hn hn1_8 hr0_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3772 rfl (le_of_ble rfl) s_K5_p_3773) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3773) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3773)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3772 rfl (le_of_ble rfl) s_K5_p_3773) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3775) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3773) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3777) (fg_km5 hn hn1_11 hr0_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3772 rfl (le_of_ble rfl) s_K5_p_3773) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3773) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3779) (fg_km4 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3779) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3773) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km4 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3773) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3773)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3769) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3769) (fg_km5 hn hn0_9 hr1_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3782 rfl (le_of_ble rfl) s_K5_p_3769) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3769) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3769) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3777) (fg_km5 hn hn1_11 hr1_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3782 rfl (le_of_ble rfl) s_K5_p_3769)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3769) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3769) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3779) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3769) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3769) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3767)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3777) (fg_km5 hn hn1_11 hr0_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3785 rfl (le_of_ble rfl) s_K5_p_3775) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3775) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3775)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3779) (fg_km4 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3779) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3775) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3775)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km4 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3775) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3775)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3777) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3777) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3779) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3777) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3777) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3767)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3779) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3779) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3779)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3787 : FcLB (evalCNF [[3, 14], [6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3786

theorem s_K5_p_3788 : FcLB (evalCNF [[3, 14], [9, 11], [6, 9, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_195

theorem s_K5_p_3789 : FcLB (evalCNF [[3, 14], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3788

theorem s_K5_p_3790 : FcLB (evalCNF [[3, 14], [9, 11], [0, 6, 8], [6, 9, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3786

theorem s_K5_p_3791 : FcLB (evalCNF [[3, 14], [6, 8], [6, 9, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_99

theorem s_K5_p_3792 : FcLB (evalCNF [[3, 14], [0, 6, 8], [6, 9, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3791

theorem s_K5_p_3793 : FcLB (evalCNF [[0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3763

theorem s_K5_p_3794 : FcLB (evalCNF [[3, 14], [6, 8], [6, 9], [1, 9, 11], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3779

theorem s_K5_p_3795 : FcLB (evalCNF [[3, 14], [6, 9], [0, 6, 8], [1, 9, 11], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3794

theorem s_K5_p_3796 : FcLB (evalCNF [[0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3762

theorem s_K5_p_3797 : FcLB (evalCNF [[3], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3796

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3798 : FcLB (evalCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 0 false = [[3, 14], [6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 0 true = [[3, 14], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[3, 14], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 1 false = [[3, 14], [9, 11], [0, 6, 8], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[3, 14], [9, 11], [0, 6, 8], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 1 true = [[3, 14], [0, 6, 8], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[3, 14], [0, 6, 8], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 3 false = [[14], [0, 6, 8], [1, 9, 11], [6, 9, 13]] := rfl
  have hn0_3 : isNormCNF [[14], [0, 6, 8], [1, 9, 11], [6, 9, 13]] = true := rfl
  have hr1_3 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 3 true = [[0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 6 false = [[0, 8], [3, 14], [9, 13], [1, 9, 11], [8, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [3, 14], [9, 13], [1, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 6 true = [[3, 14], [1, 9, 11], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 14], [1, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 8 false = [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 8 true = [[3, 14], [1, 9, 11], [6, 9, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 14], [1, 9, 11], [6, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 9 false = [[1, 11], [3, 14], [6, 13], [0, 6, 8], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [3, 14], [6, 13], [0, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 9 true = [[3, 14], [0, 6, 8], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[3, 14], [0, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 11 false = [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 11 true = [[3, 14], [0, 6, 8], [6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 14], [0, 6, 8], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 13 false = [[3, 14], [6, 9], [0, 6, 8], [1, 9, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[3, 14], [6, 9], [0, 6, 8], [1, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 13 true = [[3, 14], [0, 6, 8], [1, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 14], [0, 6, 8], [1, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 14 false = [[3], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] 14 true = [[0, 6, 8], [1, 9, 11], [6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 8], [1, 9, 11], [6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3789) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3789)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3789) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3789)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3789) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3789) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3789) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3789)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3789) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3789)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3789) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3789)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3787) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3789) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3789)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3792) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3792) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3792) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3792) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3792) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3792) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3790) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3792) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3792)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3793)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km3 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3793)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3793)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3793)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3795) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3793)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3793) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3793)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3795) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1546) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1546)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3795) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3203)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3795) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3516)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3795) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3724)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3795) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3795) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3797)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3799 : FcLB (evalCNF [[6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3761

theorem s_K5_p_3800 : FcLB (evalCNF [[3, 12], [9, 11], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3801 : FcLB (evalCNF [[8], [3, 12], [9, 11], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3800

theorem s_K5_p_3802 : FcLB (evalCNF [[3], [9, 11], [8, 11, 13]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3751

theorem s_K5_p_3803 : FcLB (evalCNF [[3, 12], [9, 11], [8, 11, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3802

theorem s_K5_p_3804 : FcLB (evalCNF [[3, 12], [9, 11], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3404

theorem s_K5_p_3805 : FcLB (evalCNF [[3, 12], [6, 8], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3806 : FcLB (evalCNF [[11], [3, 12], [6, 8], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3805

theorem s_K5_p_3807 : FcLB (evalCNF [[3, 12], [6, 8], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3808 : FcLB (evalCNF [[3, 12], [6, 8], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3807

theorem s_K5_p_3809 : FcLB (evalCNF [[6, 8], [8, 11], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3810 : FcLB (evalCNF [[12], [6, 8], [8, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3809

theorem s_K5_p_3811 : FcLB (evalCNF [[6, 8], [8, 11], [9, 11], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3812 : FcLB (evalCNF [[3, 12], [6, 8], [8, 11], [9, 11], [6, 9, 12]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3810 s_K5_p_3811

theorem s_K5_p_3813 : FcLB (evalCNF [[3], [9, 11], [11, 13]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1030

theorem s_K5_p_3814 : FcLB (evalCNF [[3, 12], [9, 11], [11, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3813

theorem s_K5_p_3815 : FcLB (evalCNF [[6], [3, 12], [9, 11], [11, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3814

theorem s_K5_p_3816 : FcLB (evalCNF [[3], [6, 8], [8, 11, 13]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3757

theorem s_K5_p_3817 : FcLB (evalCNF [[3, 12], [6, 8], [8, 11, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3816

theorem s_K5_p_3818 : FcLB (evalCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 3 false = [[12], [6, 8], [9, 11], [8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[12], [6, 8], [9, 11], [8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 3 true = [[6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] := rfl
  have hr0_6 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 6 false = [[8], [3, 12], [9, 11], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [3, 12], [9, 11], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 6 true = [[3, 12], [9, 11], [8, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[3, 12], [9, 11], [8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 8 false = [[6], [3, 12], [9, 11], [11, 13]] := rfl
  have hn0_8 : isNormCNF [[6], [3, 12], [9, 11], [11, 13]] = true := rfl
  have hr1_8 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 8 true = [[3, 12], [9, 11], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 12], [9, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 9 false = [[11], [3, 12], [6, 8], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[11], [3, 12], [6, 8], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 9 true = [[3, 12], [6, 8], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[3, 12], [6, 8], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 11 false = [[9], [3, 12], [6, 8], [8, 13]] := rfl
  have hn0_11 : isNormCNF [[9], [3, 12], [6, 8], [8, 13]] = true := rfl
  have hr1_11 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 11 true = [[3, 12], [6, 8], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 12], [6, 8], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 12 false = [[3], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [6, 8], [9, 11], [6, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 12 true = [[6, 8], [9, 11], [8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [9, 11], [8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 13 false = [[3, 12], [6, 8], [8, 11], [9, 11], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[3, 12], [6, 8], [8, 11], [9, 11], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[3, 12], [6, 8], [9, 11], [8, 11, 13], [6, 9, 12, 13]] 13 true = [[3, 12], [6, 8], [9, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 12], [6, 8], [9, 11]] = true := rfl
  cnf_first_gate (vs := [3, 6, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3799) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3799) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3799) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3799) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3799) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_943) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3799) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3799)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3801) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3801) (fg_km5 hn hn0_8 hr1_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3803 rfl (le_of_ble rfl) s_K5_p_3801) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3801) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3801) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3806) (fg_km5 hn hn1_9 hr1_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3803 rfl (le_of_ble rfl) s_K5_p_3801)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3801) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3801) (fg_km5 hn hn0_11 hr1_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3803 rfl (le_of_ble rfl) s_K5_p_3801) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3808)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3801) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3801) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3767)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3801) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3801) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3812) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3812)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3806) (fg_km5 hn hn1_9 hr0_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3815 rfl (le_of_ble rfl) s_K5_p_3804) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3804) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3804)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3815 rfl (le_of_ble rfl) s_K5_p_3804) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3808) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3804) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3804)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3804) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3804)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3812) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3812) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3804) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3804)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3806) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3806) (fg_km5 hn hn0_11 hr1_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3817 rfl (le_of_ble rfl) s_K5_p_3806) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3808)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3806) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3806) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3767)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3806) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3806) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3812) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3812)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km4 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3808) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3808)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3812) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3812) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3808) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3808)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3767) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3812) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3767)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3819 : FcLB (evalCNF [[3, 12], [6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3818

theorem s_K5_p_3820 : FcLB (evalCNF [[3, 12], [9, 11], [8, 11, 13], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_969

theorem s_K5_p_3821 : FcLB (evalCNF [[3, 12], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3820

theorem s_K5_p_3822 : FcLB (evalCNF [[3, 12], [9, 11], [0, 6, 8], [8, 11, 13], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3818

theorem s_K5_p_3823 : FcLB (evalCNF [[3, 12], [6, 8], [8, 11, 13], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_930

theorem s_K5_p_3824 : FcLB (evalCNF [[3, 12], [0, 6, 8], [8, 11, 13], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3823

theorem s_K5_p_3825 : FcLB (evalCNF [[6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3762

theorem s_K5_p_3826 : FcLB (evalCNF [[0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3825

theorem s_K5_p_3827 : FcLB (evalCNF [[3, 12], [6, 8], [8, 11], [1, 9, 11], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3812

theorem s_K5_p_3828 : FcLB (evalCNF [[3, 12], [8, 11], [0, 6, 8], [1, 9, 11], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3827

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3829 : FcLB (evalCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]]) 12 :=
  have hn : isNormCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 0 false = [[3, 12], [6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 0 true = [[3, 12], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[3, 12], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 1 false = [[3, 12], [9, 11], [0, 6, 8], [8, 11, 13], [6, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[3, 12], [9, 11], [0, 6, 8], [8, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 1 true = [[3, 12], [0, 6, 8], [8, 11, 13], [6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 12], [0, 6, 8], [8, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 3 false = [[12], [0, 6, 8], [1, 9, 11], [8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[12], [0, 6, 8], [1, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 3 true = [[0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 6 false = [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 6 true = [[3, 12], [1, 9, 11], [8, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[3, 12], [1, 9, 11], [8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 8 false = [[0, 6], [3, 12], [11, 13], [1, 9, 11], [6, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [3, 12], [11, 13], [1, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 8 true = [[3, 12], [1, 9, 11], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 12], [1, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 9 false = [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 9 true = [[3, 12], [0, 6, 8], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[3, 12], [0, 6, 8], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 11 false = [[1, 9], [3, 12], [8, 13], [0, 6, 8], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [3, 12], [8, 13], [0, 6, 8], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 11 true = [[3, 12], [0, 6, 8], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 12], [0, 6, 8], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 12 false = [[3], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 12 true = [[0, 6, 8], [1, 9, 11], [8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 8], [1, 9, 11], [8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 13 false = [[3, 12], [8, 11], [0, 6, 8], [1, 9, 11], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[3, 12], [8, 11], [0, 6, 8], [1, 9, 11], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] 13 true = [[3, 12], [0, 6, 8], [1, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 12], [0, 6, 8], [1, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3821) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3821) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3821) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3821) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3821) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3821) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3821) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3819) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3821) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3821)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3824) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3824)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3824) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3824)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3824) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3824)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3824) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3824) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3744)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3824) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3824)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3822) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3824) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3824)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3826)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km3 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3826)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3826)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3826)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3826)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3828) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3826) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3826)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3828) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1583)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3828) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3227)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3828) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3541)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3744)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3828) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3744)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3797) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3828) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3797)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3830 : FcLB (evalCNF [[6, 8], [9, 11], [3, 12, 14], [6, 9, 12], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_857

theorem s_K5_p_3831 : FcLB (evalCNF [[6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3830

theorem s_K5_p_3832 : FcLB (evalCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12], [8, 11, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3831

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3833 : FcLB (evalCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 14 :=
  have hn : isNormCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 0 false = [[6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 0 true = [[1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 1 false = [[9, 11], [0, 6, 8], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 11], [0, 6, 8], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 1 true = [[0, 6, 8], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 8], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 3 false = [[12, 14], [0, 6, 8], [1, 9, 11], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[12, 14], [0, 6, 8], [1, 9, 11], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 3 true = [[0, 6, 8], [1, 9, 11], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 8], [1, 9, 11], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 6 false = [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 6 true = [[1, 9, 11], [3, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 11], [3, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 8 false = [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 8 true = [[1, 9, 11], [3, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 11], [3, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 9 false = [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 9 true = [[0, 6, 8], [3, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 8], [3, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 11 false = [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 11 true = [[0, 6, 8], [3, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 8], [3, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 12 false = [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 12 true = [[0, 6, 8], [1, 9, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 8], [1, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 13 false = [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 13 true = [[0, 6, 8], [1, 9, 11], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 14 false = [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [0, 6, 8], [1, 9, 11], [8, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 14 true = [[0, 6, 8], [1, 9, 11], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 8], [1, 9, 11], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3672) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3672)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3672) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3672)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3672) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3672) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3672) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3672)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3672) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3672)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3672) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3672)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3672) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3672)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3670) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3672) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3672)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3674) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3674) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3674) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3674) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3674) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3745)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3674) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3674) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3673) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3674) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3674)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3765) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3765)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3765) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3765)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3765) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3765)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3765) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3765)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3765) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3765) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3765)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3748) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3765) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3829)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3542) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3745) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3798) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3832) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1584) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3829) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1584)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3542) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3745) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3798) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3832) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3228) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3829) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3228)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3542) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3542) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3745) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3542) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3542) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3798) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3542) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3542) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3832) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3542) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3542) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3829) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3542)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3745) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3745) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3798) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3745)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3745) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3745) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3832) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3745)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3745) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3745) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3829) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3745)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3798) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3798) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3832) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3798) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3798) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3829) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3798)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3832) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3832) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3829) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3829)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3834 : FcLB (evalCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3833

theorem s_K5_p_3835 : FcLB (evalCNF [[0, 6, 8], [1, 9, 11], [3, 12, 14], [2, 6, 9, 12, 13], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3834

theorem s_K5_p_3836 : FcLB (evalCNF [[8, 14], [9, 10], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3837 : FcLB (evalCNF [[9, 10], [8, 13, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3836

theorem s_K5_p_3838 : FcLB (evalCNF [[9, 10], [10, 12, 14], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3236

theorem s_K5_p_3839 : FcLB (evalCNF [[9, 10], [13, 14], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3840 : FcLB (evalCNF [[6], [9, 10], [13, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3839

theorem s_K5_p_3841 : FcLB (evalCNF [[6, 8], [10, 14], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3842 : FcLB (evalCNF [[6, 8], [8, 13, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3841

theorem s_K5_p_3843 : FcLB (evalCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]]) 10 :=
  have hn : isNormCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 6 false = [[8], [9, 10], [9, 12, 13], [10, 12, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 6 true = [[9, 10], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 8 false = [[6], [9, 10], [13, 14], [10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [9, 10], [13, 14], [10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 8 true = [[9, 10], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 9 false = [[10], [6, 8], [6, 12, 13], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[10], [6, 8], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 9 true = [[6, 8], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 10 false = [[9], [6, 8], [12, 14], [8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [6, 8], [12, 14], [8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 10 true = [[6, 8], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 12 false = [[6, 8], [9, 10], [10, 14], [6, 9, 13], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 8], [9, 10], [10, 14], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 12 true = [[6, 8], [9, 10], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [9, 10], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 13 false = [[6, 8], [8, 14], [9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 8], [8, 14], [9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 13 true = [[6, 8], [9, 10], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [9, 10], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 14 false = [[6, 8], [8, 13], [9, 10], [10, 12], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[6, 8], [8, 13], [9, 10], [10, 12], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 14 true = [[6, 8], [9, 10], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [9, 10], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km5 hn hn0_8 hr1_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3837 rfl (le_of_ble rfl) s_K5_p_735) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3838)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km5 hn hn1_9 hr1_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3837 rfl (le_of_ble rfl) s_K5_p_735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km5 hn hn0_10 hr1_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3837 rfl (le_of_ble rfl) s_K5_p_735) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_858)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_735) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_939)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km5 hn hn1_9 hr0_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3840 rfl (le_of_ble rfl) s_K5_p_3838) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3838) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3838)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3840 rfl (le_of_ble rfl) s_K5_p_3838) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3700) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3838) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3838)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3838) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3838)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3838) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3838)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3838) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3838)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3842 rfl (le_of_ble rfl) s_K5_p_452) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_858)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_939)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km4 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3700) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3700) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km4 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3700) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3700)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_116)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_858) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_939) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_858)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3844 : FcLB (evalCNF [[6, 8], [9, 10], [10, 12, 14], [4, 8, 13, 14], [6, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3843

theorem s_K5_p_3845 : FcLB (evalCNF [[6, 8], [9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3844

theorem s_K5_p_3846 : FcLB (evalCNF [[6, 8], [9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3845

theorem s_K5_p_3847 : FcLB (evalCNF [[6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3846

theorem s_K5_p_3848 : FcLB (evalCNF [[1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2653

theorem s_K5_p_3849 : FcLB (evalCNF [[0, 6], [1, 9, 10], [4, 13, 14], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3292

theorem s_K5_p_3850 : FcLB (evalCNF [[9, 10], [0, 6, 8], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3846

theorem s_K5_p_3851 : FcLB (evalCNF [[0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3470

theorem s_K5_p_3852 : FcLB (evalCNF [[0, 6, 8], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3851

theorem s_K5_p_3853 : FcLB (evalCNF [[1, 9], [0, 6, 8], [3, 12, 14], [4, 8, 13, 14], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3745

theorem s_K5_p_3854 : FcLB (evalCNF [[1, 9], [0, 6, 8], [3, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3853

theorem s_K5_p_3855 : FcLB (evalCNF [[6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3845

theorem s_K5_p_3856 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3855

theorem s_K5_p_3857 : FcLB (evalCNF [[6, 8], [9, 10], [10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3844

theorem s_K5_p_3858 : FcLB (evalCNF [[6, 8], [1, 9, 10], [10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3857

theorem s_K5_p_3859 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3858

theorem s_K5_p_3860 : FcLB (evalCNF [[6, 8], [9, 10], [8, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3843

theorem s_K5_p_3861 : FcLB (evalCNF [[6, 8], [9, 10], [8, 13, 14], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3860

theorem s_K5_p_3862 : FcLB (evalCNF [[6, 8], [1, 9, 10], [8, 13, 14], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3861

theorem s_K5_p_3863 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [8, 13, 14], [3, 10, 12, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3862

theorem s_K5_p_3864 : FcLB (evalCNF [[6, 8], [9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_116

theorem s_K5_p_3865 : FcLB (evalCNF [[6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3864

theorem s_K5_p_3866 : FcLB (evalCNF [[9, 10], [10, 14], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_102

theorem s_K5_p_3867 : FcLB (evalCNF [[9, 10], [10, 14], [6, 9, 13], [8, 13, 14]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1609 s_K5_p_3866

theorem s_K5_p_3868 : FcLB (evalCNF [[9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3867

theorem s_K5_p_3869 : FcLB (evalCNF [[1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3868

theorem s_K5_p_3870 : FcLB (evalCNF [[0, 6], [13, 14], [1, 9, 10], [3, 10, 14], [6, 9, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3313

theorem s_K5_p_3871 : FcLB (evalCNF [[9, 10], [0, 6, 8], [3, 10, 14], [6, 9, 13], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3864

theorem s_K5_p_3872 : FcLB (evalCNF [[0, 6, 8], [3, 10, 14], [6, 9, 13], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3709

theorem s_K5_p_3873 : FcLB (evalCNF [[1, 10], [6, 13], [0, 6, 8], [3, 10, 14], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3600

theorem s_K5_p_3874 : FcLB (evalCNF [[6, 8], [10, 14], [1, 9, 10], [6, 9, 13], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_116

theorem s_K5_p_3875 : FcLB (evalCNF [[10, 14], [0, 6, 8], [1, 9, 10], [6, 9, 13], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3874

theorem s_K5_p_3876 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [6, 9, 13], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3715

theorem s_K5_p_3877 : FcLB (evalCNF [[10], [6, 8], [6, 13], [8, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_90

theorem s_K5_p_3878 : FcLB (evalCNF [[6, 8], [8, 13], [9, 10], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3877

theorem s_K5_p_3879 : FcLB (evalCNF [[3, 10], [6, 8], [8, 13], [9, 10], [6, 9, 13]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_937 s_K5_p_3878

theorem s_K5_p_3880 : FcLB (evalCNF [[3, 10], [6, 8], [8, 13], [1, 9, 10], [6, 9, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3879

theorem s_K5_p_3881 : FcLB (evalCNF [[3, 10], [8, 13], [0, 6, 8], [1, 9, 10], [6, 9, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3880

theorem s_K5_p_3882 : FcLB (evalCNF [[6, 8], [6, 9], [8, 14], [9, 10], [3, 10, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_115

theorem s_K5_p_3883 : FcLB (evalCNF [[6, 8], [6, 9], [8, 14], [1, 9, 10], [3, 10, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3882

theorem s_K5_p_3884 : FcLB (evalCNF [[6, 9], [8, 14], [0, 6, 8], [1, 9, 10], [3, 10, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3883

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3885 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]]) 12 :=
  have hn : isNormCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 0 false = [[6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 0 true = [[1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 1 false = [[9, 10], [0, 6, 8], [3, 10, 14], [6, 9, 13], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 10], [0, 6, 8], [3, 10, 14], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 1 true = [[0, 6, 8], [3, 10, 14], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 8], [3, 10, 14], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 3 false = [[10, 14], [0, 6, 8], [1, 9, 10], [6, 9, 13], [8, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[10, 14], [0, 6, 8], [1, 9, 10], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 3 true = [[0, 6, 8], [1, 9, 10], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 8], [1, 9, 10], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 6 false = [[0, 8], [9, 13], [1, 9, 10], [3, 10, 14], [8, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [9, 13], [1, 9, 10], [3, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 6 true = [[1, 9, 10], [3, 10, 14], [8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 10], [3, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 8 false = [[0, 6], [13, 14], [1, 9, 10], [3, 10, 14], [6, 9, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [13, 14], [1, 9, 10], [3, 10, 14], [6, 9, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 8 true = [[1, 9, 10], [3, 10, 14], [6, 9, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10], [3, 10, 14], [6, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 9 false = [[1, 10], [6, 13], [0, 6, 8], [3, 10, 14], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [6, 13], [0, 6, 8], [3, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 9 true = [[0, 6, 8], [3, 10, 14], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 8], [3, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 10 false = [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 10 true = [[0, 6, 8], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 8], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 13 false = [[6, 9], [8, 14], [0, 6, 8], [1, 9, 10], [3, 10, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 9], [8, 14], [0, 6, 8], [1, 9, 10], [3, 10, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 13 true = [[0, 6, 8], [1, 9, 10], [3, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 14 false = [[3, 10], [8, 13], [0, 6, 8], [1, 9, 10], [6, 9, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 10], [8, 13], [0, 6, 8], [1, 9, 10], [6, 9, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [8, 13, 14]] 14 true = [[0, 6, 8], [1, 9, 10], [6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 8], [1, 9, 10], [6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 9, 10, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3869) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3869) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3869) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1614)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3869) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3870)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3869) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3869) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3869) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3865) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3869) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3869)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3872) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3872) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3872) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3872) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3873)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3872) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3872) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3871) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3872) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3872)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3876) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3876)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3876) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3876)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3876) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3876)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3876) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3876) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3876)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3875) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3876) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3881)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1614) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1614) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3870) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1614)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1614) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1614) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3873) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1614)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1614) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1614) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1614)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1614) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1614) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3884) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1614)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1614) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1614) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3881) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1614)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3870) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3870) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3873) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3870)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3870) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3870) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3870)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3870) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3870) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3884) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3870)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3870) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3870) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3881) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3870)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3873) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3873) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3873)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3873) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3873) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3884) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3873)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3873) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3873) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3881) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3873)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3884) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3881) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3724)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3884) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3884) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3881) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3884)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3886 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [6, 9, 13], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3885

theorem s_K5_p_3887 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [2, 6, 9, 13], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3886

theorem s_K5_p_3888 : FcLB (evalCNF [[6, 8], [9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_858

theorem s_K5_p_3889 : FcLB (evalCNF [[6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3888

theorem s_K5_p_3890 : FcLB (evalCNF [[1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3249

theorem s_K5_p_3891 : FcLB (evalCNF [[0, 8], [9, 10], [9, 12], [4, 8, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1617

theorem s_K5_p_3892 : FcLB (evalCNF [[0, 8], [9, 12], [1, 9, 10], [4, 8, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3891

theorem s_K5_p_3893 : FcLB (evalCNF [[9, 10], [0, 6, 8], [4, 8, 14], [6, 9, 12], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3888

theorem s_K5_p_3894 : FcLB (evalCNF [[6, 8], [8, 14], [10, 12, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_104

theorem s_K5_p_3895 : FcLB (evalCNF [[6, 8], [8, 14], [6, 9, 12], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3575 s_K5_p_3894

theorem s_K5_p_3896 : FcLB (evalCNF [[6, 8], [4, 8, 14], [6, 9, 12], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3895

theorem s_K5_p_3897 : FcLB (evalCNF [[0, 6, 8], [4, 8, 14], [6, 9, 12], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3896

theorem s_K5_p_3898 : FcLB (evalCNF [[9], [6, 8], [12, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1179

theorem s_K5_p_3899 : FcLB (evalCNF [[1, 9], [6, 8], [12, 14], [6, 9, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_853 s_K5_p_3254 s_K5_p_3898 s_K5_p_3256 s_K5_p_3259

theorem s_K5_p_3900 : FcLB (evalCNF [[1, 9], [6, 8], [12, 14], [4, 8, 14], [6, 9, 12]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3690 s_K5_p_3899

theorem s_K5_p_3901 : FcLB (evalCNF [[1, 9], [12, 14], [0, 6, 8], [4, 8, 14], [6, 9, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3900

theorem s_K5_p_3902 : FcLB (evalCNF [[6, 8], [8, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_858

theorem s_K5_p_3903 : FcLB (evalCNF [[8, 14], [0, 6, 8], [1, 9, 10], [6, 9, 12], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3902

theorem s_K5_p_3904 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [6, 9, 12], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3264

theorem s_K5_p_3905 : FcLB (evalCNF [[6, 8], [9, 10], [10, 12], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2727

theorem s_K5_p_3906 : FcLB (evalCNF [[4, 8], [6, 8], [9, 10], [10, 12], [6, 9, 12]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_938 s_K5_p_3905

theorem s_K5_p_3907 : FcLB (evalCNF [[4, 8], [6, 8], [10, 12], [1, 9, 10], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3906

theorem s_K5_p_3908 : FcLB (evalCNF [[4, 8], [10, 12], [0, 6, 8], [1, 9, 10], [6, 9, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3907

theorem s_K5_p_3909 : FcLB (evalCNF [[6, 8], [6, 9], [9, 10], [10, 14], [4, 8, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_115

theorem s_K5_p_3910 : FcLB (evalCNF [[6, 8], [6, 9], [10, 14], [1, 9, 10], [4, 8, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3909

theorem s_K5_p_3911 : FcLB (evalCNF [[6, 9], [10, 14], [0, 6, 8], [1, 9, 10], [4, 8, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3910

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3912 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]]) 12 :=
  have hn : isNormCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 0 false = [[6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 0 true = [[1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 1 false = [[9, 10], [0, 6, 8], [4, 8, 14], [6, 9, 12], [10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 10], [0, 6, 8], [4, 8, 14], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 1 true = [[0, 6, 8], [4, 8, 14], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 8], [4, 8, 14], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 4 false = [[8, 14], [0, 6, 8], [1, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[8, 14], [0, 6, 8], [1, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 4 true = [[0, 6, 8], [1, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 8], [1, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 6 false = [[0, 8], [9, 12], [1, 9, 10], [4, 8, 14], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [9, 12], [1, 9, 10], [4, 8, 14], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 6 true = [[1, 9, 10], [4, 8, 14], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 10], [4, 8, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 8 false = [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 8 true = [[1, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 9 false = [[1, 10], [6, 12], [0, 6, 8], [4, 8, 14], [10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [6, 12], [0, 6, 8], [4, 8, 14], [10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 9 true = [[0, 6, 8], [4, 8, 14], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 8], [4, 8, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 10 false = [[1, 9], [12, 14], [0, 6, 8], [4, 8, 14], [6, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [12, 14], [0, 6, 8], [4, 8, 14], [6, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 10 true = [[0, 6, 8], [4, 8, 14], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 8], [4, 8, 14], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 12 false = [[6, 9], [10, 14], [0, 6, 8], [1, 9, 10], [4, 8, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 9], [10, 14], [0, 6, 8], [1, 9, 10], [4, 8, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 12 true = [[0, 6, 8], [1, 9, 10], [4, 8, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 14 false = [[4, 8], [10, 12], [0, 6, 8], [1, 9, 10], [6, 9, 12]] := rfl
  have hn0_14 : isNormCNF [[4, 8], [10, 12], [0, 6, 8], [1, 9, 10], [6, 9, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [10, 12, 14]] 14 true = [[0, 6, 8], [1, 9, 10], [6, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 8], [1, 9, 10], [6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 8, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3890) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3890) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3890) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3890) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3890) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3890) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3890) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3889) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3890) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3890)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3897) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3897) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3897) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3897) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3897) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3901)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3897) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3893) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3897) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3897)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3904) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3904) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3904) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3904) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3904) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3903) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3904) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3908)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3892) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3892) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3892) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3892) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3580) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3892) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3892) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3901) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3892) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3892) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3911) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3892) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3892) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3908) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3892)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3580) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3901) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3911) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3908) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3273)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3580) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3580) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3901) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3580) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3580) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3911) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3580) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3580) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3908) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3580)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3901) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3901) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3911) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3901)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3901) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3901) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3908) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3901)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3911) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3911) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3908) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3911)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3913 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [6, 9, 12], [3, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3912

theorem s_K5_p_3914 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [2, 6, 9, 12], [3, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3913

theorem s_K5_p_3915 : FcLB (evalCNF [[6, 8], [8, 13], [9, 10], [3, 10, 12], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_939

theorem s_K5_p_3916 : FcLB (evalCNF [[6, 8], [8, 13], [3, 10, 12], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3729

theorem s_K5_p_3917 : FcLB (evalCNF [[6, 8], [8, 13], [10, 12], [1, 9, 10], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_939

theorem s_K5_p_3918 : FcLB (evalCNF [[6, 8], [8, 13], [1, 9, 10], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3730

theorem s_K5_p_3919 : FcLB (evalCNF [[9, 10], [3, 10, 12], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_738

theorem s_K5_p_3920 : FcLB (evalCNF [[1, 9, 10], [3, 10, 12], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3919

theorem s_K5_p_3921 : FcLB (evalCNF [[8], [1, 9, 10], [3, 10, 12], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3920

theorem s_K5_p_3922 : FcLB (evalCNF [[1, 9, 10], [3, 10, 12], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3385

theorem s_K5_p_3923 : FcLB (evalCNF [[8], [1, 9, 10], [3, 10, 12], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3385

theorem s_K5_p_3924 : FcLB (evalCNF [[9, 12], [1, 9, 10], [3, 10, 12]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1586

theorem s_K5_p_3925 : FcLB (evalCNF [[8], [9, 12], [1, 9, 10], [3, 10, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3924

theorem s_K5_p_3926 : FcLB (evalCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]]) 11 :=
  have hn : isNormCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 1 false = [[6, 8], [8, 13], [9, 10], [3, 10, 12], [6, 9, 12, 13]] := rfl
  have hr1_1 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 1 true = [[6, 8], [8, 13], [3, 10, 12], [6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[6, 8], [8, 13], [3, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 3 false = [[6, 8], [8, 13], [10, 12], [1, 9, 10], [6, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[6, 8], [8, 13], [10, 12], [1, 9, 10], [6, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 3 true = [[6, 8], [8, 13], [1, 9, 10], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[6, 8], [8, 13], [1, 9, 10], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 6 false = [[8], [1, 9, 10], [3, 10, 12], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [1, 9, 10], [3, 10, 12], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 6 true = [[8, 13], [1, 9, 10], [3, 10, 12]] := rfl
  have hn1_6 : isNormCNF [[8, 13], [1, 9, 10], [3, 10, 12]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 8 false = [[6], [13], [1, 9, 10], [3, 10, 12]] := rfl
  have hn0_8 : isNormCNF [[6], [13], [1, 9, 10], [3, 10, 12]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 8 true = [[1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 9 false = [[1, 10], [6, 8], [8, 13], [3, 10, 12], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [6, 8], [8, 13], [3, 10, 12], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 9 true = [[6, 8], [8, 13], [3, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [8, 13], [3, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 10 false = [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 10 true = [[6, 8], [8, 13], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [8, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 12 false = [[3, 10], [6, 8], [8, 13], [1, 9, 10], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[3, 10], [6, 8], [8, 13], [1, 9, 10], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 12 true = [[6, 8], [8, 13], [1, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [8, 13], [1, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 13 false = [[8], [1, 9, 10], [3, 10, 12], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[8], [1, 9, 10], [3, 10, 12], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [8, 13], [1, 9, 10], [3, 10, 12], [6, 9, 12, 13]] 13 true = [[6, 8], [1, 9, 10], [3, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [1, 9, 10], [3, 10, 12]] = true := rfl
  cnf_first_gate (vs := [1, 3, 6, 8, 9, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3916) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3916)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3916) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3916)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3916) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3916)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3916) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3916) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3916) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3916)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3915) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3916) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3916)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3918) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3918) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3918) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3918) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3918) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3880)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3917) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3918) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3918)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3921) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3921) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_6 hr1_6 hr0_8 hr0_6 rfl (Or.inr ⟨rfl, hn0_8, rfl⟩) (Or.inr ⟨rfl, hn1_6, rfl⟩) rfl (le_of_ble rfl) s_K5_p_3920) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3921) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3921) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3654) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3921) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3921) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3743) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3921) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3921) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3880) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3880)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3921) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3921) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3923) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_6 hr1_6 hr1_13 hr0_6 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn1_6, rfl⟩) rfl (le_of_ble rfl) s_K5_p_3925)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3654) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3654) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3922) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3743) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3743) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3922) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3880) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3880) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3922) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3923) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_8 hr0_8 hr1_13 hr1_8 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn0_8, rfl⟩) rfl (le_of_ble rfl) s_K5_p_3385) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3922) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3922)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3654) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3654) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3743) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3654) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3654) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3880) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3654) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3654) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3923) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3654)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3743) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3743) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3880) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3743) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3743) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3923) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3743)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3880) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3880) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3923) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3880)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3927 : FcLB (evalCNF [[6, 8], [1, 9, 10], [3, 10, 12], [4, 8, 13], [6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3926

theorem s_K5_p_3928 : FcLB (evalCNF [[6, 8], [1, 9, 10], [3, 10, 12], [4, 8, 13], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3927

theorem s_K5_p_3929 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12], [4, 8, 13], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3928

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3930 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]]) 16 :=
  have hn : isNormCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 0 false = [[6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 0 true = [[1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 1 false = [[9, 10], [0, 6, 8], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[9, 10], [0, 6, 8], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 1 true = [[0, 6, 8], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 8], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_2 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 2 false = [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_2 : isNormCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 2 true = [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 3 false = [[0, 6, 8], [1, 9, 10], [10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 6, 8], [1, 9, 10], [10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 3 true = [[0, 6, 8], [1, 9, 10], [4, 8, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 8], [1, 9, 10], [4, 8, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 4 false = [[0, 6, 8], [1, 9, 10], [8, 13, 14], [3, 10, 12, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 6, 8], [1, 9, 10], [8, 13, 14], [3, 10, 12, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 4 true = [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 6 false = [[0, 8], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 6 true = [[1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 8 false = [[0, 6], [1, 9, 10], [4, 13, 14], [3, 10, 12, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [1, 9, 10], [4, 13, 14], [3, 10, 12, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 8 true = [[1, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10], [3, 10, 12, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 9 false = [[1, 10], [0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 9 true = [[0, 6, 8], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 8], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 10 false = [[1, 9], [0, 6, 8], [3, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [0, 6, 8], [3, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 10 true = [[0, 6, 8], [4, 8, 13, 14], [2, 6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 8], [4, 8, 13, 14], [2, 6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 12 false = [[0, 6, 8], [1, 9, 10], [3, 10, 14], [2, 6, 9, 13], [4, 8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 6, 8], [1, 9, 10], [3, 10, 14], [2, 6, 9, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 12 true = [[0, 6, 8], [1, 9, 10], [4, 8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 8], [1, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 13 false = [[0, 6, 8], [1, 9, 10], [4, 8, 14], [2, 6, 9, 12], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 6, 8], [1, 9, 10], [4, 8, 14], [2, 6, 9, 12], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 13 true = [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 14 false = [[0, 6, 8], [1, 9, 10], [3, 10, 12], [4, 8, 13], [2, 6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12], [4, 8, 13], [2, 6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 8], [1, 9, 10], [3, 10, 12, 14], [4, 8, 13, 14], [2, 6, 9, 12, 13]] 14 true = [[0, 6, 8], [1, 9, 10], [2, 6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 8], [1, 9, 10], [2, 6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3849)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3847) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3848) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3848)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3852) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3852)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3852) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3852)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3852) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3852)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3852) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3852)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3852) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3852)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3852) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3852) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3852) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3852)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3852) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3852)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3850) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3852) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3852)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3856)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3856)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3856) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3856)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3856) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3856)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3856) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3856) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3914) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3914)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3856) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3856)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3859) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3859) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3914) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3859) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3859) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3863) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3849)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3863) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3914) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3914)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3863) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3863) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3914) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2655)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3849)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3849)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3849)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3914) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3849)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3849) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3849)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3914) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3588)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3914) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3854) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3854)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3914) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3887) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3887)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3914) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3914) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3929) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3914)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3931 : FcLB (evalCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [4, 8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_123

theorem s_K5_p_3932 : FcLB (evalCNF [[6, 8], [3, 10, 14], [6, 9, 13], [9, 10, 11], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3931

theorem s_K5_p_3933 : FcLB (evalCNF [[6, 8], [3, 10, 14], [9, 10, 11], [2, 6, 9, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3932

theorem s_K5_p_3934 : FcLB (evalCNF [[6, 8], [3, 10, 14], [1, 9, 10, 11], [2, 6, 9, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3933

theorem s_K5_p_3935 : FcLB (evalCNF [[3, 10, 14], [1, 9, 10, 11], [2, 6, 9, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2745

theorem s_K5_p_3936 : FcLB (evalCNF [[0, 6], [3, 10, 14], [1, 9, 10, 11], [2, 6, 9, 13], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3371

theorem s_K5_p_3937 : FcLB (evalCNF [[0, 6, 8], [3, 10, 14], [9, 10, 11], [2, 6, 9, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3933

theorem s_K5_p_3938 : FcLB (evalCNF [[6, 8], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3932

theorem s_K5_p_3939 : FcLB (evalCNF [[0, 6, 8], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3938

theorem s_K5_p_3940 : FcLB (evalCNF [[6, 8], [10, 14], [9, 10, 11], [2, 6, 9, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3931

theorem s_K5_p_3941 : FcLB (evalCNF [[6, 8], [10, 14], [1, 9, 10, 11], [2, 6, 9, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3940

theorem s_K5_p_3942 : FcLB (evalCNF [[10, 14], [0, 6, 8], [1, 9, 10, 11], [2, 6, 9, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3941

theorem s_K5_p_3943 : FcLB (evalCNF [[6, 8], [1, 9, 11], [6, 9, 13], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3762

theorem s_K5_p_3944 : FcLB (evalCNF [[6, 8], [1, 9, 11], [2, 6, 9, 13], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3943

theorem s_K5_p_3945 : FcLB (evalCNF [[0, 6, 8], [1, 9, 11], [2, 6, 9, 13], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3944

theorem s_K5_p_3946 : FcLB (evalCNF [[0, 6, 8], [1, 9, 11], [2, 6, 9, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3945

theorem s_K5_p_3947 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10, 11], [2, 6, 9, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3946

theorem s_K5_p_3948 : FcLB (evalCNF [[6, 8], [3, 10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_123

theorem s_K5_p_3949 : FcLB (evalCNF [[6, 8], [3, 10, 14], [9, 10, 11], [2, 6, 9, 13], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3948

theorem s_K5_p_3950 : FcLB (evalCNF [[6, 8], [3, 10, 14], [1, 9, 10, 11], [2, 6, 9, 13], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3949

theorem s_K5_p_3951 : FcLB (evalCNF [[0, 6, 8], [3, 10, 14], [1, 9, 10, 11], [2, 6, 9, 13], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3950

theorem s_K5_p_3952 : FcLB (evalCNF [[3, 14], [0, 6, 8], [1, 9, 11], [6, 9, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3798

theorem s_K5_p_3953 : FcLB (evalCNF [[3, 14], [0, 6, 8], [1, 9, 11], [2, 6, 9, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3952

theorem s_K5_p_3954 : FcLB (evalCNF [[6, 8], [6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_117

theorem s_K5_p_3955 : FcLB (evalCNF [[6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3954

theorem s_K5_p_3956 : FcLB (evalCNF [[2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1646

theorem s_K5_p_3957 : FcLB (evalCNF [[0, 6], [6, 9], [11, 14], [3, 10, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3318

theorem s_K5_p_3958 : FcLB (evalCNF [[0, 6], [11, 14], [2, 6, 9], [3, 10, 14], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3957

theorem s_K5_p_3959 : FcLB (evalCNF [[6, 9], [0, 6, 8], [3, 10, 14], [8, 11, 14], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3954

theorem s_K5_p_3960 : FcLB (evalCNF [[0, 6, 8], [3, 10, 14], [8, 11, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1652

theorem s_K5_p_3961 : FcLB (evalCNF [[2, 6], [6, 8], [10, 11], [3, 10, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3636

theorem s_K5_p_3962 : FcLB (evalCNF [[2, 6], [10, 11], [0, 6, 8], [3, 10, 14], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3961

theorem s_K5_p_3963 : FcLB (evalCNF [[6, 8], [10, 14], [2, 6, 9], [8, 11, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_117

theorem s_K5_p_3964 : FcLB (evalCNF [[10, 14], [0, 6, 8], [2, 6, 9], [8, 11, 14], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3963

theorem s_K5_p_3965 : FcLB (evalCNF [[6, 8], [6, 9], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_217

theorem s_K5_p_3966 : FcLB (evalCNF [[6, 8], [6, 9], [8, 11, 14], [9, 10, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3778 s_K5_p_3965

theorem s_K5_p_3967 : FcLB (evalCNF [[6, 8], [2, 6, 9], [8, 11, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3966

theorem s_K5_p_3968 : FcLB (evalCNF [[0, 6, 8], [2, 6, 9], [8, 11, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3967

theorem s_K5_p_3969 : FcLB (evalCNF [[6], [9, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_153

theorem s_K5_p_3970 : FcLB (evalCNF [[6, 8], [9, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3969

theorem s_K5_p_3971 : FcLB (evalCNF [[14], [6, 8], [9, 11]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3970

theorem s_K5_p_3972 : FcLB (evalCNF [[3, 14], [6, 8], [9, 11], [8, 11, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_856 s_K5_p_1659 s_K5_p_3971 s_K5_p_1662 s_K5_p_1666

theorem s_K5_p_3973 : FcLB (evalCNF [[3, 14], [6, 8], [9, 11], [2, 6, 9], [8, 11, 14]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3779 s_K5_p_3972

theorem s_K5_p_3974 : FcLB (evalCNF [[3, 14], [9, 11], [0, 6, 8], [2, 6, 9], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3973

theorem s_K5_p_3975 : FcLB (evalCNF [[6, 8], [6, 9], [8, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3976 : FcLB (evalCNF [[3, 10], [6, 8], [6, 9], [8, 11], [9, 10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_218 s_K5_p_3975

theorem s_K5_p_3977 : FcLB (evalCNF [[6], [8, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_295

theorem s_K5_p_3978 : FcLB (evalCNF [[6, 9], [8, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3977

theorem s_K5_p_3979 : FcLB (evalCNF [[10], [6, 9], [8, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3978

theorem s_K5_p_3980 : FcLB (evalCNF [[3, 10], [6, 9], [8, 11], [9, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_219 s_K5_p_1669 s_K5_p_3979 s_K5_p_1673 s_K5_p_1678

theorem s_K5_p_3981 : FcLB (evalCNF [[3, 10], [6, 9], [8, 11], [0, 6, 8], [9, 10, 11]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3976 s_K5_p_3980

theorem s_K5_p_3982 : FcLB (evalCNF [[3, 10], [8, 11], [0, 6, 8], [2, 6, 9], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3981

theorem s_K5_p_3983 : FcLB (evalCNF [[6, 8], [8, 14], [9, 10], [2, 6, 9], [3, 10, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3882

theorem s_K5_p_3984 : FcLB (evalCNF [[8, 14], [9, 10], [0, 6, 8], [2, 6, 9], [3, 10, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3983

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3985 : FcLB (evalCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]]) 12 :=
  have hn : isNormCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 0 false = [[6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 0 true = [[2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 2 false = [[6, 9], [0, 6, 8], [3, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[6, 9], [0, 6, 8], [3, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 2 true = [[0, 6, 8], [3, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 6, 8], [3, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 3 false = [[10, 14], [0, 6, 8], [2, 6, 9], [8, 11, 14], [9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[10, 14], [0, 6, 8], [2, 6, 9], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 3 true = [[0, 6, 8], [2, 6, 9], [8, 11, 14], [9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 8], [2, 6, 9], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 6 false = [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [2, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 6 true = [[3, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 8 false = [[0, 6], [11, 14], [2, 6, 9], [3, 10, 14], [9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [11, 14], [2, 6, 9], [3, 10, 14], [9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 8 true = [[2, 6, 9], [3, 10, 14], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 6, 9], [3, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 9 false = [[2, 6], [10, 11], [0, 6, 8], [3, 10, 14], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[2, 6], [10, 11], [0, 6, 8], [3, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 9 true = [[0, 6, 8], [3, 10, 14], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 8], [3, 10, 14], [8, 11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 10 false = [[3, 14], [9, 11], [0, 6, 8], [2, 6, 9], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[3, 14], [9, 11], [0, 6, 8], [2, 6, 9], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 10 true = [[0, 6, 8], [2, 6, 9], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 8], [2, 6, 9], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 11 false = [[8, 14], [9, 10], [0, 6, 8], [2, 6, 9], [3, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[8, 14], [9, 10], [0, 6, 8], [2, 6, 9], [3, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 11 true = [[0, 6, 8], [2, 6, 9], [3, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 14 false = [[3, 10], [8, 11], [0, 6, 8], [2, 6, 9], [9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[3, 10], [8, 11], [0, 6, 8], [2, 6, 9], [9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [8, 11, 14], [9, 10, 11]] 14 true = [[0, 6, 8], [2, 6, 9], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 8], [2, 6, 9], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 6, 8, 9, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3956) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3956)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3956) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3956)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3956) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3956) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3956) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3956)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3956) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3956)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3956) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3956)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3955) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3956) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3956)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3960) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3960) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3960) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3960) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3960) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3960) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3959) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3960) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3960)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3968) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3968) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3968) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3968) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3974)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3968) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3964) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3968) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3982)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3958) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3962) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3974) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3984) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1686) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3982) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1686)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3958) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3958) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3962) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3958) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3958) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3974) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3958) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3958) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3984) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3958) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3958) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3982) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3958)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3962) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3962) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3974) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3962) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3962) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3984) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3962) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3962) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3982) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3962)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3974) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3974) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3984) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3974)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3974) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3974) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3982) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3974)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3984) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3984) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3982) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3984)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3986 : FcLB (evalCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [9, 10, 11], [4, 8, 11, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3985

theorem s_K5_p_3987 : FcLB (evalCNF [[0, 6, 8], [2, 6, 9], [3, 10, 14], [1, 9, 10, 11], [4, 8, 11, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3986

theorem s_K5_p_3988 : FcLB (evalCNF [[6, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]]) 8 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3761 s_K5_p_98

theorem s_K5_p_3989 : FcLB (evalCNF [[6, 8], [6, 9, 13], [9, 10, 11], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3988

theorem s_K5_p_3990 : FcLB (evalCNF [[3, 10], [6, 8], [6, 9, 13], [9, 10, 11], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3989

theorem s_K5_p_3991 : FcLB (evalCNF [[3, 10], [6, 8], [9, 10, 11], [2, 6, 9, 13], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3990

theorem s_K5_p_3992 : FcLB (evalCNF [[3, 10], [2, 9, 13], [4, 11, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3328

theorem s_K5_p_3993 : FcLB (evalCNF [[3, 10], [2, 9, 13], [9, 10, 11], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3992

theorem s_K5_p_3994 : FcLB (evalCNF [[3, 10], [9, 10, 11], [2, 6, 9, 13], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3993

theorem s_K5_p_3995 : FcLB (evalCNF [[0, 8], [3, 10], [2, 9, 13], [9, 10, 11], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1718

theorem s_K5_p_3996 : FcLB (evalCNF [[0, 6], [3, 10], [4, 11, 13], [9, 10, 11], [2, 6, 9, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3369

theorem s_K5_p_3997 : FcLB (evalCNF [[3, 10], [0, 6, 8], [6, 9, 13], [9, 10, 11], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3990

theorem s_K5_p_3998 : FcLB (evalCNF [[0, 6, 8], [2, 6, 13], [4, 8, 11, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3556

theorem s_K5_p_3999 : FcLB (evalCNF [[0, 6, 8], [2, 6, 9, 13], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3998

end FcKernel.Certs
