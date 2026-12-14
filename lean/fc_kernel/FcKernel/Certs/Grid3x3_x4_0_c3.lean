import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_x4_0_c0
import FcKernel.Certs.Grid3x3_x4_0_c1
import FcKernel.Certs.Grid3x3_x4_0_c2

namespace FcKernel.Certs

theorem s_Grid3x3_x4_0_750 : FcLB (evalCNF [[8, 9], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_749

theorem s_Grid3x3_x4_0_751 : FcLB (evalCNF [[13, 15], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_752 : FcLB (evalCNF [[9], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_751

theorem s_Grid3x3_x4_0_753 : FcLB (evalCNF [[9, 13], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_754 : FcLB (evalCNF [[8, 9], [9, 13], [13, 15], [15, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_752 s_Grid3x3_x4_0_753

theorem s_Grid3x3_x4_0_755 : FcLB (evalCNF [[8, 9], [13, 15], [15, 17], [17, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_754

theorem s_Grid3x3_x4_0_756 : FcLB (evalCNF [[8, 9], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_755

theorem s_Grid3x3_x4_0_757 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_742

theorem s_Grid3x3_x4_0_758 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_759 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_760 : FcLB (evalCNF [[14, 18], [16, 18], [13, 15, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_759

theorem s_Grid3x3_x4_0_761 : FcLB (evalCNF [[14, 18], [16, 18], [9, 13, 14], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_758 s_Grid3x3_x4_0_760

theorem s_Grid3x3_x4_0_762 : FcLB (evalCNF [[8, 9], [14, 18], [16, 18], [9, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_761

theorem s_Grid3x3_x4_0_763 : FcLB (evalCNF [[17], [8, 9], [14, 18], [16, 18], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_762

theorem s_Grid3x3_x4_0_764 : FcLB (evalCNF [[8, 9], [9, 13], [13, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_765 : FcLB (evalCNF [[17], [8, 9], [9, 13], [13, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_764

theorem s_Grid3x3_x4_0_766 : FcLB (evalCNF [[8, 9], [9, 13], [13, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_767 : FcLB (evalCNF [[8, 9], [9, 13], [13, 15], [15, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_765 s_Grid3x3_x4_0_766

theorem s_Grid3x3_x4_0_768 : FcLB (evalCNF [[8, 9], [9, 13], [15, 17], [17, 19], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_767

theorem s_Grid3x3_x4_0_769 : FcLB (evalCNF [[18], [8, 9], [9, 13], [15, 17], [17, 19], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_768

theorem s_Grid3x3_x4_0_770 : FcLB (evalCNF [[17], [8, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_718

theorem s_Grid3x3_x4_0_771 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_772 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_773 : FcLB (evalCNF [[13, 15], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_774 : FcLB (evalCNF [[17, 19], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_775 : FcLB (evalCNF [[15], [17, 19], [18, 19]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_774

theorem s_Grid3x3_x4_0_776 : FcLB (evalCNF [[14], [15], [17, 19], [18, 19]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_775

theorem s_Grid3x3_x4_0_777 : FcLB (evalCNF [[14, 18], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_778 : FcLB (evalCNF [[13], [14, 18], [18, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_777

theorem s_Grid3x3_x4_0_779 : FcLB (evalCNF [[13], [17], [14, 18], [18, 19]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_778

theorem s_Grid3x3_x4_0_780 : FcLB (evalCNF [[13, 14], [13, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_781 : FcLB (evalCNF [[18], [13, 14], [13, 15]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_780

theorem s_Grid3x3_x4_0_782 : FcLB (evalCNF [[17], [18], [13, 14], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_781

theorem s_Grid3x3_x4_0_783 : FcLB (evalCNF [[13, 14], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_784 : FcLB (evalCNF [[15], [13, 14], [14, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_783

theorem s_Grid3x3_x4_0_785 : FcLB (evalCNF [[15], [19], [13, 14], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_784

theorem s_Grid3x3_x4_0_786 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  have hn : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 false = [[14], [15], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [15], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 true = [[14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 false = [[13], [18], [15, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [15, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 true = [[13, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[13, 15], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 false = [[13], [17], [14, 18], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[13], [17], [14, 18], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 true = [[13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_15 : isNormCNF [[13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[13, 14], [13, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [13, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [13, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [13, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[13, 14], [13, 15], [15, 17], [17, 19]] := rfl
  have hr0_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [13, 14], [13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [13, 14], [13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[13, 14], [13, 15], [14, 18], [15, 17]] := rfl
  have hn1_19 : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17]] = true := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_776 rfl (le_of_ble rfl) s_Grid3x3_x4_0_528) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_773) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_528) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_528)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_779 rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_528) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_776 rfl (le_of_ble rfl) s_Grid3x3_x4_0_528) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_771) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_528) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_528)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_740 rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_528) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_776 rfl (le_of_ble rfl) s_Grid3x3_x4_0_528) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_772) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_528) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_528)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_779 rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_773) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_785 rfl (le_of_ble rfl) s_Grid3x3_x4_0_771) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_771) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_773) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_771)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_740 rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_773) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_782 rfl (le_of_ble rfl) s_Grid3x3_x4_0_772) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_772) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_773) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_772)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_779 rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_771) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_740 rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_779 rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_772) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_740 rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_771) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_785 rfl (le_of_ble rfl) s_Grid3x3_x4_0_771) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_772) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_771) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_771)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_740 rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_772) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_787 : FcLB (evalCNF [[13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_786

theorem s_Grid3x3_x4_0_788 : FcLB (evalCNF [[8, 9], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_787

theorem s_Grid3x3_x4_0_789 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_748

theorem s_Grid3x3_x4_0_790 : FcLB (evalCNF [[9], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_789

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_x4_0_791 : FcLB (evalCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 12 :=
  have hn : isNormCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 8 false = [[9], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[9], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 8 true = [[14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[8], [13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hr1_9 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[8, 9], [9, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[8, 9], [9, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[8, 9], [14, 18], [15, 17], [17, 19], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [14, 18], [15, 17], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[18], [8, 9], [9, 13], [15, 17], [17, 19], [13, 15, 16]] := rfl
  have hn0_14 : isNormCNF [[18], [8, 9], [9, 13], [15, 17], [17, 19], [13, 15, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[8, 9], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[17], [8, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[17], [8, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[8, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[8, 9], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 17 false = [[15], [19], [8, 9], [14, 18], [9, 13, 14]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [8, 9], [14, 18], [9, 13, 14]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 17 true = [[8, 9], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[14], [8, 9], [15, 17], [16, 19], [17, 19], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [8, 9], [15, 17], [16, 19], [17, 19], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[8, 9], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[17], [8, 9], [14, 18], [16, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [8, 9], [14, 18], [16, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[8, 9], [14, 18], [15, 17], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[8, 9], [14, 18], [15, 17], [9, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_Grid3x3_x4_0_757)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn1_19 hr0_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_790) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757) (fg_km1_d2 hn hn1_19 hr1_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_757)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_769) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_750)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_770) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_788) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km3 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km3 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_756)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_743) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn1_9 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_769) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_750)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_770) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_788) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km3 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km3 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_756)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_770) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_770) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_788) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_769) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_788) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_750)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_769) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_719) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_750) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_769) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_769) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_750) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_750)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_770) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_770) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_770) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_770) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_770) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_770) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_16 rfl (le_of_ble rfl) s_Grid3x3_x4_0_788) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_719) (fg_km4 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_719) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_788) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_788) (fg_km3 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_788) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_756)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_719) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_756) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_719) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_719)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_763) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_700)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_792 : FcLB (evalCNF [[8, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_791

theorem s_Grid3x3_x4_0_793 : FcLB (evalCNF [[8, 9], [14, 18], [15, 17], [17, 19], [8, 10, 11], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 15 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_686 s_Grid3x3_x4_0_792

theorem s_Grid3x3_x4_0_794 : FcLB (evalCNF [[8, 9], [15, 17], [17, 19], [5, 14, 18], [8, 10, 11], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 16 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_793

theorem s_Grid3x3_x4_0_795 : FcLB (evalCNF [[14, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_796 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_797 : FcLB (evalCNF [[14, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_351

theorem s_Grid3x3_x4_0_798 : FcLB (evalCNF [[16], [14, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_797

theorem s_Grid3x3_x4_0_799 : FcLB (evalCNF [[18], [13, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_714

theorem s_Grid3x3_x4_0_800 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_799

theorem s_Grid3x3_x4_0_801 : FcLB (evalCNF [[19], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_800

theorem s_Grid3x3_x4_0_802 : FcLB (evalCNF [[16], [19], [14, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_345

theorem s_Grid3x3_x4_0_803 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_795 s_Grid3x3_x4_0_796 s_Grid3x3_x4_0_798 s_Grid3x3_x4_0_801 s_Grid3x3_x4_0_802

theorem s_Grid3x3_x4_0_804 : FcLB (evalCNF [[14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_803

theorem s_Grid3x3_x4_0_805 : FcLB (evalCNF [[8, 11], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_804

theorem s_Grid3x3_x4_0_806 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_807 : FcLB (evalCNF [[19], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_806

theorem s_Grid3x3_x4_0_808 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_809 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_807 s_Grid3x3_x4_0_808

theorem s_Grid3x3_x4_0_810 : FcLB (evalCNF [[13, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_811 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_812 : FcLB (evalCNF [[13, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_274

theorem s_Grid3x3_x4_0_813 : FcLB (evalCNF [[18], [13, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_812

theorem s_Grid3x3_x4_0_814 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_279

theorem s_Grid3x3_x4_0_815 : FcLB (evalCNF [[19], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_814

theorem s_Grid3x3_x4_0_816 : FcLB (evalCNF [[19], [13, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_692

theorem s_Grid3x3_x4_0_817 : FcLB (evalCNF [[18], [19], [13, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_816

theorem s_Grid3x3_x4_0_818 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_810 s_Grid3x3_x4_0_811 s_Grid3x3_x4_0_813 s_Grid3x3_x4_0_815 s_Grid3x3_x4_0_817

theorem s_Grid3x3_x4_0_819 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_809 s_Grid3x3_x4_0_818

theorem s_Grid3x3_x4_0_820 : FcLB (evalCNF [[14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_819

theorem s_Grid3x3_x4_0_821 : FcLB (evalCNF [[8, 9], [8, 11], [14, 18], [16, 18], [9, 13, 14], [11, 13, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_134

theorem s_Grid3x3_x4_0_822 : FcLB (evalCNF [[17], [8, 9], [8, 11], [14, 18], [16, 18], [9, 13, 14], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_821

theorem s_Grid3x3_x4_0_823 : FcLB (evalCNF [[8, 9], [14, 18], [17, 19], [18, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_388

theorem s_Grid3x3_x4_0_824 : FcLB (evalCNF [[8, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_823

theorem s_Grid3x3_x4_0_825 : FcLB (evalCNF [[8, 9], [8, 11], [9, 13], [11, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_826 : FcLB (evalCNF [[8, 9], [8, 11], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_827 : FcLB (evalCNF [[8, 9], [8, 11], [11, 13, 16]]) 5 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_826

theorem s_Grid3x3_x4_0_828 : FcLB (evalCNF [[8, 9], [8, 11], [9, 13, 14], [11, 13, 16]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_825 s_Grid3x3_x4_0_827

theorem s_Grid3x3_x4_0_829 : FcLB (evalCNF [[17], [8, 9], [8, 11], [9, 13, 14], [11, 13, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_828

theorem s_Grid3x3_x4_0_830 : FcLB (evalCNF [[8, 9], [8, 11], [17, 19], [9, 13, 14], [11, 13, 16]]) 9 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_829

theorem s_Grid3x3_x4_0_831 : FcLB (evalCNF [[8, 9], [8, 11], [11, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_563

theorem s_Grid3x3_x4_0_832 : FcLB (evalCNF [[8, 9], [8, 11], [17, 19], [11, 13, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_831

theorem s_Grid3x3_x4_0_833 : FcLB (evalCNF [[8, 9], [8, 11], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_834 : FcLB (evalCNF [[14], [8, 9], [8, 11], [11, 13]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_833

theorem s_Grid3x3_x4_0_835 : FcLB (evalCNF [[8, 9], [8, 11], [11, 13], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_836 : FcLB (evalCNF [[8, 9], [8, 11], [11, 13], [14, 18], [9, 13, 14]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_834 s_Grid3x3_x4_0_835

theorem s_Grid3x3_x4_0_837 : FcLB (evalCNF [[19], [8, 9], [8, 11], [11, 13], [14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_836

theorem s_Grid3x3_x4_0_838 : FcLB (evalCNF [[8, 9], [8, 11], [11, 13], [14, 18], [18, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_836

theorem s_Grid3x3_x4_0_839 : FcLB (evalCNF [[8, 9], [8, 11], [11, 13], [14, 18], [17, 19], [18, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_837 s_Grid3x3_x4_0_838

theorem s_Grid3x3_x4_0_840 : FcLB (evalCNF [[8, 9], [8, 11], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_821

theorem s_Grid3x3_x4_0_841 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [11, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_842 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_843 : FcLB (evalCNF [[13, 14], [14, 18], [11, 13, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_842

theorem s_Grid3x3_x4_0_844 : FcLB (evalCNF [[13, 14], [14, 18], [11, 13, 16], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_841 s_Grid3x3_x4_0_843

theorem s_Grid3x3_x4_0_845 : FcLB (evalCNF [[13, 14], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_844

theorem s_Grid3x3_x4_0_846 : FcLB (evalCNF [[8], [13, 14], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_845

theorem s_Grid3x3_x4_0_847 : FcLB (evalCNF [[8, 9], [8, 11], [16, 19], [17, 19], [11, 13, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_552

theorem s_Grid3x3_x4_0_848 : FcLB (evalCNF [[14], [8, 9], [8, 11], [16, 19], [17, 19], [11, 13, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_847

theorem s_Grid3x3_x4_0_849 : FcLB (evalCNF [[8], [13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_819

theorem s_Grid3x3_x4_0_850 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 8 false = [[9], [11], [14, 18], [16, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [11], [14, 18], [16, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 8 true = [[9, 14], [11, 16], [14, 18], [16, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 14], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 9 false = [[8], [14], [11, 16], [16, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [11, 16], [16, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 9 true = [[8, 11], [11, 16], [14, 18], [16, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 11], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 11 false = [[8], [16], [9, 14], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[8], [16], [9, 14], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 11 true = [[8, 9], [9, 14], [14, 18], [16, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [9, 14], [14, 18], [16, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 14 false = [[9], [18], [8, 11], [11, 16]] := rfl
  have hn0_14 : isNormCNF [[9], [18], [8, 11], [11, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 14 true = [[8, 9], [8, 11], [11, 16], [16, 18]] := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 16 false = [[11], [18], [8, 9], [9, 14]] := rfl
  have hn0_16 : isNormCNF [[11], [18], [8, 9], [9, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 16 true = [[8, 9], [8, 11], [9, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [8, 11], [9, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 18 false = [[14], [16], [8, 9], [8, 11]] := rfl
  have hn0_18 : isNormCNF [[14], [16], [8, 9], [8, 11]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 18 true = [[8, 9], [8, 11], [9, 14], [11, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_17 rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_325 rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_133 rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_328 rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_17 rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_325 rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_133 rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_328 rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_20 rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_133 rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_325 rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_325 rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_133 rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_133 rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_328 rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_851 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_850

theorem s_Grid3x3_x4_0_852 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_851

theorem s_Grid3x3_x4_0_853 : FcLB (evalCNF [[8, 9], [8, 11], [14, 18], [9, 13, 14], [11, 13, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_828

theorem s_Grid3x3_x4_0_854 : FcLB (evalCNF [[19], [8, 9], [8, 11], [14, 18], [9, 13, 14], [11, 13, 16]]) 9 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_853

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_x4_0_855 : FcLB (evalCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 12 :=
  have hn : isNormCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 8 false = [[9], [11], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[9], [11], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 8 true = [[14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 9 false = [[8], [13, 14], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[8], [13, 14], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 9 true = [[8, 11], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[8, 11], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 11 false = [[8], [13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[8], [13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 11 true = [[8, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 13 false = [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 13 true = [[8, 9], [8, 11], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 11], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 14 false = [[18], [8, 9], [8, 11], [9, 13], [17, 19], [11, 13, 16]] := rfl
  have hn0_14 : isNormCNF [[18], [8, 9], [8, 11], [9, 13], [17, 19], [11, 13, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 14 true = [[8, 9], [8, 11], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 11], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 16 false = [[8, 9], [8, 11], [11, 13], [14, 18], [17, 19], [18, 19], [9, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [8, 11], [11, 13], [14, 18], [17, 19], [18, 19], [9, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 16 true = [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 17 false = [[19], [8, 9], [8, 11], [14, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [8, 9], [8, 11], [14, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 17 true = [[8, 9], [8, 11], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 11], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 18 false = [[14], [8, 9], [8, 11], [16, 19], [17, 19], [11, 13, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [8, 9], [8, 11], [16, 19], [17, 19], [11, 13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 18 true = [[8, 9], [8, 11], [17, 19], [9, 13, 14], [11, 13, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 11], [17, 19], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr0_19 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 19 false = [[17], [8, 9], [8, 11], [14, 18], [16, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hr1_19 : restrictCNF [[8, 9], [8, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 19 true = [[8, 9], [8, 11], [14, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn1_19 : isNormCNF [[8, 9], [8, 11], [14, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 13, 14, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_849) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_824) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_849) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_824)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_x4_0_852) (fg_km3 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_832) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km4 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_848) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_830) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km4 hn hn0_8 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km2_d2 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d2 hn hn1_19 hr1_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_846) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_805)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_849) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_849) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_824) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_824)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_849) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_849) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_824) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_824)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_849) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_824)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_849) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_849) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_824) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_824)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_849) (fg_km2_d2 hn hn1_11 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_824)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_852) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_852) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_852) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_832)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_852) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_852) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_852) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_848) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_852) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km4 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km4 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_832)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_848) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_830) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_848) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km4 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_832)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_848) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_839) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km4 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_854) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km4 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d1 hn hr1_17 rfl (le_of_ble rfl) s_Grid3x3_x4_0_840)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_848) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_822) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_830)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_856 : FcLB (evalCNF [[8, 9], [8, 11], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_855

theorem s_Grid3x3_x4_0_857 : FcLB (evalCNF [[5, 14], [13, 16], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_858 : FcLB (evalCNF [[5, 14], [8, 9], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_859 : FcLB (evalCNF [[14], [13, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_714

theorem s_Grid3x3_x4_0_860 : FcLB (evalCNF [[5, 14], [13, 16]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_859

theorem s_Grid3x3_x4_0_861 : FcLB (evalCNF [[9], [5, 14], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_860

theorem s_Grid3x3_x4_0_862 : FcLB (evalCNF [[14], [8, 9]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_96

theorem s_Grid3x3_x4_0_863 : FcLB (evalCNF [[5, 14], [8, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_862

theorem s_Grid3x3_x4_0_864 : FcLB (evalCNF [[13], [5, 14], [8, 9]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_863

theorem s_Grid3x3_x4_0_865 : FcLB (evalCNF [[5, 14]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_277

theorem s_Grid3x3_x4_0_866 : FcLB (evalCNF [[13], [5, 14]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_865

theorem s_Grid3x3_x4_0_867 : FcLB (evalCNF [[9], [13], [5, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_866

theorem s_Grid3x3_x4_0_868 : FcLB (evalCNF [[5, 14], [8, 9], [13, 16], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_857 s_Grid3x3_x4_0_858 s_Grid3x3_x4_0_861 s_Grid3x3_x4_0_864 s_Grid3x3_x4_0_867

theorem s_Grid3x3_x4_0_869 : FcLB (evalCNF [[19], [5, 14], [8, 9], [13, 16], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_868

theorem s_Grid3x3_x4_0_870 : FcLB (evalCNF [[5, 14], [8, 9], [13, 16], [16, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_868

theorem s_Grid3x3_x4_0_871 : FcLB (evalCNF [[5, 14], [8, 9], [13, 16], [16, 19], [17, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_869 s_Grid3x3_x4_0_870

theorem s_Grid3x3_x4_0_872 : FcLB (evalCNF [[5, 14], [8, 9], [16, 19], [17, 19], [9, 13, 14], [11, 13, 16]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_871

theorem s_Grid3x3_x4_0_873 : FcLB (evalCNF [[8, 9], [14, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_874 : FcLB (evalCNF [[8, 9], [11, 13], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_875 : FcLB (evalCNF [[8, 9], [14, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_696

theorem s_Grid3x3_x4_0_876 : FcLB (evalCNF [[13], [8, 9], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_875

theorem s_Grid3x3_x4_0_877 : FcLB (evalCNF [[11, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_103

theorem s_Grid3x3_x4_0_878 : FcLB (evalCNF [[9], [11, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_877

theorem s_Grid3x3_x4_0_879 : FcLB (evalCNF [[8, 9], [11, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_878

theorem s_Grid3x3_x4_0_880 : FcLB (evalCNF [[14], [8, 9], [11, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_879

theorem s_Grid3x3_x4_0_881 : FcLB (evalCNF [[13], [14], [8, 9]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_689

theorem s_Grid3x3_x4_0_882 : FcLB (evalCNF [[8, 9], [11, 13], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_873 s_Grid3x3_x4_0_874 s_Grid3x3_x4_0_876 s_Grid3x3_x4_0_880 s_Grid3x3_x4_0_881

theorem s_Grid3x3_x4_0_883 : FcLB (evalCNF [[19], [8, 9], [11, 13], [14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_882

theorem s_Grid3x3_x4_0_884 : FcLB (evalCNF [[8, 9], [11, 13], [14, 18], [18, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_882

theorem s_Grid3x3_x4_0_885 : FcLB (evalCNF [[8, 9], [11, 13], [14, 18], [17, 19], [18, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_883 s_Grid3x3_x4_0_884

theorem s_Grid3x3_x4_0_886 : FcLB (evalCNF [[8, 9], [11, 13], [17, 19], [18, 19], [5, 14, 18], [9, 13, 14]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_885

theorem s_Grid3x3_x4_0_887 : FcLB (evalCNF [[11, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_888 : FcLB (evalCNF [[19], [11, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_143

theorem s_Grid3x3_x4_0_889 : FcLB (evalCNF [[11, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_888

theorem s_Grid3x3_x4_0_890 : FcLB (evalCNF [[18], [11, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_889

theorem s_Grid3x3_x4_0_891 : FcLB (evalCNF [[11, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_343 s_Grid3x3_x4_0_887 s_Grid3x3_x4_0_347 s_Grid3x3_x4_0_890 s_Grid3x3_x4_0_352

theorem s_Grid3x3_x4_0_892 : FcLB (evalCNF [[9], [11, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_891

theorem s_Grid3x3_x4_0_893 : FcLB (evalCNF [[9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_891

theorem s_Grid3x3_x4_0_894 : FcLB (evalCNF [[8, 9], [9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_892 s_Grid3x3_x4_0_893

theorem s_Grid3x3_x4_0_895 : FcLB (evalCNF [[8, 9], [9, 14], [11, 16], [17, 19], [5, 14, 18], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_894

theorem s_Grid3x3_x4_0_896 : FcLB (evalCNF [[13, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_897 : FcLB (evalCNF [[5, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_898 : FcLB (evalCNF [[13, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_816

theorem s_Grid3x3_x4_0_899 : FcLB (evalCNF [[18], [13, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_898

theorem s_Grid3x3_x4_0_900 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_Grid3x3_x4_0_901 : FcLB (evalCNF [[5, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_900

theorem s_Grid3x3_x4_0_902 : FcLB (evalCNF [[19], [5, 18]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_901

theorem s_Grid3x3_x4_0_903 : FcLB (evalCNF [[5, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_902

theorem s_Grid3x3_x4_0_904 : FcLB (evalCNF [[16], [5, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_903

theorem s_Grid3x3_x4_0_905 : FcLB (evalCNF [[16], [18], [17, 19]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_274

theorem s_Grid3x3_x4_0_906 : FcLB (evalCNF [[5, 18], [13, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_896 s_Grid3x3_x4_0_897 s_Grid3x3_x4_0_899 s_Grid3x3_x4_0_904 s_Grid3x3_x4_0_905

theorem s_Grid3x3_x4_0_907 : FcLB (evalCNF [[9], [5, 18], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_906

theorem s_Grid3x3_x4_0_908 : FcLB (evalCNF [[5, 18], [9, 13], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_906

theorem s_Grid3x3_x4_0_909 : FcLB (evalCNF [[5, 18], [8, 9], [9, 13], [13, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_907 s_Grid3x3_x4_0_908

theorem s_Grid3x3_x4_0_910 : FcLB (evalCNF [[5, 18], [8, 9], [9, 13], [17, 19], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_909

theorem s_Grid3x3_x4_0_911 : FcLB (evalCNF [[11, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_282

theorem s_Grid3x3_x4_0_912 : FcLB (evalCNF [[18], [11, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_911

theorem s_Grid3x3_x4_0_913 : FcLB (evalCNF [[5, 18], [11, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_887 s_Grid3x3_x4_0_897 s_Grid3x3_x4_0_912 s_Grid3x3_x4_0_904 s_Grid3x3_x4_0_905

theorem s_Grid3x3_x4_0_914 : FcLB (evalCNF [[11, 16], [17, 19], [5, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_913

theorem s_Grid3x3_x4_0_915 : FcLB (evalCNF [[17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_914

theorem s_Grid3x3_x4_0_916 : FcLB (evalCNF [[13, 14], [16, 18], [11, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_917 : FcLB (evalCNF [[13, 14], [16, 18], [5, 14, 18], [11, 13, 16]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_841 s_Grid3x3_x4_0_916

theorem s_Grid3x3_x4_0_918 : FcLB (evalCNF [[13, 14], [5, 14, 18], [11, 13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_917

theorem s_Grid3x3_x4_0_919 : FcLB (evalCNF [[13, 14], [17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_918

theorem s_Grid3x3_x4_0_920 : FcLB (evalCNF [[8], [13, 14], [17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_919

theorem s_Grid3x3_x4_0_921 : FcLB (evalCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_745

theorem s_Grid3x3_x4_0_922 : FcLB (evalCNF [[19], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_842

theorem s_Grid3x3_x4_0_923 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_924 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_922 s_Grid3x3_x4_0_923

theorem s_Grid3x3_x4_0_925 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_924 s_Grid3x3_x4_0_803

theorem s_Grid3x3_x4_0_926 : FcLB (evalCNF [[13, 16], [17, 19], [5, 14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_925

theorem s_Grid3x3_x4_0_927 : FcLB (evalCNF [[17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_926

theorem s_Grid3x3_x4_0_928 : FcLB (evalCNF [[13, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_929 : FcLB (evalCNF [[9], [13, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_928

theorem s_Grid3x3_x4_0_930 : FcLB (evalCNF [[9, 13], [13, 16], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_931 : FcLB (evalCNF [[8, 9], [9, 13], [13, 16], [16, 19], [17, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_929 s_Grid3x3_x4_0_930

theorem s_Grid3x3_x4_0_932 : FcLB (evalCNF [[8, 9], [13, 16], [16, 19], [17, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_931

theorem s_Grid3x3_x4_0_933 : FcLB (evalCNF [[8, 9], [13, 16], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_932

theorem s_Grid3x3_x4_0_934 : FcLB (evalCNF [[8, 9], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_933

theorem s_Grid3x3_x4_0_935 : FcLB (evalCNF [[9], [13, 16], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_759

theorem s_Grid3x3_x4_0_936 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_937 : FcLB (evalCNF [[8, 9], [13, 16], [14, 18], [16, 18], [9, 13, 14]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_935 s_Grid3x3_x4_0_936

theorem s_Grid3x3_x4_0_938 : FcLB (evalCNF [[8, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_937 s_Grid3x3_x4_0_698

theorem s_Grid3x3_x4_0_939 : FcLB (evalCNF [[8, 9], [13, 16], [5, 14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_938

theorem s_Grid3x3_x4_0_940 : FcLB (evalCNF [[8, 9], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_939

theorem s_Grid3x3_x4_0_941 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [11, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_942 : FcLB (evalCNF [[13, 14], [16, 18], [11, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_943 : FcLB (evalCNF [[13, 14], [16, 18], [5, 14, 18], [11, 13, 16]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_941 s_Grid3x3_x4_0_942

theorem s_Grid3x3_x4_0_944 : FcLB (evalCNF [[16, 18], [5, 14, 18], [9, 13, 14], [11, 13, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_943

theorem s_Grid3x3_x4_0_945 : FcLB (evalCNF [[8, 9], [16, 18], [5, 14, 18], [9, 13, 14], [11, 13, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_944

theorem s_Grid3x3_x4_0_946 : FcLB (evalCNF [[17], [8, 9], [16, 18], [5, 14, 18], [9, 13, 14], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_945

theorem s_Grid3x3_x4_0_947 : FcLB (evalCNF [[8, 9], [13, 16], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_948 : FcLB (evalCNF [[5, 14], [8, 9], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_949 : FcLB (evalCNF [[8, 9], [13, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_715

theorem s_Grid3x3_x4_0_950 : FcLB (evalCNF [[14], [8, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_949

theorem s_Grid3x3_x4_0_951 : FcLB (evalCNF [[5, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_900

theorem s_Grid3x3_x4_0_952 : FcLB (evalCNF [[9], [5, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_951

theorem s_Grid3x3_x4_0_953 : FcLB (evalCNF [[5, 14], [8, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_952

theorem s_Grid3x3_x4_0_954 : FcLB (evalCNF [[13], [5, 14], [8, 9]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_953

theorem s_Grid3x3_x4_0_955 : FcLB (evalCNF [[13], [14], [8, 9]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_707

theorem s_Grid3x3_x4_0_956 : FcLB (evalCNF [[5, 14], [8, 9], [13, 16], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_947 s_Grid3x3_x4_0_948 s_Grid3x3_x4_0_950 s_Grid3x3_x4_0_954 s_Grid3x3_x4_0_955

theorem s_Grid3x3_x4_0_957 : FcLB (evalCNF [[8, 9], [13, 16], [5, 14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_956

theorem s_Grid3x3_x4_0_958 : FcLB (evalCNF [[8, 9], [5, 14, 18], [9, 13, 14], [11, 13, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_957

theorem s_Grid3x3_x4_0_959 : FcLB (evalCNF [[19], [8, 9], [5, 14, 18], [9, 13, 14], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_958

theorem s_Grid3x3_x4_0_960 : FcLB (evalCNF [[19], [13, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_714

theorem s_Grid3x3_x4_0_961 : FcLB (evalCNF [[13, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_960

theorem s_Grid3x3_x4_0_962 : FcLB (evalCNF [[18], [13, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_961

theorem s_Grid3x3_x4_0_963 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_343 s_Grid3x3_x4_0_896 s_Grid3x3_x4_0_347 s_Grid3x3_x4_0_962 s_Grid3x3_x4_0_352

theorem s_Grid3x3_x4_0_964 : FcLB (evalCNF [[14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_963

theorem s_Grid3x3_x4_0_965 : FcLB (evalCNF [[17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_964

theorem s_Grid3x3_x4_0_966 : FcLB (evalCNF [[9], [17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_965

theorem s_Grid3x3_x4_0_967 : FcLB (evalCNF [[8, 9], [13, 16], [17, 19], [5, 14, 18], [9, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_939

theorem s_Grid3x3_x4_0_968 : FcLB (evalCNF [[8, 9], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_820

theorem s_Grid3x3_x4_0_969 : FcLB (evalCNF [[8, 9], [14, 18], [9, 13, 14], [11, 13, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_882

theorem s_Grid3x3_x4_0_970 : FcLB (evalCNF [[8, 9], [5, 14, 18], [9, 13, 14], [11, 13, 16]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_969

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_x4_0_971 : FcLB (evalCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_5 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 5 false = [[8, 9], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_5 : isNormCNF [[8, 9], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_5 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 5 true = [[8, 9], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_5 : isNormCNF [[8, 9], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 8 false = [[9], [17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[9], [17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 8 true = [[17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 9 false = [[8], [13, 14], [17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[8], [13, 14], [17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 9 true = [[17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[17, 19], [5, 14, 18], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 11 false = [[8, 9], [13, 16], [17, 19], [5, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[8, 9], [13, 16], [17, 19], [5, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 11 true = [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 13 false = [[8, 9], [9, 14], [11, 16], [17, 19], [5, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[8, 9], [9, 14], [11, 16], [17, 19], [5, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 13 true = [[8, 9], [17, 19], [5, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [17, 19], [5, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 14 false = [[5, 18], [8, 9], [9, 13], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[5, 18], [8, 9], [9, 13], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 14 true = [[8, 9], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 16 false = [[8, 9], [11, 13], [17, 19], [18, 19], [5, 14, 18], [9, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [11, 13], [17, 19], [18, 19], [5, 14, 18], [9, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 16 true = [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 17 false = [[19], [8, 9], [5, 14, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [8, 9], [5, 14, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 17 true = [[8, 9], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 18 false = [[5, 14], [8, 9], [16, 19], [17, 19], [9, 13, 14], [11, 13, 16]] := rfl
  have hn0_18 : isNormCNF [[5, 14], [8, 9], [16, 19], [17, 19], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 18 true = [[8, 9], [17, 19], [9, 13, 14], [11, 13, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [17, 19], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr0_19 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 19 false = [[17], [8, 9], [16, 18], [5, 14, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [8, 9], [16, 18], [5, 14, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr1_19 : restrictCNF [[8, 9], [17, 19], [5, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 19 true = [[8, 9], [5, 14, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn1_19 : isNormCNF [[8, 9], [5, 14, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  cnf_first_gate (vs := [5, 8, 9, 11, 13, 14, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_968) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_968) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_934) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_934)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_968) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_934)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_968) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Grid3x3_x4_0_968) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_934) (fg_km4 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km1_d2 hn hn1_16 hr0_5 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_968) (fg_km2_d2 hn hn1_5 hr1_5 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km1_d2 hn hn1_16 hr1_5 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_934)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_959) (fg_km2_d2 hn hn0_5 hr0_5 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_940) (fg_km2_d2 hn hn1_5 hr1_5 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_959) (fg_km2_d2 hn hn1_5 hr1_5 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_940)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Grid3x3_x4_0_968) (fg_km2_d2 hn hn1_5 hr1_5 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km4 hn hn1_5 hr1_5 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_5 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_968) (fg_km1_d2 hn hn1_19 hr0_5 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_968) (fg_km1_d2 hn hn0_19 hr1_5 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_934) (fg_km1_d2 hn hn1_19 hr1_5 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_934)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km6 hn hn0_8 hr0_8 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_915 rfl (le_of_ble rfl) s_Grid3x3_x4_0_920) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_Grid3x3_x4_0_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn1_19 hr0_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_966) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927) (fg_km1_d2 hn hn1_19 hr1_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_927)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_920) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_920) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_920) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_910) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_920) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_959) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_940) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_959) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_940)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_920) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_920) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_920) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_946) (fg_km5 hn hn1_19 hr1_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_915 rfl (le_of_ble rfl) s_Grid3x3_x4_0_920)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_967) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_921)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_910) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_959) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_946) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_895)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_910) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_959) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_940) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_959) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_940)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_910) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_946) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_910) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_946) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_910)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_959) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_940)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_946) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_886)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_959) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_959) (fg_km6 hn hn0_17 hr0_17 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_970 rfl (le_of_ble rfl) s_Grid3x3_x4_0_946) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_940) (fg_km1_d1 hn hr1_17 rfl (le_of_ble rfl) s_Grid3x3_x4_0_940)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_946) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_872)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_972 : FcLB (evalCNF [[8, 9], [17, 19], [5, 14, 18], [8, 10, 11], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 15 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_856 s_Grid3x3_x4_0_971

theorem s_Grid3x3_x4_0_973 : FcLB (evalCNF [[8, 9], [17, 19], [5, 14, 18], [8, 10, 11], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 16 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_972

theorem s_Grid3x3_x4_0_974 : FcLB (evalCNF [[8, 9], [17, 19], [5, 14, 18], [8, 10, 11], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 18 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_794 s_Grid3x3_x4_0_973

theorem s_Grid3x3_x4_0_975 : FcLB (evalCNF [[8, 9], [17, 19], [2, 10, 12], [5, 14, 18], [8, 10, 11], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 20 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_643 s_Grid3x3_x4_0_974

theorem s_Grid3x3_x4_0_976 : FcLB (evalCNF [[8, 9], [17, 19], [2, 10, 12], [5, 14, 18], [8, 10, 11], [9, 13, 14], [16, 18, 19], [4, 12, 15, 17], [11, 13, 15, 16]]) 21 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_975

theorem s_Grid3x3_x4_0_977 : FcLB (evalCNF [[8, 9], [17, 19], [2, 10, 12], [5, 14, 18], [9, 13, 14], [16, 18, 19], [1, 8, 10, 11], [4, 12, 15, 17], [11, 13, 15, 16]]) 22 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_976

theorem s_Grid3x3_x4_0_978 : FcLB (evalCNF [[8, 9], [17, 19], [2, 10, 12], [5, 14, 18], [16, 18, 19], [1, 8, 10, 11], [3, 9, 13, 14], [4, 12, 15, 17], [11, 13, 15, 16]]) 23 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_977

theorem s_Grid3x3_x4_0_979 : FcLB (evalCNF [[8, 9], [17, 19], [2, 10, 12], [5, 14, 18], [1, 8, 10, 11], [3, 9, 13, 14], [4, 12, 15, 17], [6, 16, 18, 19], [11, 13, 15, 16]]) 24 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_978

theorem s_Grid3x3_x4_0_980 : FcLB (evalCNF [[17, 19], [0, 8, 9], [2, 10, 12], [5, 14, 18], [1, 8, 10, 11], [3, 9, 13, 14], [4, 12, 15, 17], [6, 16, 18, 19], [11, 13, 15, 16]]) 25 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_979

theorem s_Grid3x3_x4_0_981 : FcLB (evalCNF [[0, 8, 9], [2, 10, 12], [5, 14, 18], [7, 17, 19], [1, 8, 10, 11], [3, 9, 13, 14], [4, 12, 15, 17], [6, 16, 18, 19], [11, 13, 15, 16]]) 26 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_980

end FcKernel.Certs
