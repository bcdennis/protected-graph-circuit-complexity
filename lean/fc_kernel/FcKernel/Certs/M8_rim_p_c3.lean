import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2

namespace FcKernel.Certs

theorem s_M8_rim_p_750 : FcLB (evalCNF [[0, 15], [8, 9], [13, 18], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_749

theorem s_M8_rim_p_751 : FcLB (evalCNF [[8, 9], [13, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_306

theorem s_M8_rim_p_752 : FcLB (evalCNF [[8, 9], [11, 12], [13, 18], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_751

theorem s_M8_rim_p_753 : FcLB (evalCNF [[15], [8, 9], [13, 18], [9, 10, 18]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_293

theorem s_M8_rim_p_754 : FcLB (evalCNF [[0, 15], [8, 9], [13, 18], [9, 10, 18]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_753

theorem s_M8_rim_p_755 : FcLB (evalCNF [[11], [0, 15], [8, 9], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_754

theorem s_M8_rim_p_756 : FcLB (evalCNF [[12], [8, 9], [13, 18], [9, 10, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_293

theorem s_M8_rim_p_757 : FcLB (evalCNF [[8, 9], [11, 12], [13, 18], [9, 10, 18]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_756

theorem s_M8_rim_p_758 : FcLB (evalCNF [[15], [8, 9], [11, 12], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_757

theorem s_M8_rim_p_759 : FcLB (evalCNF [[8, 9], [13, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_760 : FcLB (evalCNF [[11], [8, 9], [13, 18], [9, 10, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_759

theorem s_M8_rim_p_761 : FcLB (evalCNF [[11], [15], [8, 9], [13, 18], [9, 10, 18]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_760

theorem s_M8_rim_p_762 : FcLB (evalCNF [[0, 15], [8, 9], [11, 12], [13, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_750 s_M8_rim_p_752 s_M8_rim_p_755 s_M8_rim_p_758 s_M8_rim_p_761

theorem s_M8_rim_p_763 : FcLB (evalCNF [[0, 15], [8, 9], [11, 12], [13, 18], [6, 12, 13], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_743 s_M8_rim_p_762

theorem s_M8_rim_p_764 : FcLB (evalCNF [[0, 15], [8, 9], [13, 18], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_763

theorem s_M8_rim_p_765 : FcLB (evalCNF [[0, 15], [8, 9], [6, 12, 13], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_764

theorem s_M8_rim_p_766 : FcLB (evalCNF [[9, 17], [10, 11], [13, 17], [13, 18], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_79 s_M8_rim_p_80

theorem s_M8_rim_p_767 : FcLB (evalCNF [[9, 17], [13, 17], [13, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_766

theorem s_M8_rim_p_768 : FcLB (evalCNF [[0, 15], [9, 17], [13, 17], [13, 18], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_767

theorem s_M8_rim_p_769 : FcLB (evalCNF [[9, 17], [13, 17], [13, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_81

theorem s_M8_rim_p_770 : FcLB (evalCNF [[9, 17], [11, 16], [13, 17], [13, 18], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_769

theorem s_M8_rim_p_771 : FcLB (evalCNF [[15], [9, 17], [13, 17], [13, 18], [9, 10, 18]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_80

theorem s_M8_rim_p_772 : FcLB (evalCNF [[0, 15], [9, 17], [13, 17], [13, 18], [9, 10, 18]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_771

theorem s_M8_rim_p_773 : FcLB (evalCNF [[11], [0, 15], [9, 17], [13, 17], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_772

theorem s_M8_rim_p_774 : FcLB (evalCNF [[9, 17], [11, 16], [13, 17], [13, 18], [9, 10, 18]]) 7 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_618

theorem s_M8_rim_p_775 : FcLB (evalCNF [[15], [9, 17], [11, 16], [13, 17], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_774

theorem s_M8_rim_p_776 : FcLB (evalCNF [[11], [15], [9, 17], [13, 17], [13, 18], [9, 10, 18]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_771

theorem s_M8_rim_p_777 : FcLB (evalCNF [[0, 15], [9, 17], [11, 16], [13, 17], [13, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_768 s_M8_rim_p_770 s_M8_rim_p_773 s_M8_rim_p_775 s_M8_rim_p_776

theorem s_M8_rim_p_778 : FcLB (evalCNF [[0, 15], [11, 16], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_779 : FcLB (evalCNF [[10, 18], [11, 16], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_780 : FcLB (evalCNF [[0, 15], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_560

theorem s_M8_rim_p_781 : FcLB (evalCNF [[10], [0, 15], [11, 16]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_780

theorem s_M8_rim_p_782 : FcLB (evalCNF [[11], [10, 18]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_543

theorem s_M8_rim_p_783 : FcLB (evalCNF [[10, 18], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_782

theorem s_M8_rim_p_784 : FcLB (evalCNF [[15], [10, 18], [11, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_783

theorem s_M8_rim_p_785 : FcLB (evalCNF [[11, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_484

theorem s_M8_rim_p_786 : FcLB (evalCNF [[15], [11, 16]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_785

theorem s_M8_rim_p_787 : FcLB (evalCNF [[10], [15], [11, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_786

theorem s_M8_rim_p_788 : FcLB (evalCNF [[0, 15], [10, 18], [11, 16], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_778 s_M8_rim_p_779 s_M8_rim_p_781 s_M8_rim_p_784 s_M8_rim_p_787

theorem s_M8_rim_p_789 : FcLB (evalCNF [[0, 15], [11, 16], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_788

theorem s_M8_rim_p_790 : FcLB (evalCNF [[0, 15], [9, 17], [11, 16], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_789

theorem s_M8_rim_p_791 : FcLB (evalCNF [[9, 10], [11, 16], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_792 : FcLB (evalCNF [[11], [9, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_502

theorem s_M8_rim_p_793 : FcLB (evalCNF [[9, 10], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_792

theorem s_M8_rim_p_794 : FcLB (evalCNF [[15], [9, 10], [11, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_793

theorem s_M8_rim_p_795 : FcLB (evalCNF [[0, 15], [9, 10], [11, 16], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_778 s_M8_rim_p_791 s_M8_rim_p_781 s_M8_rim_p_794 s_M8_rim_p_787

theorem s_M8_rim_p_796 : FcLB (evalCNF [[0, 15], [11, 16], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_795

theorem s_M8_rim_p_797 : FcLB (evalCNF [[0, 15], [11, 16], [13, 18], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_796

theorem s_M8_rim_p_798 : FcLB (evalCNF [[9], [0, 15], [11, 16], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_778

theorem s_M8_rim_p_799 : FcLB (evalCNF [[0, 15], [9, 17], [11, 16], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_798

theorem s_M8_rim_p_800 : FcLB (evalCNF [[18], [0, 15], [9, 17], [11, 16], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_799

theorem s_M8_rim_p_801 : FcLB (evalCNF [[13], [0, 15], [11, 16], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_778

theorem s_M8_rim_p_802 : FcLB (evalCNF [[0, 15], [11, 16], [13, 18], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_801

theorem s_M8_rim_p_803 : FcLB (evalCNF [[9], [0, 15], [11, 16], [13, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_802

theorem s_M8_rim_p_804 : FcLB (evalCNF [[0, 15], [11, 16], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_805 : FcLB (evalCNF [[18], [0, 15], [11, 16], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_804

theorem s_M8_rim_p_806 : FcLB (evalCNF [[9], [18], [0, 15], [11, 16], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_805

theorem s_M8_rim_p_807 : FcLB (evalCNF [[0, 15], [9, 17], [11, 16], [13, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_790 s_M8_rim_p_797 s_M8_rim_p_800 s_M8_rim_p_803 s_M8_rim_p_806

theorem s_M8_rim_p_808 : FcLB (evalCNF [[0, 15], [9, 17], [11, 16], [13, 18], [6, 13, 17], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_777 s_M8_rim_p_807

theorem s_M8_rim_p_809 : FcLB (evalCNF [[0, 15], [9, 17], [11, 16], [6, 13, 17], [7, 13, 18], [9, 10, 18], [10, 11, 15]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_808

theorem s_M8_rim_p_810 : FcLB (evalCNF [[0, 15], [11, 16], [6, 13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]]) 15 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_809

theorem s_M8_rim_p_811 : FcLB (evalCNF [[0, 15], [8, 9], [11, 12], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_726

theorem s_M8_rim_p_812 : FcLB (evalCNF [[8], [0, 15], [11, 12], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_551

theorem s_M8_rim_p_813 : FcLB (evalCNF [[0, 15], [8, 9], [11, 12], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_812

theorem s_M8_rim_p_814 : FcLB (evalCNF [[18], [0, 15], [8, 9], [11, 12], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_813

theorem s_M8_rim_p_815 : FcLB (evalCNF [[0, 15], [7, 18], [8, 9], [11, 12], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_725 s_M8_rim_p_811 s_M8_rim_p_730 s_M8_rim_p_814 s_M8_rim_p_736

theorem s_M8_rim_p_816 : FcLB (evalCNF [[0, 15], [7, 18], [8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_815

theorem s_M8_rim_p_817 : FcLB (evalCNF [[0, 15], [8, 9], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_816

theorem s_M8_rim_p_818 : FcLB (evalCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_817

theorem s_M8_rim_p_819 : FcLB (evalCNF [[9, 17], [13, 18], [9, 10, 18], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_80 s_M8_rim_p_60

theorem s_M8_rim_p_820 : FcLB (evalCNF [[10, 11], [13, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_73

theorem s_M8_rim_p_821 : FcLB (evalCNF [[9], [10, 11], [13, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_820

theorem s_M8_rim_p_822 : FcLB (evalCNF [[10], [9, 17]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_67

theorem s_M8_rim_p_823 : FcLB (evalCNF [[9, 17], [10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_822

theorem s_M8_rim_p_824 : FcLB (evalCNF [[18], [9, 17], [10, 11]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_823

theorem s_M8_rim_p_825 : FcLB (evalCNF [[18], [10, 11]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_609

theorem s_M8_rim_p_826 : FcLB (evalCNF [[9], [18], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_825

theorem s_M8_rim_p_827 : FcLB (evalCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_603 s_M8_rim_p_602 s_M8_rim_p_821 s_M8_rim_p_824 s_M8_rim_p_826

theorem s_M8_rim_p_828 : FcLB (evalCNF [[11], [9, 17], [13, 17], [13, 18], [9, 10, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_598

theorem s_M8_rim_p_829 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_830 : FcLB (evalCNF [[13], [9, 10], [9, 17], [10, 11], [11, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_829

theorem s_M8_rim_p_831 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_832 : FcLB (evalCNF [[17], [10, 11], [10, 18], [11, 12], [13, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_831

theorem s_M8_rim_p_833 : FcLB (evalCNF [[9, 17], [11, 12], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_834 : FcLB (evalCNF [[17], [11, 12]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_624

theorem s_M8_rim_p_835 : FcLB (evalCNF [[9, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_834

theorem s_M8_rim_p_836 : FcLB (evalCNF [[13], [9, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_835

theorem s_M8_rim_p_837 : FcLB (evalCNF [[9, 17], [11, 12], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_833 s_M8_rim_p_181 s_M8_rim_p_836 s_M8_rim_p_189 s_M8_rim_p_191

theorem s_M8_rim_p_838 : FcLB (evalCNF [[11], [9, 17], [9, 18], [13, 18], [12, 13, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_375

theorem s_M8_rim_p_839 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  have hn : isNormCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 9 false = [[17], [10, 11], [10, 18], [11, 12], [13, 18]] := rfl
  have hr1_9 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 9 true = [[10, 11], [11, 12], [13, 18], [12, 13, 17]] := rfl
  have hr0_10 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 10 false = [[11], [9, 17], [9, 18], [13, 18], [12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [9, 17], [9, 18], [13, 18], [12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 10 true = [[9, 17], [11, 12], [13, 18], [12, 13, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [11, 12], [13, 18], [12, 13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 11 false = [[10], [12], [9, 17], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 17], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 11 true = [[9, 17], [13, 18], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 17], [13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 12 false = [[11], [9, 17], [13, 17], [13, 18], [9, 10, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [9, 17], [13, 17], [13, 18], [9, 10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 12 true = [[9, 17], [10, 11], [13, 18], [9, 10, 18]] := rfl
  have hn1_12 : isNormCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18]] = true := rfl
  have hr0_13 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 13 false = [[18], [9, 17], [10, 11], [11, 12], [12, 17]] := rfl
  have hn0_13 : isNormCNF [[18], [9, 17], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr1_13 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 13 true = [[9, 17], [10, 11], [11, 12], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[9, 17], [10, 11], [11, 12], [9, 10, 18]] = true := rfl
  have hr0_17 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 17 false = [[9], [10, 11], [11, 12], [12, 13], [13, 18]] := rfl
  have hn0_17 : isNormCNF [[9], [10, 11], [11, 12], [12, 13], [13, 18]] = true := rfl
  have hr1_17 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 17 true = [[10, 11], [11, 12], [13, 18], [9, 10, 18]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [11, 12], [13, 18], [9, 10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 18 false = [[13], [9, 10], [9, 17], [10, 11], [11, 12]] := rfl
  have hn0_18 : isNormCNF [[13], [9, 10], [9, 17], [10, 11], [11, 12]] = true := rfl
  have hr1_18 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 18 true = [[9, 17], [10, 11], [11, 12], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[9, 17], [10, 11], [11, 12], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_838) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_819) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_837) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_819)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_828) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_827) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_828) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_827)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_830) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_830) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_828) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_827) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_819) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_819)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_819) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_819)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_819) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_819)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_830) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_819) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_819)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_830) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_830) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_617) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_597)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_840 : FcLB (evalCNF [[9, 17], [11, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_841 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 9 false = [[10], [17], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [17], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 9 true = [[10, 11], [11, 12], [12, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [12, 17]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 10 false = [[9], [11], [12, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 10 true = [[9, 17], [11, 12], [12, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [11, 12], [12, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 11 false = [[10], [12], [9, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 11 true = [[9, 10], [9, 17], [12, 17]] := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 12 false = [[11], [17], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [17], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 12 true = [[9, 10], [9, 17], [10, 11]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 17], [10, 11]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 17 false = [[9], [12], [10, 11]] := rfl
  have hn0_17 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 17 true = [[9, 10], [10, 11], [11, 12]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_576 rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_571)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_577 rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_576 rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_571)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_576 rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_571)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_577 rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_579 rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_575 rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_577 rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_577 rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_572)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_579 rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_570)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_842 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [12, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_841

theorem s_M8_rim_p_843 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_842

theorem s_M8_rim_p_844 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [7, 13, 18], [9, 10, 18], [12, 13, 17]]) 11 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_839 s_M8_rim_p_843

theorem s_M8_rim_p_845 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [7, 13, 18], [9, 10, 18], [6, 12, 13, 17]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_844

theorem s_M8_rim_p_846 : FcLB (evalCNF [[10, 11], [11, 12], [7, 13, 18], [8, 9, 17], [9, 10, 18], [6, 12, 13, 17]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_845

theorem s_M8_rim_p_847 : FcLB (evalCNF [[10, 11], [7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_846

theorem s_M8_rim_p_848 : FcLB (evalCNF [[7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 15 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_847

theorem s_M8_rim_p_849 : FcLB (evalCNF [[9, 17], [10, 15], [13, 18], [6, 13, 17], [9, 10, 18]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_690 s_M8_rim_p_75

theorem s_M8_rim_p_850 : FcLB (evalCNF [[9, 17], [10, 15], [6, 13, 17], [7, 13, 18], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_849

theorem s_M8_rim_p_851 : FcLB (evalCNF [[10, 15], [6, 13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_850

theorem s_M8_rim_p_852 : FcLB (evalCNF [[6, 13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_851

theorem s_M8_rim_p_853 : FcLB (evalCNF [[0, 15], [6, 13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_852

theorem s_M8_rim_p_854 : FcLB (evalCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_853

theorem s_M8_rim_p_855 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_856 : FcLB (evalCNF [[10], [13], [11, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_625

theorem s_M8_rim_p_857 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_182

theorem s_M8_rim_p_858 : FcLB (evalCNF [[11], [12, 13]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_857

theorem s_M8_rim_p_859 : FcLB (evalCNF [[11], [18], [12, 13]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_858

theorem s_M8_rim_p_860 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]]) 7 :=
  have hn : isNormCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 10 false = [[11], [18], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [18], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 10 true = [[11, 12], [12, 13], [13, 18]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [13, 18]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 11 false = [[10], [12], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 11 true = [[10, 18], [12, 13], [13, 18]] := rfl
  have hn1_11 : isNormCNF [[10, 18], [12, 13], [13, 18]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 12 false = [[11], [13], [10, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 12 true = [[10, 11], [10, 18], [13, 18]] := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 13 false = [[12], [18], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 13 true = [[10, 11], [10, 18], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 18], [11, 12]] = true := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 18 false = [[10], [13], [11, 12]] := rfl
  have hn0_18 : isNormCNF [[10], [13], [11, 12]] = true := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 18 true = [[10, 11], [11, 12], [12, 13]] := rfl
  have hn1_18 : isNormCNF [[10, 11], [11, 12], [12, 13]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_542 rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_535)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_545 rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_859 rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_631)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_856 rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_545 rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_542 rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_535)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_856 rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_545 rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_533)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_545 rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_533)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_856 rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_861 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13], [7, 13, 18]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_860

theorem s_M8_rim_p_862 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [6, 12, 13], [7, 13, 18]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_861

theorem s_M8_rim_p_863 : FcLB (evalCNF [[10, 18], [11, 12], [6, 12, 13], [7, 13, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_862

theorem s_M8_rim_p_864 : FcLB (evalCNF [[10, 18], [6, 12, 13], [7, 13, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_863

theorem s_M8_rim_p_865 : FcLB (evalCNF [[6, 12, 13], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_864

theorem s_M8_rim_p_866 : FcLB (evalCNF [[0, 15], [6, 12, 13], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_865

theorem s_M8_rim_p_867 : FcLB (evalCNF [[0, 15], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_866

theorem s_M8_rim_p_868 : FcLB (evalCNF [[10, 11], [11, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_869 : FcLB (evalCNF [[10], [17], [11, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_834

theorem s_M8_rim_p_870 : FcLB (evalCNF [[9], [11], [12, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_477

theorem s_M8_rim_p_871 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 9 false = [[10], [17], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [17], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 9 true = [[10, 11], [11, 12], [12, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [12, 17]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 10 false = [[9], [11], [12, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 10 true = [[9, 17], [11, 12], [12, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [11, 12], [12, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 11 false = [[10], [12], [9, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 11 true = [[9, 10], [9, 17], [12, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [9, 17], [12, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 12 false = [[11], [17], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [17], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 12 true = [[9, 10], [9, 17], [10, 11]] := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 17 false = [[9], [12], [10, 11]] := rfl
  have hn0_17 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 17 true = [[9, 10], [10, 11], [11, 12]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_869 rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_868)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_869 rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_579 rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_869 rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_868)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_577 rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_579 rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_870 rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_840)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_579 rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_577 rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_572)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_579 rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_570)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_872 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_871

theorem s_M8_rim_p_873 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_872

theorem s_M8_rim_p_874 : FcLB (evalCNF [[9, 10], [11, 12], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_873

theorem s_M8_rim_p_875 : FcLB (evalCNF [[9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_874

theorem s_M8_rim_p_876 : FcLB (evalCNF [[8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_875

theorem s_M8_rim_p_877 : FcLB (evalCNF [[0, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_876

theorem s_M8_rim_p_878 : FcLB (evalCNF [[0, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_877

theorem s_M8_rim_p_879 : FcLB (evalCNF [[9, 18], [13, 17], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_880 : FcLB (evalCNF [[9, 18], [13, 18], [12, 13, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_879

theorem s_M8_rim_p_881 : FcLB (evalCNF [[9, 18], [13, 18], [8, 9, 17], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_375 s_M8_rim_p_880

theorem s_M8_rim_p_882 : FcLB (evalCNF [[11], [9, 18], [13, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_881

theorem s_M8_rim_p_883 : FcLB (evalCNF [[9, 18], [13, 18], [8, 9, 17]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_195

theorem s_M8_rim_p_884 : FcLB (evalCNF [[9, 18], [13, 18], [8, 9, 17], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_679 s_M8_rim_p_883

theorem s_M8_rim_p_885 : FcLB (evalCNF [[9, 18], [11, 12], [13, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_884

theorem s_M8_rim_p_886 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [13, 18], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_882 s_M8_rim_p_885

theorem s_M8_rim_p_887 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [13, 18], [8, 9, 17], [6, 12, 13, 17]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_886

theorem s_M8_rim_p_888 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [7, 13, 18], [8, 9, 17], [6, 12, 13, 17]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_887

theorem s_M8_rim_p_889 : FcLB (evalCNF [[9, 18], [11, 15], [7, 13, 18], [8, 9, 17], [11, 12, 16], [6, 12, 13, 17]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_888

theorem s_M8_rim_p_890 : FcLB (evalCNF [[0, 15], [9, 18], [11, 15], [7, 13, 18], [8, 9, 17], [11, 12, 16], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_889

theorem s_M8_rim_p_891 : FcLB (evalCNF [[9, 17], [10, 11], [13, 17], [13, 18], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_689 s_M8_rim_p_598

theorem s_M8_rim_p_892 : FcLB (evalCNF [[10, 11], [13, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_893 : FcLB (evalCNF [[10, 11], [13, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_825

theorem s_M8_rim_p_894 : FcLB (evalCNF [[9], [10, 11], [13, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_893

theorem s_M8_rim_p_895 : FcLB (evalCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_892 s_M8_rim_p_60 s_M8_rim_p_894 s_M8_rim_p_70 s_M8_rim_p_74

theorem s_M8_rim_p_896 : FcLB (evalCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_891 s_M8_rim_p_895

theorem s_M8_rim_p_897 : FcLB (evalCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_839 s_M8_rim_p_896

theorem s_M8_rim_p_898 : FcLB (evalCNF [[9, 17], [13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_897

theorem s_M8_rim_p_899 : FcLB (evalCNF [[13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_898

theorem s_M8_rim_p_900 : FcLB (evalCNF [[7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_899

theorem s_M8_rim_p_901 : FcLB (evalCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 15 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_900

theorem s_M8_rim_p_902 : FcLB (evalCNF [[9, 17], [13, 18], [9, 10, 18], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_375 s_M8_rim_p_200

theorem s_M8_rim_p_903 : FcLB (evalCNF [[11, 12], [13, 18], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_904 : FcLB (evalCNF [[9, 17], [11, 12], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_905 : FcLB (evalCNF [[11, 12], [13, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_207

theorem s_M8_rim_p_906 : FcLB (evalCNF [[17], [11, 12], [13, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_905

theorem s_M8_rim_p_907 : FcLB (evalCNF [[9, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_708

theorem s_M8_rim_p_908 : FcLB (evalCNF [[13], [9, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_907

theorem s_M8_rim_p_909 : FcLB (evalCNF [[13], [17], [11, 12]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_625

theorem s_M8_rim_p_910 : FcLB (evalCNF [[9, 17], [11, 12], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_903 s_M8_rim_p_904 s_M8_rim_p_906 s_M8_rim_p_908 s_M8_rim_p_909

theorem s_M8_rim_p_911 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_912 : FcLB (evalCNF [[18], [9, 17], [10, 11], [11, 12], [12, 17]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_911

theorem s_M8_rim_p_913 : FcLB (evalCNF [[9, 17], [10, 11], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_914 : FcLB (evalCNF [[9, 17], [10, 11]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_610

theorem s_M8_rim_p_915 : FcLB (evalCNF [[18], [9, 17], [10, 11]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_914

theorem s_M8_rim_p_916 : FcLB (evalCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_913 s_M8_rim_p_83 s_M8_rim_p_915 s_M8_rim_p_91 s_M8_rim_p_95

theorem s_M8_rim_p_917 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  have hn : isNormCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 9 false = [[17], [10, 11], [10, 18], [11, 12], [13, 18]] := rfl
  have hn0_9 : isNormCNF [[17], [10, 11], [10, 18], [11, 12], [13, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 9 true = [[10, 11], [11, 12], [13, 18], [12, 13, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [13, 18], [12, 13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 10 false = [[11], [9, 17], [9, 18], [13, 18], [12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [9, 17], [9, 18], [13, 18], [12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 10 true = [[9, 17], [11, 12], [13, 18], [12, 13, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [11, 12], [13, 18], [12, 13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 11 false = [[10], [12], [9, 17], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 17], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 11 true = [[9, 17], [13, 18], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 17], [13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 12 false = [[11], [9, 17], [13, 17], [13, 18], [9, 10, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [9, 17], [13, 17], [13, 18], [9, 10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 12 true = [[9, 17], [10, 11], [13, 18], [9, 10, 18]] := rfl
  have hn1_12 : isNormCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18]] = true := rfl
  have hr0_13 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 13 false = [[18], [9, 17], [10, 11], [11, 12], [12, 17]] := rfl
  have hn0_13 : isNormCNF [[18], [9, 17], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr1_13 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 13 true = [[9, 17], [10, 11], [11, 12], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[9, 17], [10, 11], [11, 12], [9, 10, 18]] = true := rfl
  have hr0_17 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 17 false = [[9], [10, 11], [11, 12], [12, 13], [13, 18]] := rfl
  have hr1_17 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 17 true = [[10, 11], [11, 12], [13, 18], [9, 10, 18]] := rfl
  have hr0_18 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 18 false = [[13], [9, 10], [9, 17], [10, 11], [11, 12]] := rfl
  have hn0_18 : isNormCNF [[13], [9, 10], [9, 17], [10, 11], [11, 12]] = true := rfl
  have hr1_18 : restrictCNF [[9, 17], [10, 11], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]] 18 true = [[9, 17], [10, 11], [11, 12], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[9, 17], [10, 11], [11, 12], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_902) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_832) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_613) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_613)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_629) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_902) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_910) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_629) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_629) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_910) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_912) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_912) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_618) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_916) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_902) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_902)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_912) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_902) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_902)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_902) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_902)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_912) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_912) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_622) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_601)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_615) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_600) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_600)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_918 : FcLB (evalCNF [[9, 17], [9, 18], [11, 12], [13, 18], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_196 s_M8_rim_p_197

theorem s_M8_rim_p_919 : FcLB (evalCNF [[9, 17], [11, 12], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_918 s_M8_rim_p_628

theorem s_M8_rim_p_920 : FcLB (evalCNF [[9, 17], [11, 12], [13, 18], [9, 10, 18], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_917 s_M8_rim_p_919

theorem s_M8_rim_p_921 : FcLB (evalCNF [[9, 17], [11, 12], [13, 18], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_920

theorem s_M8_rim_p_922 : FcLB (evalCNF [[11, 12], [13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_921

theorem s_M8_rim_p_923 : FcLB (evalCNF [[11, 12], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_922

theorem s_M8_rim_p_924 : FcLB (evalCNF [[0, 15], [11, 12], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17]]) 15 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_923

theorem s_M8_rim_p_925 : FcLB (evalCNF [[10, 11], [13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_636

theorem s_M8_rim_p_926 : FcLB (evalCNF [[13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_925

theorem s_M8_rim_p_927 : FcLB (evalCNF [[0, 15], [13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 15 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_926

theorem s_M8_rim_p_928 : FcLB (evalCNF [[9, 17], [10, 11], [7, 13, 18], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_845

theorem s_M8_rim_p_929 : FcLB (evalCNF [[9, 17], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_928

theorem s_M8_rim_p_930 : FcLB (evalCNF [[0, 15], [9, 17], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 15 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_929

theorem s_M8_rim_p_931 : FcLB (evalCNF [[9, 17], [12, 16], [13, 18], [9, 10, 18], [6, 12, 13, 17]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_377

theorem s_M8_rim_p_932 : FcLB (evalCNF [[9, 17], [12, 16], [7, 13, 18], [9, 10, 18], [6, 12, 13, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_931

theorem s_M8_rim_p_933 : FcLB (evalCNF [[12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [6, 12, 13, 17]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_932

theorem s_M8_rim_p_934 : FcLB (evalCNF [[7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_933

theorem s_M8_rim_p_935 : FcLB (evalCNF [[15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_934

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_936 : FcLB (evalCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 17 :=
  have hn : isNormCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr0_0 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 0 false = [[15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn0_0 : isNormCNF [[15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 0 true = [[7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn1_0 : isNormCNF [[7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr0_6 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 6 false = [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_6 : isNormCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_6 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 6 true = [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_6 : isNormCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_7 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 7 false = [[0, 15], [13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn0_7 : isNormCNF [[0, 15], [13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr1_7 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 7 true = [[0, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn1_7 : isNormCNF [[0, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 8 false = [[0, 15], [9, 17], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hr1_8 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 8 true = [[0, 15], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn1_8 : isNormCNF [[0, 15], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 9 false = [[0, 15], [8, 17], [10, 18], [7, 13, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn0_9 : isNormCNF [[0, 15], [8, 17], [10, 18], [7, 13, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 9 true = [[0, 15], [7, 13, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn1_9 : isNormCNF [[0, 15], [7, 13, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 10 false = [[0, 15], [9, 18], [11, 15], [7, 13, 18], [8, 9, 17], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[0, 15], [9, 18], [11, 15], [7, 13, 18], [8, 9, 17], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 10 true = [[0, 15], [7, 13, 18], [8, 9, 17], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn1_10 : isNormCNF [[0, 15], [7, 13, 18], [8, 9, 17], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 11 false = [[0, 15], [10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [6, 12, 13, 17]] := rfl
  have hn0_11 : isNormCNF [[0, 15], [10, 15], [12, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [6, 12, 13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 11 true = [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [6, 12, 13, 17]] := rfl
  have hn1_11 : isNormCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [6, 12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 12 false = [[0, 15], [11, 16], [6, 13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_12 : isNormCNF [[0, 15], [11, 16], [6, 13, 17], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_12 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 12 true = [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]] := rfl
  have hn1_12 : isNormCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_13 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 13 false = [[0, 15], [7, 18], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[0, 15], [7, 18], [6, 12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 13 true = [[0, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[0, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 15 false = [[0], [10, 11], [7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[0], [10, 11], [7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 15 true = [[7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn1_15 : isNormCNF [[7, 13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 16 false = [[0, 15], [11, 12], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17]] := rfl
  have hn0_16 : isNormCNF [[0, 15], [11, 12], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17]] = true := rfl
  have hr1_16 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 16 true = [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17]] := rfl
  have hn1_16 : isNormCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 17 false = [[0, 15], [8, 9], [6, 12, 13], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_17 : isNormCNF [[0, 15], [8, 9], [6, 12, 13], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 17 true = [[0, 15], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[0, 15], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_18 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 18 false = [[0, 15], [7, 13], [9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[0, 15], [7, 13], [9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[0, 15], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] 18 true = [[0, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [0, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_848) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_848) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_848)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_848) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_848) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_848)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_848) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_848) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km4 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_848) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rim_p_848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_848) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_848) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_935) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_848) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_848)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_878) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_878)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_818) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_818)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_818) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_818)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_818)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_818) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_810)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_818) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_818)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn0_6 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn1_6 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_818) (fg_km4 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d2 hn hn1_18 hr0_6 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_901) (fg_km2_d2 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d2 hn hn1_18 hr1_6 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_818)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_878) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_878)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_878) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_878)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_878)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_878) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_878)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km1_d2 hn hn0_15 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_878) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_878)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn0_7 hr0_7 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854) (fg_km2_d2 hn hn1_7 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn1_7 hr1_7 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km1_d2 hn hn1_17 hr0_7 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km1_d2 hn hn0_17 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_878) (fg_km1_d2 hn hn1_17 hr1_7 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_878)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_927) (fg_km2_d2 hn hn1_7 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km4 hn hn1_7 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_765)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_930) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_867) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_867)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_890) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_569)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_810) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_569)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km3 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_569)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_765) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_569)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_569) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_890) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_720)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_810) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_890) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_810) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_810)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_890) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_890) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km4 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_639)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_765) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_890) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_765) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_890) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_810) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_765) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_720) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km3 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_720)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_810) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_740)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_810) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_639)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854) (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_810)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_810) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_810) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_765) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_810)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_810) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km4 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_740)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_765) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_740)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_740) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_765) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_639)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_639) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_854) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_854)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_924) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_854)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_765) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596) (fg_km4 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_596)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_937 : FcLB (evalCNF [[0, 15], [1, 8, 16], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17]]) 19 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_532 s_M8_rim_p_936

theorem s_M8_rim_p_938 : FcLB (evalCNF [[0, 15], [1, 8, 16], [7, 13, 18], [8, 9, 17], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18], [6, 12, 13, 17]]) 20 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_937

theorem s_M8_rim_p_939 : FcLB (evalCNF [[0, 15], [1, 8, 16], [7, 13, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [3, 9, 10, 18], [6, 12, 13, 17]]) 21 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_938

theorem s_M8_rim_p_940 : FcLB (evalCNF [[18], [9, 17], [11, 12], [12, 17]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_840

theorem s_M8_rim_p_941 : FcLB (evalCNF [[9, 17], [9, 18], [11, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_942 : FcLB (evalCNF [[9, 17], [9, 18], [11, 12], [12, 17], [14, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_940 s_M8_rim_p_941

theorem s_M8_rim_p_943 : FcLB (evalCNF [[11, 12], [11, 15], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_944 : FcLB (evalCNF [[18], [11, 12], [11, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_943

theorem s_M8_rim_p_945 : FcLB (evalCNF [[11, 12], [11, 15], [14, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_946 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_944 s_M8_rim_p_945

theorem s_M8_rim_p_947 : FcLB (evalCNF [[9, 18], [14, 15], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_948 : FcLB (evalCNF [[17], [9, 18], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_947

theorem s_M8_rim_p_949 : FcLB (evalCNF [[9, 17], [9, 18], [14, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_950 : FcLB (evalCNF [[9, 17], [9, 18], [12, 17], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_948 s_M8_rim_p_949

theorem s_M8_rim_p_951 : FcLB (evalCNF [[11, 12], [11, 15], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_952 : FcLB (evalCNF [[9], [11, 12], [11, 15], [12, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_951

theorem s_M8_rim_p_953 : FcLB (evalCNF [[9, 17], [11, 12], [11, 15], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_954 : FcLB (evalCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_952 s_M8_rim_p_953

theorem s_M8_rim_p_955 : FcLB (evalCNF [[11, 15], [14, 15], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_956 : FcLB (evalCNF [[9], [11, 15], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_955

theorem s_M8_rim_p_957 : FcLB (evalCNF [[9, 18], [11, 15], [14, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_958 : FcLB (evalCNF [[9, 17], [9, 18], [11, 15], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_956 s_M8_rim_p_957

theorem s_M8_rim_p_959 : FcLB (evalCNF [[11, 15], [14, 15], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_960 : FcLB (evalCNF [[12], [11, 15], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_959

theorem s_M8_rim_p_961 : FcLB (evalCNF [[11, 12], [11, 15], [14, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_962 : FcLB (evalCNF [[11, 12], [11, 15], [12, 17], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_960 s_M8_rim_p_961

theorem s_M8_rim_p_963 : FcLB (evalCNF [[15], [9, 17], [11, 12], [12, 17]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_574

theorem s_M8_rim_p_964 : FcLB (evalCNF [[9, 17], [11, 12], [11, 15], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_965 : FcLB (evalCNF [[9, 17], [11, 12], [11, 15], [12, 17], [14, 15]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_963 s_M8_rim_p_964

theorem s_M8_rim_p_966 : FcLB (evalCNF [[17], [11, 12], [11, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_943

theorem s_M8_rim_p_967 : FcLB (evalCNF [[17], [18], [11, 12], [11, 15], [14, 15]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_966

theorem s_M8_rim_p_968 : FcLB (evalCNF [[9], [11, 15], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_959

theorem s_M8_rim_p_969 : FcLB (evalCNF [[9], [12], [11, 15], [14, 15], [14, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_968

theorem s_M8_rim_p_970 : FcLB (evalCNF [[9, 17], [9, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_971 : FcLB (evalCNF [[15], [9, 17], [9, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_970

theorem s_M8_rim_p_972 : FcLB (evalCNF [[12], [15], [9, 17], [9, 18], [14, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_971

theorem s_M8_rim_p_973 : FcLB (evalCNF [[15], [18], [9, 17], [11, 12], [12, 17]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_963

theorem s_M8_rim_p_974 : FcLB (evalCNF [[11], [17], [9, 18], [14, 15], [14, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_948

theorem s_M8_rim_p_975 : FcLB (evalCNF [[9, 17], [9, 18], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_976 : FcLB (evalCNF [[14], [9, 17], [9, 18], [12, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_975

theorem s_M8_rim_p_977 : FcLB (evalCNF [[11], [14], [9, 17], [9, 18], [12, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_976

theorem s_M8_rim_p_978 : FcLB (evalCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]]) 10 :=
  have hn : isNormCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 9 false = [[17], [18], [11, 12], [11, 15], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[17], [18], [11, 12], [11, 15], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 9 true = [[11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 11 false = [[12], [15], [9, 17], [9, 18], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [9, 17], [9, 18], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 11 true = [[9, 17], [9, 18], [12, 17], [14, 15], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[9, 17], [9, 18], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 12 false = [[11], [17], [9, 18], [14, 15], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [17], [9, 18], [14, 15], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 12 true = [[9, 17], [9, 18], [11, 15], [14, 15], [14, 18]] := rfl
  have hn1_12 : isNormCNF [[9, 17], [9, 18], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 14 false = [[15], [18], [9, 17], [11, 12], [12, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [18], [9, 17], [11, 12], [12, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 14 true = [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17]] := rfl
  have hr0_15 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 15 false = [[11], [14], [9, 17], [9, 18], [12, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [9, 17], [9, 18], [12, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 15 true = [[9, 17], [9, 18], [11, 12], [12, 17], [14, 18]] := rfl
  have hn1_15 : isNormCNF [[9, 17], [9, 18], [11, 12], [12, 17], [14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 17 false = [[9], [12], [11, 15], [14, 15], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[9], [12], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 17 true = [[9, 18], [11, 12], [11, 15], [14, 15], [14, 18]] := rfl
  have hn1_17 : isNormCNF [[9, 18], [11, 12], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 18 false = [[9], [14], [11, 12], [11, 15], [12, 17]] := rfl
  have hn0_18 : isNormCNF [[9], [14], [11, 12], [11, 15], [12, 17]] = true := rfl
  have hr1_18 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 18 true = [[9, 17], [11, 12], [11, 15], [12, 17], [14, 15]] := rfl
  have hn1_18 : isNormCNF [[9, 17], [11, 12], [11, 15], [12, 17], [14, 15]] = true := rfl
  cnf_first_gate (vs := [9, 11, 12, 14, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_972 rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_962) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_950)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_967 rfl (le_of_ble rfl) s_M8_rim_p_962) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_962) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_962)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_973 rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_962) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_977 rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_962) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_969 rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_962) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_946)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_967 rfl (le_of_ble rfl) s_M8_rim_p_962) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_962) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_962)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_972 rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_950)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_973 rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_972 rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_950)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_969 rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_946)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_972 rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_950)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_973 rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_977 rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_969 rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_946)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_974 rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_958)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_973 rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_954)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_973 rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_954)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_973 rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_954)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_969 rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_946)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_977 rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_942)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_969 rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_946) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_946)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_979 : FcLB (evalCNF [[9, 17], [9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_978

theorem s_M8_rim_p_980 : FcLB (evalCNF [[9, 17], [11, 12], [14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_979

theorem s_M8_rim_p_981 : FcLB (evalCNF [[9, 17], [11, 12], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_920

theorem s_M8_rim_p_982 : FcLB (evalCNF [[9, 17], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_980 s_M8_rim_p_981

theorem s_M8_rim_p_983 : FcLB (evalCNF [[9, 17], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_982

theorem s_M8_rim_p_984 : FcLB (evalCNF [[1], [9, 17], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 16 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_983

theorem s_M8_rim_p_985 : FcLB (evalCNF [[11, 12], [11, 15], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_986 : FcLB (evalCNF [[14], [11, 12], [11, 15], [12, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_985

theorem s_M8_rim_p_987 : FcLB (evalCNF [[11, 12], [11, 15], [12, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_988 : FcLB (evalCNF [[11, 12], [11, 15], [12, 17], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_986 s_M8_rim_p_987

theorem s_M8_rim_p_989 : FcLB (evalCNF [[9, 17], [9, 18], [12, 17], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_990 : FcLB (evalCNF [[9, 17], [9, 18], [12, 17], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_976 s_M8_rim_p_989

theorem s_M8_rim_p_991 : FcLB (evalCNF [[9, 18], [14, 15], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_992 : FcLB (evalCNF [[11], [9, 18], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_991

theorem s_M8_rim_p_993 : FcLB (evalCNF [[9, 18], [11, 15], [14, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_994 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_992 s_M8_rim_p_993

theorem s_M8_rim_p_995 : FcLB (evalCNF [[9, 17], [9, 18], [14, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_996 : FcLB (evalCNF [[9, 17], [9, 18], [11, 15], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_971 s_M8_rim_p_995

theorem s_M8_rim_p_997 : FcLB (evalCNF [[9, 17], [9, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_998 : FcLB (evalCNF [[12], [9, 17], [9, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_997

theorem s_M8_rim_p_999 : FcLB (evalCNF [[9, 17], [9, 18], [12, 17], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
