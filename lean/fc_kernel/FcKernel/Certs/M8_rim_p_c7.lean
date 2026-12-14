import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3
import FcKernel.Certs.M8_rim_p_c4
import FcKernel.Certs.M8_rim_p_c5
import FcKernel.Certs.M8_rim_p_c6

namespace FcKernel.Certs

theorem s_M8_rim_p_1750 : FcLB (evalCNF [[9, 10], [11, 12], [12, 17], [14, 15], [8, 9, 17], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1695

theorem s_M8_rim_p_1751 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [12, 17], [14, 15], [8, 9, 17], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1750

theorem s_M8_rim_p_1752 : FcLB (evalCNF [[9, 10], [14, 15], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1753 : FcLB (evalCNF [[9, 10], [14, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1731

theorem s_M8_rim_p_1754 : FcLB (evalCNF [[11], [9, 10], [14, 15]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1753

theorem s_M8_rim_p_1755 : FcLB (evalCNF [[11, 12], [14, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1734

theorem s_M8_rim_p_1756 : FcLB (evalCNF [[10], [11, 12], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1755

theorem s_M8_rim_p_1757 : FcLB (evalCNF [[10], [14, 15]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1185

theorem s_M8_rim_p_1758 : FcLB (evalCNF [[10], [11], [14, 15]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1757

theorem s_M8_rim_p_1759 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1752 s_M8_rim_p_1472 s_M8_rim_p_1754 s_M8_rim_p_1756 s_M8_rim_p_1758

theorem s_M8_rim_p_1760 : FcLB (evalCNF [[8], [9, 10], [11, 12], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1759

theorem s_M8_rim_p_1761 : FcLB (evalCNF [[8, 9], [9, 10], [11, 12], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1759

theorem s_M8_rim_p_1762 : FcLB (evalCNF [[1, 8], [8, 9], [9, 10], [11, 12], [14, 15], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1760 s_M8_rim_p_1761

theorem s_M8_rim_p_1763 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [14, 15], [8, 9, 17], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1762

theorem s_M8_rim_p_1764 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 13 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1751 s_M8_rim_p_1763

theorem s_M8_rim_p_1765 : FcLB (evalCNF [[1, 8], [11, 12], [14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1764

theorem s_M8_rim_p_1766 : FcLB (evalCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1765

theorem s_M8_rim_p_1767 : FcLB (evalCNF [[11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 16 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_983

theorem s_M8_rim_p_1768 : FcLB (evalCNF [[9, 17], [14, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1769 : FcLB (evalCNF [[10, 15], [14, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1770 : FcLB (evalCNF [[9, 17], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_642

theorem s_M8_rim_p_1771 : FcLB (evalCNF [[10], [9, 17], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1770

theorem s_M8_rim_p_1772 : FcLB (evalCNF [[10, 15], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_645

theorem s_M8_rim_p_1773 : FcLB (evalCNF [[9], [10, 15], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1772

theorem s_M8_rim_p_1774 : FcLB (evalCNF [[14, 18]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_71

theorem s_M8_rim_p_1775 : FcLB (evalCNF [[9], [14, 18]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1774

theorem s_M8_rim_p_1776 : FcLB (evalCNF [[9], [10], [14, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1775

theorem s_M8_rim_p_1777 : FcLB (evalCNF [[9, 17], [10, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1768 s_M8_rim_p_1769 s_M8_rim_p_1771 s_M8_rim_p_1773 s_M8_rim_p_1776

theorem s_M8_rim_p_1778 : FcLB (evalCNF [[9, 17], [10, 15], [14, 18], [0, 14, 15], [9, 10, 18]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_256 s_M8_rim_p_1777

theorem s_M8_rim_p_1779 : FcLB (evalCNF [[9, 17], [10, 15], [0, 14, 15], [7, 14, 18], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1778

theorem s_M8_rim_p_1780 : FcLB (evalCNF [[10, 15], [0, 14, 15], [7, 14, 18], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1779

theorem s_M8_rim_p_1781 : FcLB (evalCNF [[1, 8], [10, 15], [0, 14, 15], [7, 14, 18], [8, 9, 17], [9, 10, 18]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1780

theorem s_M8_rim_p_1782 : FcLB (evalCNF [[1, 8], [10, 15], [0, 14, 15], [8, 9, 17], [9, 10, 18], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1781

theorem s_M8_rim_p_1783 : FcLB (evalCNF [[12], [1, 8], [10, 15], [0, 14, 15], [8, 9, 17], [9, 10, 18], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1782

theorem s_M8_rim_p_1784 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]]) 7 :=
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
  cnf_first_gate (vs := [10, 11, 12, 13, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_859 rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_631)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1594 rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_859 rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_631)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_859 rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_631)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1594 rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1595 rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_856 rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1594 rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1594 rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_429)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1595 rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1785 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [13, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1784

theorem s_M8_rim_p_1786 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1785

theorem s_M8_rim_p_1787 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [0, 14, 15], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1468 s_M8_rim_p_1786

theorem s_M8_rim_p_1788 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [0, 14, 15], [10, 11, 15], [7, 13, 14, 18]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1787

theorem s_M8_rim_p_1789 : FcLB (evalCNF [[11, 12], [12, 13], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1788

theorem s_M8_rim_p_1790 : FcLB (evalCNF [[11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1789

theorem s_M8_rim_p_1791 : FcLB (evalCNF [[8], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1790

theorem s_M8_rim_p_1792 : FcLB (evalCNF [[9, 17], [11, 12], [14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1661

theorem s_M8_rim_p_1793 : FcLB (evalCNF [[10, 18], [14, 15], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1794 : FcLB (evalCNF [[11], [10, 18], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1793

theorem s_M8_rim_p_1795 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1794 s_M8_rim_p_1161

theorem s_M8_rim_p_1796 : FcLB (evalCNF [[10, 18], [11, 12], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1797 : FcLB (evalCNF [[10, 18], [11, 12]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_540

theorem s_M8_rim_p_1798 : FcLB (evalCNF [[15], [10, 18], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1797

theorem s_M8_rim_p_1799 : FcLB (evalCNF [[10], [14, 15]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1017

theorem s_M8_rim_p_1800 : FcLB (evalCNF [[10, 18], [14, 15]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1799

theorem s_M8_rim_p_1801 : FcLB (evalCNF [[11], [10, 18], [14, 15]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1800

theorem s_M8_rim_p_1802 : FcLB (evalCNF [[11], [15], [10, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1148

theorem s_M8_rim_p_1803 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1796 s_M8_rim_p_1141 s_M8_rim_p_1798 s_M8_rim_p_1801 s_M8_rim_p_1802

theorem s_M8_rim_p_1804 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1795 s_M8_rim_p_1803

theorem s_M8_rim_p_1805 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1180 s_M8_rim_p_1804

theorem s_M8_rim_p_1806 : FcLB (evalCNF [[11, 12], [14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1805

theorem s_M8_rim_p_1807 : FcLB (evalCNF [[11, 12], [14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1792 s_M8_rim_p_1806

theorem s_M8_rim_p_1808 : FcLB (evalCNF [[11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1807

theorem s_M8_rim_p_1809 : FcLB (evalCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 16 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1808

theorem s_M8_rim_p_1810 : FcLB (evalCNF [[11, 12], [14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1807

theorem s_M8_rim_p_1811 : FcLB (evalCNF [[1, 8], [11, 12], [14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 16 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1810

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_1812 : FcLB (evalCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 18 :=
  have hn : isNormCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 0 false = [[1, 8], [11, 12], [14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_0 : isNormCNF [[1, 8], [11, 12], [14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_0 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 0 true = [[1, 8], [11, 12], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_0 : isNormCNF [[1, 8], [11, 12], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_1 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 1 false = [[8], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_1 : isNormCNF [[8], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_1 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 1 true = [[11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_1 : isNormCNF [[11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_7 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 7 false = [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_7 : isNormCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_7 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 7 true = [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17]] := rfl
  have hn1_7 : isNormCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 8 false = [[1], [9, 17], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[1], [9, 17], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 8 true = [[11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 9 false = [[1, 8], [8, 17], [10, 18], [11, 12], [0, 14, 15], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[1, 8], [8, 17], [10, 18], [11, 12], [0, 14, 15], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 9 true = [[1, 8], [11, 12], [0, 14, 15], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[1, 8], [11, 12], [0, 14, 15], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 10 false = [[1, 8], [9, 18], [11, 12], [11, 15], [0, 14, 15], [8, 9, 17], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[1, 8], [9, 18], [11, 12], [11, 15], [0, 14, 15], [8, 9, 17], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 10 true = [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 11 false = [[12], [1, 8], [10, 15], [0, 14, 15], [8, 9, 17], [9, 10, 18], [7, 13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 8], [10, 15], [0, 14, 15], [8, 9, 17], [9, 10, 18], [7, 13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 11 true = [[1, 8], [0, 14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[1, 8], [0, 14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 12 false = [[11], [1, 8], [13, 17], [0, 14, 15], [8, 9, 17], [9, 10, 18], [7, 13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [1, 8], [13, 17], [0, 14, 15], [8, 9, 17], [9, 10, 18], [7, 13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 12 true = [[1, 8], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[1, 8], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 13 false = [[1, 8], [11, 12], [12, 17], [0, 14, 15], [7, 14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_13 : isNormCNF [[1, 8], [11, 12], [12, 17], [0, 14, 15], [7, 14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 13 true = [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15]] := rfl
  have hn1_13 : isNormCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_14 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 14 false = [[0, 15], [1, 8], [11, 12], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[0, 15], [1, 8], [11, 12], [7, 13, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 14 true = [[1, 8], [11, 12], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 8], [11, 12], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 15 false = [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_15 : isNormCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_15 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 15 true = [[1, 8], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[1, 8], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 17 false = [[1, 8], [8, 9], [11, 12], [12, 13], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]] := rfl
  have hr1_17 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 17 true = [[1, 8], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[1, 8], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 18 false = [[1, 8], [9, 10], [11, 12], [0, 14, 15], [7, 13, 14], [8, 9, 17], [10, 11, 15], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[1, 8], [9, 10], [11, 12], [0, 14, 15], [7, 13, 14], [8, 9, 17], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] 18 true = [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [0, 1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749) (fg_km4 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749) (fg_km4 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km2_d2 hn hn1_0 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1811) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1749)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_M8_rim_p_1767)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km2_d2 hn hn1_1 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km2_d2 hn hn1_1 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km1_d2 hn hn1_18 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km2_d2 hn hn1_1 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km1_d2 hn hn1_18 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1767)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn0_15 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr0_7 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km2_d2 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr1_7 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_1809) (fg_km1_d2 hn hn0_18 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1766) (fg_km4 hn hn1_7 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_984)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_984)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km3 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km3 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_984)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_984)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_984)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km3 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_984)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_984) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km4 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km3 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km4 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1485) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km3 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km3 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1138) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1783 rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km5 hn hn1_12 hr0_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1783 rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km4 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km4 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km4 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km4 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1443)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km4 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km4 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km4 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km4 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km4 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1722) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km4 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km4 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1746) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1652) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1332) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1196)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1813 : FcLB (evalCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17], [7, 13, 14, 18]]) 19 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1812

theorem s_M8_rim_p_1814 : FcLB (evalCNF [[1, 8], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17], [6, 12, 13, 17], [7, 13, 14, 18]]) 20 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1813

theorem s_M8_rim_p_1815 : FcLB (evalCNF [[1, 8], [11, 12], [0, 14, 15], [10, 11, 15], [2, 8, 9, 17], [3, 9, 10, 18], [6, 12, 13, 17], [7, 13, 14, 18]]) 21 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1814

theorem s_M8_rim_p_1816 : FcLB (evalCNF [[11, 12], [14, 15], [2, 9, 17], [9, 10, 18], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1792 s_M8_rim_p_1806

theorem s_M8_rim_p_1817 : FcLB (evalCNF [[11, 12], [14, 15], [2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1816

theorem s_M8_rim_p_1818 : FcLB (evalCNF [[14, 15], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 16 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1817

theorem s_M8_rim_p_1819 : FcLB (evalCNF [[1, 16], [14, 15], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 17 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1818

theorem s_M8_rim_p_1820 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]]) 7 :=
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
  have hn1_12 : isNormCNF [[9, 10], [9, 17], [10, 11]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 17 false = [[9], [12], [10, 11]] := rfl
  have hn0_17 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 17 true = [[9, 10], [10, 11], [11, 12]] := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_576 rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_574) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_571)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1576 rfl (le_of_ble rfl) s_M8_rim_p_1573) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1573) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1573)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_576 rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_571)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_575 rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_571) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1576 rfl (le_of_ble rfl) s_M8_rim_p_1573) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1573) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_574) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1573)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1575 rfl (le_of_ble rfl) s_M8_rim_p_574) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_574) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_574)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_575 rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_574) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1576 rfl (le_of_ble rfl) s_M8_rim_p_1573) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1573) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1573)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_575 rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1573) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_575 rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_573)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1821 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1820

theorem s_M8_rim_p_1822 : FcLB (evalCNF [[9, 17], [10, 11], [12, 17], [9, 10, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1821

theorem s_M8_rim_p_1823 : FcLB (evalCNF [[1, 16], [9, 17], [10, 11], [12, 17], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1822

theorem s_M8_rim_p_1824 : FcLB (evalCNF [[1, 16], [9, 17], [10, 11], [12, 17], [14, 18], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1823

theorem s_M8_rim_p_1825 : FcLB (evalCNF [[1, 16], [10, 11], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1826 : FcLB (evalCNF [[1, 16], [12, 17], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1827 : FcLB (evalCNF [[16], [10, 11]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_485

theorem s_M8_rim_p_1828 : FcLB (evalCNF [[1, 16], [10, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1827

theorem s_M8_rim_p_1829 : FcLB (evalCNF [[12], [1, 16], [10, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1828

theorem s_M8_rim_p_1830 : FcLB (evalCNF [[16], [12, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1049

theorem s_M8_rim_p_1831 : FcLB (evalCNF [[1, 16], [12, 17]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1830

theorem s_M8_rim_p_1832 : FcLB (evalCNF [[11], [1, 16], [12, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1831

theorem s_M8_rim_p_1833 : FcLB (evalCNF [[16]]) 0 :=
  cnf_triv [[16]]

theorem s_M8_rim_p_1834 : FcLB (evalCNF [[1, 16]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1833

theorem s_M8_rim_p_1835 : FcLB (evalCNF [[11], [1, 16]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1834

theorem s_M8_rim_p_1836 : FcLB (evalCNF [[11], [12], [1, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1835

theorem s_M8_rim_p_1837 : FcLB (evalCNF [[1, 16], [10, 11], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1825 s_M8_rim_p_1826 s_M8_rim_p_1829 s_M8_rim_p_1832 s_M8_rim_p_1836

theorem s_M8_rim_p_1838 : FcLB (evalCNF [[18], [1, 16], [10, 11], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1837

theorem s_M8_rim_p_1839 : FcLB (evalCNF [[1, 16], [10, 11], [10, 18], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1837

theorem s_M8_rim_p_1840 : FcLB (evalCNF [[1, 16], [10, 11], [10, 18], [12, 17], [14, 18], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1838 s_M8_rim_p_1839

theorem s_M8_rim_p_1841 : FcLB (evalCNF [[1, 16], [10, 11], [12, 17], [14, 18], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1840

theorem s_M8_rim_p_1842 : FcLB (evalCNF [[1, 16], [10, 11], [12, 17], [14, 18], [2, 9, 17], [9, 10, 18], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1824 s_M8_rim_p_1841

theorem s_M8_rim_p_1843 : FcLB (evalCNF [[1, 16], [10, 11], [12, 17], [14, 18], [2, 9, 17], [11, 12, 16], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1842

theorem s_M8_rim_p_1844 : FcLB (evalCNF [[1, 16], [12, 17], [14, 18], [2, 9, 17], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18]]) 15 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1843

theorem s_M8_rim_p_1845 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]]) 7 :=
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
  have hn1_12 : isNormCNF [[10, 11], [10, 18], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 13 false = [[12], [18], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 13 true = [[10, 11], [10, 18], [11, 12]] := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 18 false = [[10], [13], [11, 12]] := rfl
  have hn0_18 : isNormCNF [[10], [13], [11, 12]] = true := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 18 true = [[10, 11], [11, 12], [12, 13]] := rfl
  have hn1_18 : isNormCNF [[10, 11], [11, 12], [12, 13]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1597 rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1596 rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_537)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_538 rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_541 rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1597 rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_538 rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1597 rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_538 rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_536)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_541 rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_533) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_538 rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_536) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_536)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1846 : FcLB (evalCNF [[10, 11], [10, 18], [12, 13], [13, 18], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1845

theorem s_M8_rim_p_1847 : FcLB (evalCNF [[10, 11], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1846

theorem s_M8_rim_p_1848 : FcLB (evalCNF [[1, 16], [10, 11], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1847

theorem s_M8_rim_p_1849 : FcLB (evalCNF [[1, 16], [2, 9], [10, 11], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1848

theorem s_M8_rim_p_1850 : FcLB (evalCNF [[1, 16], [12, 13], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1851 : FcLB (evalCNF [[16], [12, 13]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1169

theorem s_M8_rim_p_1852 : FcLB (evalCNF [[1, 16], [12, 13]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1851

theorem s_M8_rim_p_1853 : FcLB (evalCNF [[11], [1, 16], [12, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1852

theorem s_M8_rim_p_1854 : FcLB (evalCNF [[1, 16], [10, 11], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1825 s_M8_rim_p_1850 s_M8_rim_p_1829 s_M8_rim_p_1853 s_M8_rim_p_1836

theorem s_M8_rim_p_1855 : FcLB (evalCNF [[9], [1, 16], [10, 11], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1854

theorem s_M8_rim_p_1856 : FcLB (evalCNF [[1, 16], [9, 10], [10, 11], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1854

theorem s_M8_rim_p_1857 : FcLB (evalCNF [[1, 16], [2, 9], [9, 10], [10, 11], [12, 13], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1855 s_M8_rim_p_1856

theorem s_M8_rim_p_1858 : FcLB (evalCNF [[1, 16], [2, 9], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1857

theorem s_M8_rim_p_1859 : FcLB (evalCNF [[1, 16], [2, 9], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 13 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1849 s_M8_rim_p_1858

theorem s_M8_rim_p_1860 : FcLB (evalCNF [[1, 16], [2, 9], [10, 11], [12, 13], [11, 12, 16], [13, 14, 18], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1859

theorem s_M8_rim_p_1861 : FcLB (evalCNF [[1, 16], [2, 9], [12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18], [3, 9, 10, 18]]) 15 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1860

theorem s_M8_rim_p_1862 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1580

theorem s_M8_rim_p_1863 : FcLB (evalCNF [[10, 11], [11, 12], [2, 9, 17], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1862

theorem s_M8_rim_p_1864 : FcLB (evalCNF [[11, 12], [2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1863

theorem s_M8_rim_p_1865 : FcLB (evalCNF [[1], [11, 12], [2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1864

theorem s_M8_rim_p_1866 : FcLB (evalCNF [[2, 17], [13, 18], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1867 : FcLB (evalCNF [[2, 17], [12, 16], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1868 : FcLB (evalCNF [[17], [13, 18]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_88

theorem s_M8_rim_p_1869 : FcLB (evalCNF [[2, 17], [13, 18]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1868

theorem s_M8_rim_p_1870 : FcLB (evalCNF [[12], [2, 17], [13, 18]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1869

theorem s_M8_rim_p_1871 : FcLB (evalCNF [[12, 16]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1833

theorem s_M8_rim_p_1872 : FcLB (evalCNF [[17], [12, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1871

theorem s_M8_rim_p_1873 : FcLB (evalCNF [[2, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1872

theorem s_M8_rim_p_1874 : FcLB (evalCNF [[13], [2, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1873

theorem s_M8_rim_p_1875 : FcLB (evalCNF [[2, 17]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_66

theorem s_M8_rim_p_1876 : FcLB (evalCNF [[13], [2, 17]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1875

theorem s_M8_rim_p_1877 : FcLB (evalCNF [[12], [13], [2, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1876

theorem s_M8_rim_p_1878 : FcLB (evalCNF [[2, 17], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1866 s_M8_rim_p_1867 s_M8_rim_p_1870 s_M8_rim_p_1874 s_M8_rim_p_1877

theorem s_M8_rim_p_1879 : FcLB (evalCNF [[10], [2, 17], [12, 16], [13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1878

theorem s_M8_rim_p_1880 : FcLB (evalCNF [[2, 17], [10, 18], [12, 16], [13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1878

theorem s_M8_rim_p_1881 : FcLB (evalCNF [[2, 17], [10, 15], [10, 18], [12, 16], [13, 18], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1879 s_M8_rim_p_1880

theorem s_M8_rim_p_1882 : FcLB (evalCNF [[2, 17], [10, 15], [10, 18], [12, 16], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1881

theorem s_M8_rim_p_1883 : FcLB (evalCNF [[9, 10], [10, 15], [12, 16], [13, 14], [2, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_338

theorem s_M8_rim_p_1884 : FcLB (evalCNF [[10, 15], [12, 16], [12, 17], [14, 18], [2, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_324

theorem s_M8_rim_p_1885 : FcLB (evalCNF [[2, 9], [10, 15], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1886 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_M8_rim_p_1887 : FcLB (evalCNF [[2, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1886

theorem s_M8_rim_p_1888 : FcLB (evalCNF [[10], [2, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1887

theorem s_M8_rim_p_1889 : FcLB (evalCNF [[2, 9], [10, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1888

theorem s_M8_rim_p_1890 : FcLB (evalCNF [[18], [2, 9], [10, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1889

theorem s_M8_rim_p_1891 : FcLB (evalCNF [[2, 9], [10, 15], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_394 s_M8_rim_p_1885 s_M8_rim_p_397 s_M8_rim_p_1890 s_M8_rim_p_402

theorem s_M8_rim_p_1892 : FcLB (evalCNF [[12], [2, 9], [10, 15], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1891

theorem s_M8_rim_p_1893 : FcLB (evalCNF [[2, 9], [10, 15], [12, 13], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1891

theorem s_M8_rim_p_1894 : FcLB (evalCNF [[2, 9], [10, 15], [12, 13], [12, 16], [13, 18], [9, 10, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1892 s_M8_rim_p_1893

theorem s_M8_rim_p_1895 : FcLB (evalCNF [[2, 9], [10, 15], [12, 13], [12, 16], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1894

theorem s_M8_rim_p_1896 : FcLB (evalCNF [[10], [14, 18]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1774

theorem s_M8_rim_p_1897 : FcLB (evalCNF [[10, 15], [14, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1896

theorem s_M8_rim_p_1898 : FcLB (evalCNF [[9], [10, 15], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1897

theorem s_M8_rim_p_1899 : FcLB (evalCNF [[2, 9], [10, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_312 s_M8_rim_p_1885 s_M8_rim_p_1898 s_M8_rim_p_1890 s_M8_rim_p_402

theorem s_M8_rim_p_1900 : FcLB (evalCNF [[10, 15], [14, 18], [2, 9, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1899

theorem s_M8_rim_p_1901 : FcLB (evalCNF [[10, 15], [2, 9, 17], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1900

theorem s_M8_rim_p_1902 : FcLB (evalCNF [[9, 18], [13, 17], [2, 9, 17], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_388 s_M8_rim_p_389

theorem s_M8_rim_p_1903 : FcLB (evalCNF [[13, 17], [2, 9, 17], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1902

theorem s_M8_rim_p_1904 : FcLB (evalCNF [[10, 15], [13, 17], [2, 9, 17], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1903

theorem s_M8_rim_p_1905 : FcLB (evalCNF [[16], [10, 15], [13, 17], [2, 9, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1904

theorem s_M8_rim_p_1906 : FcLB (evalCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_240

theorem s_M8_rim_p_1907 : FcLB (evalCNF [[10, 15], [13, 18], [2, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_97

theorem s_M8_rim_p_1908 : FcLB (evalCNF [[10, 15], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1907

theorem s_M8_rim_p_1909 : FcLB (evalCNF [[10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_128

theorem s_M8_rim_p_1910 : FcLB (evalCNF [[12, 16], [13, 18], [2, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_377

theorem s_M8_rim_p_1911 : FcLB (evalCNF [[12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1910

theorem s_M8_rim_p_1912 : FcLB (evalCNF [[9, 18], [13, 17], [2, 9, 17], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_261 s_M8_rim_p_362

theorem s_M8_rim_p_1913 : FcLB (evalCNF [[9, 18], [2, 9, 17], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1912

theorem s_M8_rim_p_1914 : FcLB (evalCNF [[9, 18], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1913

theorem s_M8_rim_p_1915 : FcLB (evalCNF [[15], [9, 18], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1914

theorem s_M8_rim_p_1916 : FcLB (evalCNF [[2, 17], [12, 16], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1917 : FcLB (evalCNF [[2, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1886

theorem s_M8_rim_p_1918 : FcLB (evalCNF [[12], [2, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1917

theorem s_M8_rim_p_1919 : FcLB (evalCNF [[2, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1918

theorem s_M8_rim_p_1920 : FcLB (evalCNF [[13], [2, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1919

theorem s_M8_rim_p_1921 : FcLB (evalCNF [[2, 17], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_340 s_M8_rim_p_1916 s_M8_rim_p_343 s_M8_rim_p_1920 s_M8_rim_p_349

theorem s_M8_rim_p_1922 : FcLB (evalCNF [[12, 16], [13, 18], [2, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1921

theorem s_M8_rim_p_1923 : FcLB (evalCNF [[12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1922

theorem s_M8_rim_p_1924 : FcLB (evalCNF [[10], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1923

theorem s_M8_rim_p_1925 : FcLB (evalCNF [[10, 15], [13, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_606

theorem s_M8_rim_p_1926 : FcLB (evalCNF [[9], [10, 15], [13, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1925

theorem s_M8_rim_p_1927 : FcLB (evalCNF [[9, 17], [10, 15], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_311 s_M8_rim_p_394 s_M8_rim_p_314 s_M8_rim_p_1926 s_M8_rim_p_320

theorem s_M8_rim_p_1928 : FcLB (evalCNF [[9, 17], [10, 15], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1927

theorem s_M8_rim_p_1929 : FcLB (evalCNF [[10, 15], [2, 9, 17], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1928

theorem s_M8_rim_p_1930 : FcLB (evalCNF [[12], [10, 15], [2, 9, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1929

theorem s_M8_rim_p_1931 : FcLB (evalCNF [[10, 15], [12, 16], [13, 18], [2, 9, 17], [9, 10, 18], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1910

theorem s_M8_rim_p_1932 : FcLB (evalCNF [[9, 17], [10, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_691

theorem s_M8_rim_p_1933 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1932

theorem s_M8_rim_p_1934 : FcLB (evalCNF [[9, 17], [12, 16], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_335

theorem s_M8_rim_p_1935 : FcLB (evalCNF [[12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1934

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_1936 : FcLB (evalCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 13 :=
  have hn : isNormCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_2 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 2 false = [[9, 17], [10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_2 : isNormCNF [[9, 17], [10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_2 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 2 true = [[10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_2 : isNormCNF [[10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 false = [[2, 17], [10, 15], [10, 18], [12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[2, 17], [10, 15], [10, 18], [12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 true = [[10, 15], [12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[10, 15], [12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 false = [[15], [9, 18], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[15], [9, 18], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 true = [[12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 false = [[16], [10, 15], [13, 17], [2, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[16], [10, 15], [13, 17], [2, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 true = [[10, 15], [2, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[10, 15], [2, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 false = [[10, 15], [12, 16], [12, 17], [14, 18], [2, 9, 17], [9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[10, 15], [12, 16], [12, 17], [14, 18], [2, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 true = [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_14 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 false = [[10, 15], [12, 16], [13, 18], [2, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[10, 15], [12, 16], [13, 18], [2, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 true = [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 15 false = [[10], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_15 : isNormCNF [[10], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_15 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 15 true = [[12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 16 false = [[12], [10, 15], [2, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[12], [10, 15], [2, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 16 true = [[10, 15], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hr0_17 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 false = [[2, 9], [10, 15], [12, 13], [12, 16], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[2, 9], [10, 15], [12, 13], [12, 16], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 true = [[10, 15], [12, 16], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[10, 15], [12, 16], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 false = [[9, 10], [10, 15], [12, 16], [13, 14], [2, 9, 17], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[9, 10], [10, 15], [12, 16], [13, 14], [2, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[10, 15], [12, 16], [2, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 true = [[10, 15], [12, 16], [2, 9, 17], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[10, 15], [12, 16], [2, 9, 17], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [2, 9, 10, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_1933) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1933) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1933) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1909) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1933) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1933) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1909) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1909)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1933) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1909)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km2_d2 hn hn0_2 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km2_d2 hn hn1_2 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1924) (fg_km2_d2 hn hn0_2 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1911) (fg_km2_d2 hn hn1_2 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1924) (fg_km2_d2 hn hn1_2 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn0_2 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908) (fg_km2_d2 hn hn1_2 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn1_2 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1933) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_1933) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1909) (fg_km4 hn hn1_2 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1895)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km1_d2 hn hn1_18 hr0_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1933) (fg_km2_d2 hn hn1_2 hr1_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km1_d2 hn hn1_18 hr1_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1909)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1915) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1905) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1924) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1895) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1882)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1905) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1915) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1905) (fg_km6 hn hn1_10 hr1_10 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1901 rfl (le_of_ble rfl) s_M8_rim_p_1905)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1915) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1924) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1911) (fg_km5 hn hn0_15 hr1_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1935 rfl (le_of_ble rfl) s_M8_rim_p_1915) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_M8_rim_p_1911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1915) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1915) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1895) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1895)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1915) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1905) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1924) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1911) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1924) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908) (fg_km5 hn hn0_16 hr1_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1901 rfl (le_of_ble rfl) s_M8_rim_p_1905) (fg_km2_d1 hn hr1_16 rfl (le_of_ble rfl) s_M8_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1905) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1905) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1895) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1895)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1905) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km4 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1924) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1895) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1884)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km1_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rim_p_1931) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1906) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1924) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1924) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1911) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1924) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1911)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1930) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1908)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1895) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883) (fg_km4 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1883)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1937 : FcLB (evalCNF [[10, 15], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1936

theorem s_M8_rim_p_1938 : FcLB (evalCNF [[1, 16], [10, 15], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1937

theorem s_M8_rim_p_1939 : FcLB (evalCNF [[10, 11], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1846

theorem s_M8_rim_p_1940 : FcLB (evalCNF [[1, 16], [10, 11], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1939

theorem s_M8_rim_p_1941 : FcLB (evalCNF [[1, 16], [2, 17], [10, 11], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1940

theorem s_M8_rim_p_1942 : FcLB (evalCNF [[1, 16], [10, 11], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1854

theorem s_M8_rim_p_1943 : FcLB (evalCNF [[1, 16], [2, 17], [10, 11], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1942

theorem s_M8_rim_p_1944 : FcLB (evalCNF [[1, 16], [10, 11], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1837

theorem s_M8_rim_p_1945 : FcLB (evalCNF [[1, 16], [10, 11], [13, 18], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1944

theorem s_M8_rim_p_1946 : FcLB (evalCNF [[17], [1, 16], [10, 11], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1825

theorem s_M8_rim_p_1947 : FcLB (evalCNF [[1, 16], [2, 17], [10, 11], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1946

theorem s_M8_rim_p_1948 : FcLB (evalCNF [[13], [1, 16], [2, 17], [10, 11], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1947

theorem s_M8_rim_p_1949 : FcLB (evalCNF [[18], [1, 16], [10, 11], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1825

theorem s_M8_rim_p_1950 : FcLB (evalCNF [[1, 16], [10, 11], [13, 18], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1949

theorem s_M8_rim_p_1951 : FcLB (evalCNF [[17], [1, 16], [10, 11], [13, 18], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1950

theorem s_M8_rim_p_1952 : FcLB (evalCNF [[1, 16], [10, 11], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1953 : FcLB (evalCNF [[13], [1, 16], [10, 11], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1952

theorem s_M8_rim_p_1954 : FcLB (evalCNF [[13], [17], [1, 16], [10, 11], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1953

theorem s_M8_rim_p_1955 : FcLB (evalCNF [[1, 16], [2, 17], [10, 11], [13, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1943 s_M8_rim_p_1945 s_M8_rim_p_1948 s_M8_rim_p_1951 s_M8_rim_p_1954

theorem s_M8_rim_p_1956 : FcLB (evalCNF [[1, 16], [2, 17], [10, 11], [13, 18], [3, 10, 18], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1941 s_M8_rim_p_1955

theorem s_M8_rim_p_1957 : FcLB (evalCNF [[1, 16], [2, 17], [10, 11], [3, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1956

theorem s_M8_rim_p_1958 : FcLB (evalCNF [[1, 16], [2, 17], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1957

theorem s_M8_rim_p_1959 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1578

theorem s_M8_rim_p_1960 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [13, 14], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1959

theorem s_M8_rim_p_1961 : FcLB (evalCNF [[1, 16], [9, 10], [9, 17], [10, 11], [13, 14], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1960

theorem s_M8_rim_p_1962 : FcLB (evalCNF [[9, 17], [13, 14], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1258

theorem s_M8_rim_p_1963 : FcLB (evalCNF [[1, 16], [9, 17], [13, 14], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1962

theorem s_M8_rim_p_1964 : FcLB (evalCNF [[12, 16], [13, 14], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1965 : FcLB (evalCNF [[13], [12, 16]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1871

theorem s_M8_rim_p_1966 : FcLB (evalCNF [[12, 16], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1965

theorem s_M8_rim_p_1967 : FcLB (evalCNF [[17], [12, 16], [13, 14]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1966

theorem s_M8_rim_p_1968 : FcLB (evalCNF [[9, 17], [12, 16], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1248 s_M8_rim_p_1964 s_M8_rim_p_1252 s_M8_rim_p_1967 s_M8_rim_p_1257

theorem s_M8_rim_p_1969 : FcLB (evalCNF [[9, 17], [13, 14], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1968

theorem s_M8_rim_p_1970 : FcLB (evalCNF [[9, 17], [10, 11], [13, 14], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1969

theorem s_M8_rim_p_1971 : FcLB (evalCNF [[16], [9, 17], [13, 14], [12, 13, 17]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1248

theorem s_M8_rim_p_1972 : FcLB (evalCNF [[1, 16], [9, 17], [13, 14], [12, 13, 17]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1971

theorem s_M8_rim_p_1973 : FcLB (evalCNF [[11], [1, 16], [9, 17], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1972

theorem s_M8_rim_p_1974 : FcLB (evalCNF [[10], [9, 17], [13, 14], [12, 13, 17]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1248

theorem s_M8_rim_p_1975 : FcLB (evalCNF [[9, 17], [10, 11], [13, 14], [12, 13, 17]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1974

theorem s_M8_rim_p_1976 : FcLB (evalCNF [[16], [9, 17], [10, 11], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1975

theorem s_M8_rim_p_1977 : FcLB (evalCNF [[9, 17], [13, 14], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1978 : FcLB (evalCNF [[11], [9, 17], [13, 14], [12, 13, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1977

theorem s_M8_rim_p_1979 : FcLB (evalCNF [[11], [16], [9, 17], [13, 14], [12, 13, 17]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1978

theorem s_M8_rim_p_1980 : FcLB (evalCNF [[1, 16], [9, 17], [10, 11], [13, 14], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1963 s_M8_rim_p_1970 s_M8_rim_p_1973 s_M8_rim_p_1976 s_M8_rim_p_1979

theorem s_M8_rim_p_1981 : FcLB (evalCNF [[1, 16], [9, 17], [10, 11], [13, 14], [3, 9, 10], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1961 s_M8_rim_p_1980

theorem s_M8_rim_p_1982 : FcLB (evalCNF [[1, 16], [9, 17], [13, 14], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1981

theorem s_M8_rim_p_1983 : FcLB (evalCNF [[1, 16], [13, 14], [2, 9, 17], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1982

theorem s_M8_rim_p_1984 : FcLB (evalCNF [[9, 17], [9, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_918

theorem s_M8_rim_p_1985 : FcLB (evalCNF [[1, 16], [9, 17], [9, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1984

theorem s_M8_rim_p_1986 : FcLB (evalCNF [[9, 17], [9, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_198

theorem s_M8_rim_p_1987 : FcLB (evalCNF [[9, 17], [9, 18], [11, 15], [13, 18], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1986

theorem s_M8_rim_p_1988 : FcLB (evalCNF [[16], [9, 17], [9, 18], [13, 18], [12, 13, 17]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_197

theorem s_M8_rim_p_1989 : FcLB (evalCNF [[1, 16], [9, 17], [9, 18], [13, 18], [12, 13, 17]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1988

theorem s_M8_rim_p_1990 : FcLB (evalCNF [[11], [1, 16], [9, 17], [9, 18], [13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1989

theorem s_M8_rim_p_1991 : FcLB (evalCNF [[9, 17], [9, 18], [11, 15], [13, 18], [12, 13, 17]]) 7 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_629

theorem s_M8_rim_p_1992 : FcLB (evalCNF [[16], [9, 17], [9, 18], [11, 15], [13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1991

theorem s_M8_rim_p_1993 : FcLB (evalCNF [[11], [16], [9, 17], [9, 18], [13, 18], [12, 13, 17]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1988

theorem s_M8_rim_p_1994 : FcLB (evalCNF [[1, 16], [9, 17], [9, 18], [11, 15], [13, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1985 s_M8_rim_p_1987 s_M8_rim_p_1990 s_M8_rim_p_1992 s_M8_rim_p_1993

theorem s_M8_rim_p_1995 : FcLB (evalCNF [[1, 16], [11, 15], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1996 : FcLB (evalCNF [[11, 15], [12, 17], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1997 : FcLB (evalCNF [[1, 16], [11, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1835

theorem s_M8_rim_p_1998 : FcLB (evalCNF [[12], [1, 16], [11, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1997

theorem s_M8_rim_p_1999 : FcLB (evalCNF [[11], [12, 17]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1049

end FcKernel.Certs
