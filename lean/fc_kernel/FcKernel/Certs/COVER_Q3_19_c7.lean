import FcKernel.DagDescent
import FcKernel.Certs.COVER_Q3_19_c0
import FcKernel.Certs.COVER_Q3_19_c1
import FcKernel.Certs.COVER_Q3_19_c2
import FcKernel.Certs.COVER_Q3_19_c3
import FcKernel.Certs.COVER_Q3_19_c4
import FcKernel.Certs.COVER_Q3_19_c5
import FcKernel.Certs.COVER_Q3_19_c6

namespace FcKernel.Certs

theorem s_COVER_Q3_19_1750 : FcLB (evalCNF [[1, 6], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1751 : FcLB (evalCNF [[1], [10, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_75

theorem s_COVER_Q3_19_1752 : FcLB (evalCNF [[1, 6], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1751

theorem s_COVER_Q3_19_1753 : FcLB (evalCNF [[9], [1, 6], [10, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1752

theorem s_COVER_Q3_19_1754 : FcLB (evalCNF [[1, 6], [8, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_804 s_COVER_Q3_19_1750 s_COVER_Q3_19_806 s_COVER_Q3_19_1753 s_COVER_Q3_19_811

theorem s_COVER_Q3_19_1755 : FcLB (evalCNF [[1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1633 s_COVER_Q3_19_1754

theorem s_COVER_Q3_19_1756 : FcLB (evalCNF [[1, 6], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1755

theorem s_COVER_Q3_19_1757 : FcLB (evalCNF [[1, 6], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1756

theorem s_COVER_Q3_19_1758 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1756

theorem s_COVER_Q3_19_1759 : FcLB (evalCNF [[3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_67

theorem s_COVER_Q3_19_1760 : FcLB (evalCNF [[3, 7], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_66

theorem s_COVER_Q3_19_1761 : FcLB (evalCNF [[1], [3, 7], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1760

theorem s_COVER_Q3_19_1762 : FcLB (evalCNF [[0, 1], [3, 7], [4, 10], [7, 10], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1144 s_COVER_Q3_19_1145

theorem s_COVER_Q3_19_1763 : FcLB (evalCNF [[0, 1], [4, 10], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1764 : FcLB (evalCNF [[0, 1], [4, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1152

theorem s_COVER_Q3_19_1765 : FcLB (evalCNF [[3], [0, 1], [4, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1764

theorem s_COVER_Q3_19_1766 : FcLB (evalCNF [[0, 1], [3, 7], [4, 10], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1147 s_COVER_Q3_19_1763 s_COVER_Q3_19_1151 s_COVER_Q3_19_1765 s_COVER_Q3_19_1155

theorem s_COVER_Q3_19_1767 : FcLB (evalCNF [[0, 1], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1762 s_COVER_Q3_19_1766

theorem s_COVER_Q3_19_1768 : FcLB (evalCNF [[9], [0, 1], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1767

theorem s_COVER_Q3_19_1769 : FcLB (evalCNF [[0, 1], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1768

theorem s_COVER_Q3_19_1770 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1755

theorem s_COVER_Q3_19_1771 : FcLB (evalCNF [[3], [0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1770

theorem s_COVER_Q3_19_1772 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1475

theorem s_COVER_Q3_19_1773 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1767

theorem s_COVER_Q3_19_1774 : FcLB (evalCNF [[9], [0, 1], [1, 6], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1773

theorem s_COVER_Q3_19_1775 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [0, 3, 4], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1695

theorem s_COVER_Q3_19_1776 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [6, 11], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1694

theorem s_COVER_Q3_19_1777 : FcLB (evalCNF [[8], [0, 1], [1, 6], [3, 7], [6, 11], [0, 3, 4], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1776

theorem s_COVER_Q3_19_1778 : FcLB (evalCNF [[0, 1], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1767

theorem s_COVER_Q3_19_1779 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1778

theorem s_COVER_Q3_19_1780 : FcLB (evalCNF [[1], [3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_663

theorem s_COVER_Q3_19_1781 : FcLB (evalCNF [[7], [0, 1], [0, 4], [1, 6], [4, 8], [8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1474

theorem s_COVER_Q3_19_1782 : FcLB (evalCNF [[7], [4, 8], [8, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1493

theorem s_COVER_Q3_19_1783 : FcLB (evalCNF [[3, 7], [4, 8], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1782 s_COVER_Q3_19_47

theorem s_COVER_Q3_19_1784 : FcLB (evalCNF [[3, 7], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1783

theorem s_COVER_Q3_19_1785 : FcLB (evalCNF [[1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1784

theorem s_COVER_Q3_19_1786 : FcLB (evalCNF [[1], [8, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_704

theorem s_COVER_Q3_19_1787 : FcLB (evalCNF [[1, 6], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1786

theorem s_COVER_Q3_19_1788 : FcLB (evalCNF [[11], [1, 6], [8, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1787

theorem s_COVER_Q3_19_1789 : FcLB (evalCNF [[1, 6], [7, 11], [8, 9], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1341 s_COVER_Q3_19_1643 s_COVER_Q3_19_1345 s_COVER_Q3_19_1788 s_COVER_Q3_19_1350

theorem s_COVER_Q3_19_1790 : FcLB (evalCNF [[1, 6], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1789

theorem s_COVER_Q3_19_1791 : FcLB (evalCNF [[0, 1], [1, 6], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1790

theorem s_COVER_Q3_19_1792 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]]) 12 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1780 s_COVER_Q3_19_1781 s_COVER_Q3_19_1785 s_COVER_Q3_19_1791 s_COVER_Q3_19_1790

theorem s_COVER_Q3_19_1793 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1622

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1794 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 false = [[1], [3, 4], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 true = [[1, 6], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 false = [[0], [6], [3, 7], [8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [3, 7], [8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 true = [[3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 false = [[7], [0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[7], [0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 true = [[0, 1], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[0, 1], [0, 3], [1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[0, 1], [1, 6], [3, 7], [8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 6], [3, 7], [8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[1], [3, 7], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[1], [3, 7], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 1], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[3], [0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[3], [0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 1], [1, 6], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 6], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[9], [0, 1], [1, 6], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 1], [1, 6], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 1], [1, 6], [3, 7], [0, 3, 4], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 6], [3, 7], [0, 3, 4], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[8], [0, 1], [1, 6], [3, 7], [6, 11], [0, 3, 4], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [1, 6], [3, 7], [6, 11], [0, 3, 4], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 1], [1, 6], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [1, 6], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[0, 1], [1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 1], [1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 1], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 1], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1757)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km4 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1772) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1774) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1775) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1777) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1779) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1759)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1476) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1758)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1772)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1774) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1777) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km3 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1623)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1769)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1772) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1772)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1772) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1772)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1772) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1772)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1772) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1772)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1774) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1774) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1775) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1774) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1774) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1775) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1774) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1774) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1775) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1775)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1777) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1777) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1779) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1779)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1777) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1777) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1779) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1779)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1793) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1795 : FcLB (evalCNF [[8, 9], [9, 11], [7, 10, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1486

theorem s_COVER_Q3_19_1796 : FcLB (evalCNF [[8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_189 s_COVER_Q3_19_1795

theorem s_COVER_Q3_19_1797 : FcLB (evalCNF [[5], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1796

theorem s_COVER_Q3_19_1798 : FcLB (evalCNF [[5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1653

theorem s_COVER_Q3_19_1799 : FcLB (evalCNF [[1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1797 s_COVER_Q3_19_1798

theorem s_COVER_Q3_19_1800 : FcLB (evalCNF [[1, 5], [8, 9], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1799

theorem s_COVER_Q3_19_1801 : FcLB (evalCNF [[8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_347

theorem s_COVER_Q3_19_1802 : FcLB (evalCNF [[0], [5], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1797

theorem s_COVER_Q3_19_1803 : FcLB (evalCNF [[5, 7], [8, 9], [9, 11], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1804 : FcLB (evalCNF [[4], [5, 7], [8, 9], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1803

theorem s_COVER_Q3_19_1805 : FcLB (evalCNF [[0], [5, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1653

theorem s_COVER_Q3_19_1806 : FcLB (evalCNF [[0, 4], [8, 9], [9, 11], [4, 8, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1807 : FcLB (evalCNF [[7], [0, 4], [8, 9], [9, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1806

theorem s_COVER_Q3_19_1808 : FcLB (evalCNF [[0, 4], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1796

theorem s_COVER_Q3_19_1809 : FcLB (evalCNF [[5], [0, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1433

theorem s_COVER_Q3_19_1810 : FcLB (evalCNF [[0, 4], [4, 10], [5, 7], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1811 : FcLB (evalCNF [[9], [0, 4], [4, 10], [5, 7], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1810

theorem s_COVER_Q3_19_1812 : FcLB (evalCNF [[5, 7], [9, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1813 : FcLB (evalCNF [[0], [5, 7], [9, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1812

theorem s_COVER_Q3_19_1814 : FcLB (evalCNF [[0, 4], [5, 7], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1813

theorem s_COVER_Q3_19_1815 : FcLB (evalCNF [[0, 4], [5, 7], [4, 8, 10], [7, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1816 : FcLB (evalCNF [[0, 4], [5, 7], [7, 10], [4, 8, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1817 : FcLB (evalCNF [[9], [0, 4], [5, 7], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1816

theorem s_COVER_Q3_19_1818 : FcLB (evalCNF [[5], [0, 4], [8, 9], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1562

theorem s_COVER_Q3_19_1819 : FcLB (evalCNF [[0, 4], [5, 7], [8, 9], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1818

theorem s_COVER_Q3_19_1820 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_Q3_19_1821 : FcLB (evalCNF [[5, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1820

theorem s_COVER_Q3_19_1822 : FcLB (evalCNF [[0], [5, 7]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1821

theorem s_COVER_Q3_19_1823 : FcLB (evalCNF [[0, 4], [5, 7]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1822

theorem s_COVER_Q3_19_1824 : FcLB (evalCNF [[11], [0, 4], [5, 7]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1823

theorem s_COVER_Q3_19_1825 : FcLB (evalCNF [[8], [11], [0, 4], [5, 7]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1824

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1826 : FcLB (evalCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 10 :=
  have hn : isNormCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 0 false = [[4], [5, 7], [8, 9], [9, 11], [7, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[4], [5, 7], [8, 9], [9, 11], [7, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 0 true = [[5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hr0_4 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 4 false = [[0], [5, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0], [5, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 4 true = [[5, 7], [8, 9], [9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[5, 7], [8, 9], [9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 5 false = [[7], [0, 4], [8, 9], [9, 11], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[7], [0, 4], [8, 9], [9, 11], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 5 true = [[0, 4], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 4], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 7 false = [[5], [0, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[5], [0, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 7 true = [[0, 4], [8, 9], [9, 11], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 4], [8, 9], [9, 11], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 8 false = [[9], [0, 4], [4, 10], [5, 7], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 4], [4, 10], [5, 7], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 8 true = [[0, 4], [5, 7], [9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 4], [5, 7], [9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 9 false = [[8], [11], [0, 4], [5, 7]] := rfl
  have hn0_9 : isNormCNF [[8], [11], [0, 4], [5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 9 true = [[0, 4], [5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 4], [5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 10 false = [[0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 10 true = [[0, 4], [5, 7], [8, 9], [9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 4], [5, 7], [8, 9], [9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 11 false = [[9], [0, 4], [5, 7], [7, 10], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[9], [0, 4], [5, 7], [7, 10], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 4], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] 11 true = [[0, 4], [5, 7], [8, 9], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 4], [5, 7], [8, 9], [4, 8, 10]] = true := rfl
  cnf_first_gate_ext (vs := [0, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km4 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798)) (fg_ext_base (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_COVER_Q3_19_1798))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1804)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1798))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1807)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1808))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1811)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1814))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km3 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1815))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) (fg_ext_base (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1805)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1817)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1819))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1807)) (fg_ext_base (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1808)) (fg_ext_base (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_COVER_Q3_19_1808))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1807)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1807)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1808)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1808))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1807)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1807)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1808)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1808))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1807)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1807)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1808)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1808))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1807)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1807)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1808)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1808))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1811)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1814))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km3 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1815))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) (fg_ext_base (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1809)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1817)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1819))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1811)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1811)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1814)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1814))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1811)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1811)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1814)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1814))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1811)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1811)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1814)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1814))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_10 rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) (fg_km13 (U := [(0, false), (4, true), (5, false), (7, true), (10, true)]) (R := [(4, true), (7, true)]) hn hn1_10 hr0_9 hr1_9 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485 rfl (le_of_ble rfl) s_COVER_Q3_19_1815 rfl (le_of_ble rfl) s_COVER_Q3_19_1825 rfl (forall_mem_cons (f1Mem_of_cnf (v := 0) (c := false) hn rfl hr1_0 rfl (le_of_ble rfl) s_COVER_Q3_19_1798) (forall_mem_cons (f1Mem_of_cnf (v := 4) (c := true) hn rfl hr0_4 rfl (le_of_ble rfl) s_COVER_Q3_19_1805) (forall_mem_cons (f1Mem_of_cnf (v := 5) (c := false) hn rfl hr1_5 rfl (le_of_ble rfl) s_COVER_Q3_19_1808) (forall_mem_cons (f1Mem_of_cnf (v := 7) (c := true) hn rfl hr0_7 rfl (le_of_ble rfl) s_COVER_Q3_19_1809) (forall_mem_cons (f1Mem_of_cnf (v := 10) (c := true) hn rfl hr0_10 rfl (le_of_ble rfl) s_COVER_Q3_19_1485) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_44) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1815)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1815))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1817)) (fg_ext_base (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1819)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1815)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1815))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1485)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1817)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1819))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1827 : FcLB (evalCNF [[1, 5], [5, 7], [8, 9], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1488

theorem s_COVER_Q3_19_1828 : FcLB (evalCNF [[1, 5], [8, 9], [9, 11], [3, 5, 7], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1827

theorem s_COVER_Q3_19_1829 : FcLB (evalCNF [[0, 1], [1, 5], [8, 9], [9, 11], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1828

theorem s_COVER_Q3_19_1830 : FcLB (evalCNF [[0], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1796

theorem s_COVER_Q3_19_1831 : FcLB (evalCNF [[0, 1], [0, 4], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1830 s_COVER_Q3_19_1808

theorem s_COVER_Q3_19_1832 : FcLB (evalCNF [[0, 1], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1831

theorem s_COVER_Q3_19_1833 : FcLB (evalCNF [[3, 4], [3, 5], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_71

theorem s_COVER_Q3_19_1834 : FcLB (evalCNF [[1], [3, 4], [3, 5], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1833

theorem s_COVER_Q3_19_1835 : FcLB (evalCNF [[0, 1], [0, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1433

theorem s_COVER_Q3_19_1836 : FcLB (evalCNF [[5], [0, 1], [0, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1835

theorem s_COVER_Q3_19_1837 : FcLB (evalCNF [[1, 5], [3, 5], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1838 : FcLB (evalCNF [[0, 1], [1, 5], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1839 : FcLB (evalCNF [[1], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_70

theorem s_COVER_Q3_19_1840 : FcLB (evalCNF [[1, 5], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1839

theorem s_COVER_Q3_19_1841 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [8, 9], [9, 11], [10, 11], [0, 3, 4], [4, 8, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1834 s_COVER_Q3_19_1836 s_COVER_Q3_19_1837 s_COVER_Q3_19_1838 s_COVER_Q3_19_1840

theorem s_COVER_Q3_19_1842 : FcLB (evalCNF [[0, 1], [0, 4], [8, 9], [9, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1496

theorem s_COVER_Q3_19_1843 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [8, 9], [9, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1842

theorem s_COVER_Q3_19_1844 : FcLB (evalCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1843

theorem s_COVER_Q3_19_1845 : FcLB (evalCNF [[0, 1], [1, 5], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1545

theorem s_COVER_Q3_19_1846 : FcLB (evalCNF [[9], [0, 1], [1, 5], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1845

theorem s_COVER_Q3_19_1847 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [7, 11], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1700 s_COVER_Q3_19_1701

theorem s_COVER_Q3_19_1848 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [7, 11], [9, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1847

theorem s_COVER_Q3_19_1849 : FcLB (evalCNF [[0, 1], [1, 5], [7, 11], [9, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1499

theorem s_COVER_Q3_19_1850 : FcLB (evalCNF [[0, 1], [1, 5], [7, 11], [9, 11], [0, 3, 4], [3, 5, 7]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1848 s_COVER_Q3_19_1849

theorem s_COVER_Q3_19_1851 : FcLB (evalCNF [[0, 1], [1, 5], [9, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1850

theorem s_COVER_Q3_19_1852 : FcLB (evalCNF [[0, 1], [1, 5], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1551

theorem s_COVER_Q3_19_1853 : FcLB (evalCNF [[0, 1], [1, 5], [4, 8], [7, 11], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1523

theorem s_COVER_Q3_19_1854 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7], [7, 10], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1544

theorem s_COVER_Q3_19_1855 : FcLB (evalCNF [[0, 1], [1, 5], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1854

theorem s_COVER_Q3_19_1856 : FcLB (evalCNF [[9], [0, 1], [1, 5], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1855

theorem s_COVER_Q3_19_1857 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1858 : FcLB (evalCNF [[4], [0, 1], [1, 5], [3, 5]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1857

theorem s_COVER_Q3_19_1859 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1860 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [4, 8], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1858 s_COVER_Q3_19_1859

theorem s_COVER_Q3_19_1861 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [4, 8], [8, 9], [0, 3, 4]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1860

theorem s_COVER_Q3_19_1862 : FcLB (evalCNF [[0, 1], [1, 5], [4, 8], [8, 9], [0, 3, 4]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1508

theorem s_COVER_Q3_19_1863 : FcLB (evalCNF [[0, 1], [1, 5], [4, 8], [8, 9], [0, 3, 4], [3, 5, 7]]) 10 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1861 s_COVER_Q3_19_1862

theorem s_COVER_Q3_19_1864 : FcLB (evalCNF [[0, 1], [1, 5], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1863

theorem s_COVER_Q3_19_1865 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5, 7]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1857

theorem s_COVER_Q3_19_1866 : FcLB (evalCNF [[0, 1], [1, 5], [0, 3, 4], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1701 s_COVER_Q3_19_1865

theorem s_COVER_Q3_19_1867 : FcLB (evalCNF [[11], [0, 1], [1, 5], [0, 3, 4], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1866

theorem s_COVER_Q3_19_1868 : FcLB (evalCNF [[8], [11], [0, 1], [1, 5], [0, 3, 4], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1867

theorem s_COVER_Q3_19_1869 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [3, 5, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1870 : FcLB (evalCNF [[1], [3, 4], [4, 8], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1869

theorem s_COVER_Q3_19_1871 : FcLB (evalCNF [[4], [1, 5], [7, 11], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_485

theorem s_COVER_Q3_19_1872 : FcLB (evalCNF [[1, 5], [4, 8], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1871

theorem s_COVER_Q3_19_1873 : FcLB (evalCNF [[4, 8], [7, 11], [0, 3, 4], [3, 5, 7]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1874 : FcLB (evalCNF [[5], [4, 8], [7, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_338

theorem s_COVER_Q3_19_1875 : FcLB (evalCNF [[0], [5], [4, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1874

theorem s_COVER_Q3_19_1876 : FcLB (evalCNF [[8], [0, 1], [0, 3], [1, 5], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1847

theorem s_COVER_Q3_19_1877 : FcLB (evalCNF [[11], [0, 1], [1, 5], [3, 5], [4, 8], [0, 3, 4]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1860

theorem s_COVER_Q3_19_1878 : FcLB (evalCNF [[0, 1], [1, 5], [7, 11], [0, 3, 4], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1504

theorem s_COVER_Q3_19_1879 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1880 : FcLB (evalCNF [[5], [0, 1], [0, 4], [4, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1879

theorem s_COVER_Q3_19_1881 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1882 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1880 s_COVER_Q3_19_1881

theorem s_COVER_Q3_19_1883 : FcLB (evalCNF [[0, 1], [1, 5], [4, 8], [0, 3, 4], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1882

theorem s_COVER_Q3_19_1884 : FcLB (evalCNF [[0, 1], [1, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1885 : FcLB (evalCNF [[3, 7], [4, 8], [7, 11], [0, 3, 4]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1886 : FcLB (evalCNF [[1], [3, 7], [4, 8], [7, 11], [0, 3, 4]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1885

theorem s_COVER_Q3_19_1887 : FcLB (evalCNF [[0, 1], [4, 8], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1888 : FcLB (evalCNF [[7], [0, 1], [4, 8], [0, 3, 4]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1887

theorem s_COVER_Q3_19_1889 : FcLB (evalCNF [[0, 1], [4, 8], [7, 11], [0, 3, 4]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1888

theorem s_COVER_Q3_19_1890 : FcLB (evalCNF [[0, 1], [1, 5], [7, 11], [3, 5, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1891 : FcLB (evalCNF [[4], [0, 1], [1, 5], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1890

theorem s_COVER_Q3_19_1892 : FcLB (evalCNF [[0, 1], [1, 5], [4, 8], [0, 3, 4]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1893 : FcLB (evalCNF [[7], [0, 1], [1, 5], [4, 8], [0, 3, 4]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1892

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1894 : FcLB (evalCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]]) 10 :=
  have hn : isNormCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 0 false = [[1], [3, 4], [4, 8], [7, 11], [3, 5, 7]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 0 true = [[1, 5], [4, 8], [7, 11], [3, 5, 7]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 1 false = [[0], [5], [4, 8], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [5], [4, 8], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 1 true = [[4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_1 : isNormCNF [[4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 3 false = [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 3 true = [[0, 1], [1, 5], [4, 8], [7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 5], [4, 8], [7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 4 false = [[8], [0, 1], [0, 3], [1, 5], [7, 11], [3, 5, 7]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 1], [0, 3], [1, 5], [7, 11], [3, 5, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 4 true = [[0, 1], [1, 5], [7, 11], [3, 5, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 5], [7, 11], [3, 5, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 5 false = [[1], [3, 7], [4, 8], [7, 11], [0, 3, 4]] := rfl
  have hn0_5 : isNormCNF [[1], [3, 7], [4, 8], [7, 11], [0, 3, 4]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 5 true = [[0, 1], [4, 8], [7, 11], [0, 3, 4]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [4, 8], [7, 11], [0, 3, 4]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 7 false = [[11], [0, 1], [1, 5], [3, 5], [4, 8], [0, 3, 4]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 1], [1, 5], [3, 5], [4, 8], [0, 3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 7 true = [[0, 1], [1, 5], [4, 8], [0, 3, 4]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 5], [4, 8], [0, 3, 4]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 8 false = [[4], [0, 1], [1, 5], [7, 11], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 1], [1, 5], [7, 11], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 8 true = [[0, 1], [1, 5], [7, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 5], [7, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 11 false = [[7], [0, 1], [1, 5], [4, 8], [0, 3, 4]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 1], [1, 5], [4, 8], [0, 3, 4]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [1, 5], [4, 8], [7, 11], [0, 3, 4], [3, 5, 7]] 11 true = [[0, 1], [1, 5], [4, 8], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [1, 5], [4, 8], [0, 3, 4], [3, 5, 7]] = true := rfl
  cnf_first_gate_ext (vs := [0, 1, 3, 4, 5, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872)) (fg_ext_base (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1870)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1872))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_3 rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_km13 (U := [(3, true), (4, true), (7, true), (8, false), (11, false)]) (R := [(4, true), (7, true)]) hn hn1_3 hr0_1 hr1_1 hr1_3 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505 rfl (le_of_ble rfl) s_COVER_Q3_19_1873 rfl (le_of_ble rfl) s_COVER_Q3_19_1875 rfl (forall_mem_cons (f1Mem_of_cnf (v := 3) (c := true) hn rfl hr0_3 rfl (le_of_ble rfl) s_COVER_Q3_19_1505) (forall_mem_cons (f1Mem_of_cnf (v := 4) (c := true) hn rfl hr0_4 rfl (le_of_ble rfl) s_COVER_Q3_19_1876) (forall_mem_cons (f1Mem_of_cnf (v := 7) (c := true) hn rfl hr0_7 rfl (le_of_ble rfl) s_COVER_Q3_19_1877) (forall_mem_cons (f1Mem_of_cnf (v := 8) (c := false) hn rfl hr1_8 rfl (le_of_ble rfl) s_COVER_Q3_19_1878) (forall_mem_cons (f1Mem_of_cnf (v := 11) (c := false) hn rfl hr1_11 rfl (le_of_ble rfl) s_COVER_Q3_19_1883) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1884) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km4 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1886)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1889)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1877)) (fg_ext_base (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1877)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1891)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1878)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1893)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1883)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1873))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1886)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1889))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1877)) (fg_ext_base (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1891)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1878))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1505)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1893)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1883))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1886)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1889))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1877)) (fg_ext_base (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km3 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km2_d1 hn hr1_8 rfl (le_of_ble rfl) s_COVER_Q3_19_1878))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1876)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1893)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1883))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1886)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1886)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1889)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1889))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1886)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1886)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1889)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1889))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1886)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1886)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1889)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1889))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1877)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1877)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1891)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1878))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1877)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1877)) (fg_ext_base (fg_km3 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1877)) (fg_ext_base (fg_km2_d1 hn hr1_11 rfl (le_of_ble rfl) s_COVER_Q3_19_1883))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1891)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1891)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1878)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1878))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1895 : FcLB (evalCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 0 false = [[1], [3, 4], [8, 9], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 0 true = [[1, 5], [8, 9], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 1 false = [[0], [5], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [5], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 1 true = [[8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 3 false = [[0, 1], [0, 4], [1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [0, 4], [1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 3 true = [[0, 1], [1, 5], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 5], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 4 false = [[0, 1], [0, 3], [1, 5], [8, 9], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 3], [1, 5], [8, 9], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 4 true = [[0, 1], [1, 5], [8, 9], [9, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 5], [8, 9], [9, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 5 false = [[1], [3, 7], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[1], [3, 7], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 5 true = [[0, 1], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 7 false = [[0, 1], [1, 5], [3, 5], [8, 9], [9, 11], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [1, 5], [3, 5], [8, 9], [9, 11], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 7 true = [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 8 false = [[9], [0, 1], [1, 5], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 1], [1, 5], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 8 true = [[0, 1], [1, 5], [9, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 5], [9, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 9 false = [[8], [11], [0, 1], [1, 5], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[8], [11], [0, 1], [1, 5], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 9 true = [[0, 1], [1, 5], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [1, 5], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 10 false = [[0, 1], [1, 5], [4, 8], [7, 11], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_10 : isNormCNF [[0, 1], [1, 5], [4, 8], [7, 11], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 10 true = [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 11 false = [[9], [0, 1], [1, 5], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[9], [0, 1], [1, 5], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 11 true = [[0, 1], [1, 5], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [1, 5], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  cnf_first_gate_ext (vs := [0, 1, 3, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800)) (fg_ext_base (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1800))) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_3 rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_km11 hn hn1_3 hn1_1 hr0_1 hr1_1 hr1_3 hr0_3 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524 rfl (le_of_ble rfl) s_COVER_Q3_19_1801 rfl (le_of_ble rfl) s_COVER_Q3_19_1802 rfl (le_of_ble rfl) s_COVER_Q3_19_1826) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km6 hn hn0_1 hr0_1 hr1_4 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1829 rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km6 hn hn0_1 hr0_1 hr1_7 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1844 rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1846)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1851)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801))) (forall_mem_cons (forall_bool2 (fg_km10_s0 hn hn0_1 hn0_9 hn1_1 hr0_1 hr1_1 hr0_9 hr1_9 rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801 rfl (le_of_ble rfl) s_COVER_Q3_19_1852 rfl (le_of_ble rfl) s_COVER_Q3_19_1311 rfl (le_of_ble rfl) s_COVER_Q3_19_1802) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1852)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853)) (fg_ext_base (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1864)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1801))) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1846)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1851))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km3 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1852))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853)) (fg_ext_base (fg_km3 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1524)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1864))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km5 hn hn1_7 hr1_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1829 rfl (le_of_ble rfl) s_COVER_Q3_19_1662))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1846)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1851))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km5 hn hn0_9 hr1_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1829 rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1852))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853)) (fg_ext_base (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1662)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1864))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1761)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1832))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1846)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1851))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km5 hn hn0_9 hr1_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1844 rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1852))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853)) (fg_ext_base (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1864))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1846)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1846)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1851)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1851))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1846)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1846)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1851)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1851))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1846)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1846)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1851)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1851))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_10 rfl (le_of_ble rfl) s_COVER_Q3_19_1853)) (fg_km11 hn hn1_10 hn1_9 hr0_9 hr1_9 hr1_10 hr0_10 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853 rfl (le_of_ble rfl) s_COVER_Q3_19_1852 rfl (le_of_ble rfl) s_COVER_Q3_19_1868 rfl (le_of_ble rfl) s_COVER_Q3_19_1894) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1852)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1852))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856)) (fg_ext_base (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1864)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1852)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1852))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1856)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1864))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1896 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1166

theorem s_COVER_Q3_19_1897 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_500

theorem s_COVER_Q3_19_1898 : FcLB (evalCNF [[8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1755

theorem s_COVER_Q3_19_1899 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1898

theorem s_COVER_Q3_19_1900 : FcLB (evalCNF [[3, 5], [5, 6], [8, 9], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_812

theorem s_COVER_Q3_19_1901 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [1, 5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1900

theorem s_COVER_Q3_19_1902 : FcLB (evalCNF [[8, 9], [10, 11], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1754

theorem s_COVER_Q3_19_1903 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [1, 5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1902

theorem s_COVER_Q3_19_1904 : FcLB (evalCNF [[3], [8, 9], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_804

theorem s_COVER_Q3_19_1905 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1904

theorem s_COVER_Q3_19_1906 : FcLB (evalCNF [[1], [3, 5], [8, 9], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1905

theorem s_COVER_Q3_19_1907 : FcLB (evalCNF [[0], [8, 9], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_804

theorem s_COVER_Q3_19_1908 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1907

theorem s_COVER_Q3_19_1909 : FcLB (evalCNF [[5], [0, 1], [8, 9], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1908

theorem s_COVER_Q3_19_1910 : FcLB (evalCNF [[5], [8, 9], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_804

theorem s_COVER_Q3_19_1911 : FcLB (evalCNF [[1], [5], [8, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1910

theorem s_COVER_Q3_19_1912 : FcLB (evalCNF [[0, 1], [3, 5], [8, 9], [10, 11], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1901 s_COVER_Q3_19_1903 s_COVER_Q3_19_1906 s_COVER_Q3_19_1909 s_COVER_Q3_19_1911

theorem s_COVER_Q3_19_1913 : FcLB (evalCNF [[1], [3, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_84

theorem s_COVER_Q3_19_1914 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1913

theorem s_COVER_Q3_19_1915 : FcLB (evalCNF [[3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_83

theorem s_COVER_Q3_19_1916 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1915

theorem s_COVER_Q3_19_1917 : FcLB (evalCNF [[1], [3, 4], [8, 9], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_83

theorem s_COVER_Q3_19_1918 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1917

theorem s_COVER_Q3_19_1919 : FcLB (evalCNF [[3], [8, 9], [10, 11], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_72

theorem s_COVER_Q3_19_1920 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1919

theorem s_COVER_Q3_19_1921 : FcLB (evalCNF [[0], [3, 5], [8, 9], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1920

theorem s_COVER_Q3_19_1922 : FcLB (evalCNF [[0], [8, 9], [10, 11], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_72

theorem s_COVER_Q3_19_1923 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1922

theorem s_COVER_Q3_19_1924 : FcLB (evalCNF [[3], [0, 1], [8, 9], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1923

theorem s_COVER_Q3_19_1925 : FcLB (evalCNF [[0], [3], [8, 9], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1919

theorem s_COVER_Q3_19_1926 : FcLB (evalCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1916 s_COVER_Q3_19_1918 s_COVER_Q3_19_1921 s_COVER_Q3_19_1924 s_COVER_Q3_19_1925

theorem s_COVER_Q3_19_1927 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [4, 10], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1858 s_COVER_Q3_19_1859

theorem s_COVER_Q3_19_1928 : FcLB (evalCNF [[3, 5], [4, 10], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1929 : FcLB (evalCNF [[3, 5], [4, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1149

theorem s_COVER_Q3_19_1930 : FcLB (evalCNF [[0], [3, 5], [4, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1929

theorem s_COVER_Q3_19_1931 : FcLB (evalCNF [[0, 1], [3, 5], [4, 10], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1928 s_COVER_Q3_19_1763 s_COVER_Q3_19_1930 s_COVER_Q3_19_1765 s_COVER_Q3_19_1155

theorem s_COVER_Q3_19_1932 : FcLB (evalCNF [[0, 1], [3, 5], [4, 10], [0, 3, 4], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1927 s_COVER_Q3_19_1931

theorem s_COVER_Q3_19_1933 : FcLB (evalCNF [[0, 1], [3, 5], [4, 10], [10, 11], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1932

theorem s_COVER_Q3_19_1934 : FcLB (evalCNF [[9], [0, 1], [3, 5], [4, 10], [10, 11], [0, 3, 4], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1933

theorem s_COVER_Q3_19_1935 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [6, 11], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1711 s_COVER_Q3_19_1712

theorem s_COVER_Q3_19_1936 : FcLB (evalCNF [[3, 5], [6, 11], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1937 : FcLB (evalCNF [[3], [6, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_120

theorem s_COVER_Q3_19_1938 : FcLB (evalCNF [[3, 5], [6, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1937

theorem s_COVER_Q3_19_1939 : FcLB (evalCNF [[1], [3, 5], [6, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1938

theorem s_COVER_Q3_19_1940 : FcLB (evalCNF [[0, 1], [3, 5], [6, 11], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1936 s_COVER_Q3_19_1446 s_COVER_Q3_19_1939 s_COVER_Q3_19_1449 s_COVER_Q3_19_127

theorem s_COVER_Q3_19_1941 : FcLB (evalCNF [[0, 1], [3, 5], [6, 11], [0, 3, 4], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1935 s_COVER_Q3_19_1940

theorem s_COVER_Q3_19_1942 : FcLB (evalCNF [[0, 1], [3, 5], [6, 11], [10, 11], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1941

theorem s_COVER_Q3_19_1943 : FcLB (evalCNF [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1942

theorem s_COVER_Q3_19_1944 : FcLB (evalCNF [[8], [0, 1], [3, 5], [6, 11], [10, 11], [0, 3, 4], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1942

theorem s_COVER_Q3_19_1945 : FcLB (evalCNF [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1933

theorem s_COVER_Q3_19_1946 : FcLB (evalCNF [[0, 1], [4, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1223

theorem s_COVER_Q3_19_1947 : FcLB (evalCNF [[3], [0, 1], [4, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1946

theorem s_COVER_Q3_19_1948 : FcLB (evalCNF [[0, 1], [3, 5], [4, 8], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1216 s_COVER_Q3_19_1887 s_COVER_Q3_19_1222 s_COVER_Q3_19_1947 s_COVER_Q3_19_1226

theorem s_COVER_Q3_19_1949 : FcLB (evalCNF [[0, 1], [3, 5], [4, 8], [0, 3, 4], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1860 s_COVER_Q3_19_1948

theorem s_COVER_Q3_19_1950 : FcLB (evalCNF [[0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1949

theorem s_COVER_Q3_19_1951 : FcLB (evalCNF [[11], [0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1950

theorem s_COVER_Q3_19_1952 : FcLB (evalCNF [[0, 1], [6, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1391

theorem s_COVER_Q3_19_1953 : FcLB (evalCNF [[5], [0, 1], [6, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1952

theorem s_COVER_Q3_19_1954 : FcLB (evalCNF [[0, 1], [3, 5], [6, 9], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_561 s_COVER_Q3_19_1730 s_COVER_Q3_19_567 s_COVER_Q3_19_1953 s_COVER_Q3_19_572

theorem s_COVER_Q3_19_1955 : FcLB (evalCNF [[0, 1], [3, 5], [6, 9], [0, 3, 4], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1713 s_COVER_Q3_19_1954

theorem s_COVER_Q3_19_1956 : FcLB (evalCNF [[0, 1], [3, 5], [0, 3, 4], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1955

theorem s_COVER_Q3_19_1957 : FcLB (evalCNF [[0, 1], [3, 5], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1956

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1958 : FcLB (evalCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 0 false = [[1], [3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 0 true = [[3, 5], [8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 1 false = [[0], [3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 1 true = [[3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 3 false = [[5], [0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[5], [0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 3 true = [[0, 1], [8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 4 false = [[0, 1], [0, 3], [3, 5], [8, 9], [8, 10], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 3], [3, 5], [8, 9], [8, 10], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 4 true = [[0, 1], [3, 5], [8, 9], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [3, 5], [8, 9], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 5 false = [[3], [0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[3], [0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 5 true = [[0, 1], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 6 false = [[0, 1], [1, 5], [3, 5], [8, 9], [9, 11], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [1, 5], [3, 5], [8, 9], [9, 11], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 6 true = [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 8 false = [[9], [0, 1], [3, 5], [4, 10], [10, 11], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 1], [3, 5], [4, 10], [10, 11], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 8 true = [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 9 false = [[8], [0, 1], [3, 5], [6, 11], [10, 11], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [3, 5], [6, 11], [10, 11], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 9 true = [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 10 false = [[11], [0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_10 : isNormCNF [[11], [0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 10 true = [[0, 1], [3, 5], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [3, 5], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 11 false = [[10], [0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 11 true = [[0, 1], [3, 5], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [3, 5], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1896)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1168) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1897)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1526) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1899)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1674) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1912)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1914) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1914)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1914) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1914)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1914) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1914)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1914) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1914)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1771) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1914) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1914)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1926) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1926)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1926) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1926)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1926) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1926)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1841) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1926) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1926)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1934) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1934) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1943) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1934) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1934) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1943) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1934) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1934) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1943) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1943)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1944) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1944) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1945) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1944) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1944) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1945) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1945)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1957) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1957)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1959 : FcLB (evalCNF [[0, 1], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1767

theorem s_COVER_Q3_19_1960 : FcLB (evalCNF [[0, 1], [4, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1845 s_COVER_Q3_19_1959

theorem s_COVER_Q3_19_1961 : FcLB (evalCNF [[9], [0, 1], [4, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1960

theorem s_COVER_Q3_19_1962 : FcLB (evalCNF [[0, 1], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1451

theorem s_COVER_Q3_19_1963 : FcLB (evalCNF [[0, 1], [6, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1697 s_COVER_Q3_19_1962

theorem s_COVER_Q3_19_1964 : FcLB (evalCNF [[0, 1], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1963

theorem s_COVER_Q3_19_1965 : FcLB (evalCNF [[8], [0, 1], [6, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1963

theorem s_COVER_Q3_19_1966 : FcLB (evalCNF [[0, 1], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1960

theorem s_COVER_Q3_19_1967 : FcLB (evalCNF [[4, 8], [7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1353

theorem s_COVER_Q3_19_1968 : FcLB (evalCNF [[4, 8], [7, 11], [8, 9], [0, 3, 4], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_664

theorem s_COVER_Q3_19_1969 : FcLB (evalCNF [[7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1352

theorem s_COVER_Q3_19_1970 : FcLB (evalCNF [[0, 1], [7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1969

theorem s_COVER_Q3_19_1971 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [8, 9], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1474

theorem s_COVER_Q3_19_1972 : FcLB (evalCNF [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1971

theorem s_COVER_Q3_19_1973 : FcLB (evalCNF [[5, 7], [7, 11], [6, 9, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_113

theorem s_COVER_Q3_19_1974 : FcLB (evalCNF [[5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_924 s_COVER_Q3_19_1973

theorem s_COVER_Q3_19_1975 : FcLB (evalCNF [[0], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1974

theorem s_COVER_Q3_19_1976 : FcLB (evalCNF [[0, 1], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1974

theorem s_COVER_Q3_19_1977 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1975 s_COVER_Q3_19_1976

theorem s_COVER_Q3_19_1978 : FcLB (evalCNF [[0, 1], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1977

theorem s_COVER_Q3_19_1979 : FcLB (evalCNF [[0, 1], [0, 3], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1693

theorem s_COVER_Q3_19_1980 : FcLB (evalCNF [[0, 1], [6, 11], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1979

theorem s_COVER_Q3_19_1981 : FcLB (evalCNF [[8], [0, 1], [6, 11], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1980

theorem s_COVER_Q3_19_1982 : FcLB (evalCNF [[0, 1], [4, 8], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1894

theorem s_COVER_Q3_19_1983 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [6, 9], [8, 9], [1, 5, 6]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1473

theorem s_COVER_Q3_19_1984 : FcLB (evalCNF [[0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1983

theorem s_COVER_Q3_19_1985 : FcLB (evalCNF [[7], [0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1984

theorem s_COVER_Q3_19_1986 : FcLB (evalCNF [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1863

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1987 : FcLB (evalCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 0 false = [[1], [3, 4], [4, 8], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 0 true = [[4, 8], [7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 1 false = [[0], [4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 1 true = [[4, 8], [7, 11], [8, 9], [0, 3, 4], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_1 : isNormCNF [[4, 8], [7, 11], [8, 9], [0, 3, 4], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 3 false = [[0, 1], [0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 3 true = [[0, 1], [4, 8], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [4, 8], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 4 false = [[8], [0, 1], [0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 1], [0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 4 true = [[0, 1], [7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 5 false = [[0, 1], [1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 5 true = [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 6 false = [[0, 1], [1, 5], [4, 8], [7, 11], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [1, 5], [4, 8], [7, 11], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 6 true = [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 7 false = [[11], [0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 7 true = [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 8 false = [[4], [9], [0, 1], [7, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[4], [9], [0, 1], [7, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 8 true = [[0, 1], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 9 false = [[8], [0, 1], [6, 11], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [6, 11], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 9 true = [[0, 1], [4, 8], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [4, 8], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 11 false = [[7], [0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 11 true = [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1967)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1968)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1972)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km3 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1981) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1553) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1985) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1986)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1709) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1970)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1972)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km3 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1981) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1792) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1985) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1986)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1972)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km3 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1981) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1853) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1985) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1986)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1972) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1972)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1972) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1972)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1951) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1972) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1972)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1981) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1982) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1978) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1978)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1985) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1986) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1978) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1978)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1981) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1981) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1982) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1982)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1988 : FcLB (evalCNF [[6, 9], [7, 10], [8, 9], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1413

theorem s_COVER_Q3_19_1989 : FcLB (evalCNF [[6, 9], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_712

theorem s_COVER_Q3_19_1990 : FcLB (evalCNF [[1], [3, 4], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_711

theorem s_COVER_Q3_19_1991 : FcLB (evalCNF [[0, 1], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1990

theorem s_COVER_Q3_19_1992 : FcLB (evalCNF [[0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1955

theorem s_COVER_Q3_19_1993 : FcLB (evalCNF [[10], [0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1992

theorem s_COVER_Q3_19_1994 : FcLB (evalCNF [[0, 1], [0, 4], [6, 9], [8, 9], [1, 5, 6], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1555

theorem s_COVER_Q3_19_1995 : FcLB (evalCNF [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1994

theorem s_COVER_Q3_19_1996 : FcLB (evalCNF [[0, 1], [0, 4], [4, 10], [5, 7], [7, 10], [1, 5, 6]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1544

theorem s_COVER_Q3_19_1997 : FcLB (evalCNF [[0, 1], [4, 10], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1996

theorem s_COVER_Q3_19_1998 : FcLB (evalCNF [[9], [0, 1], [4, 10], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1997

theorem s_COVER_Q3_19_1999 : FcLB (evalCNF [[0, 1], [6, 9], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1748

end FcKernel.Certs
