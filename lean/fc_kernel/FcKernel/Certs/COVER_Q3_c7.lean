import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Q3_c0
import FcKernel.Certs.COVER_Q3_c1
import FcKernel.Certs.COVER_Q3_c2
import FcKernel.Certs.COVER_Q3_c3
import FcKernel.Certs.COVER_Q3_c4
import FcKernel.Certs.COVER_Q3_c5
import FcKernel.Certs.COVER_Q3_c6

namespace FcKernel.Certs

theorem s_COVER_Q3_1750 : FcLB (evalCNF [[3, 7], [8, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1507 s_COVER_Q3_1746 s_COVER_Q3_1509 s_COVER_Q3_1749 s_COVER_Q3_1514

theorem s_COVER_Q3_1751 : FcLB (evalCNF [[3, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1745 s_COVER_Q3_1750

theorem s_COVER_Q3_1752 : FcLB (evalCNF [[3, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1751

theorem s_COVER_Q3_1753 : FcLB (evalCNF [[1, 6], [3, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1752

theorem s_COVER_Q3_1754 : FcLB (evalCNF [[0, 3], [3, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1752

theorem s_COVER_Q3_1755 : FcLB (evalCNF [[1, 6], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_155

theorem s_COVER_Q3_1756 : FcLB (evalCNF [[0, 3], [3, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1751

theorem s_COVER_Q3_1757 : FcLB (evalCNF [[1], [0, 3], [3, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1756

theorem s_COVER_Q3_1758 : FcLB (evalCNF [[0, 3], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_728

theorem s_COVER_Q3_1759 : FcLB (evalCNF [[1, 6], [8, 10], [10, 11], [0, 1, 2], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_154

theorem s_COVER_Q3_1760 : FcLB (evalCNF [[3], [1, 6], [8, 10], [10, 11], [0, 1, 2], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1759

theorem s_COVER_Q3_1761 : FcLB (evalCNF [[0, 3], [1, 6], [2, 9], [6, 9], [0, 1, 2]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1524 s_COVER_Q3_1525

theorem s_COVER_Q3_1762 : FcLB (evalCNF [[0, 3], [2, 9], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1763 : FcLB (evalCNF [[0, 3], [2, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1534

theorem s_COVER_Q3_1764 : FcLB (evalCNF [[1], [0, 3], [2, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1763

theorem s_COVER_Q3_1765 : FcLB (evalCNF [[0, 3], [1, 6], [2, 9], [0, 1, 2]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1527 s_COVER_Q3_1762 s_COVER_Q3_1533 s_COVER_Q3_1764 s_COVER_Q3_1537

theorem s_COVER_Q3_1766 : FcLB (evalCNF [[0, 3], [1, 6], [2, 9], [0, 1, 2], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1761 s_COVER_Q3_1765

theorem s_COVER_Q3_1767 : FcLB (evalCNF [[10], [0, 3], [1, 6], [2, 9], [0, 1, 2], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1766

theorem s_COVER_Q3_1768 : FcLB (evalCNF [[0, 3], [1, 6], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1767

theorem s_COVER_Q3_1769 : FcLB (evalCNF [[0, 3], [1, 6], [2, 9], [3, 7], [0, 1, 2], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1766

theorem s_COVER_Q3_1770 : FcLB (evalCNF [[10], [0, 3], [1, 6], [2, 9], [3, 7], [0, 1, 2], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1769

theorem s_COVER_Q3_1771 : FcLB (evalCNF [[0, 3], [1, 6], [3, 7], [0, 1, 2], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1322

theorem s_COVER_Q3_1772 : FcLB (evalCNF [[3], [1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_434

theorem s_COVER_Q3_1773 : FcLB (evalCNF [[6], [0, 2], [0, 3], [2, 8], [3, 7], [8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_727

theorem s_COVER_Q3_1774 : FcLB (evalCNF [[3, 7], [8, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1775 : FcLB (evalCNF [[3], [8, 10]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_528

theorem s_COVER_Q3_1776 : FcLB (evalCNF [[3, 7], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1775

theorem s_COVER_Q3_1777 : FcLB (evalCNF [[11], [3, 7], [8, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1776

theorem s_COVER_Q3_1778 : FcLB (evalCNF [[3, 7], [6, 11], [8, 10], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1655 s_COVER_Q3_1774 s_COVER_Q3_1659 s_COVER_Q3_1777 s_COVER_Q3_1664

theorem s_COVER_Q3_1779 : FcLB (evalCNF [[2, 8], [3, 7], [6, 11], [8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1778

theorem s_COVER_Q3_1780 : FcLB (evalCNF [[1, 6], [2, 8], [3, 7], [6, 11], [8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1779

theorem s_COVER_Q3_1781 : FcLB (evalCNF [[0, 3], [2, 8], [3, 7], [6, 11], [8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1779

theorem s_COVER_Q3_1782 : FcLB (evalCNF [[0, 3], [1, 6], [2, 8], [3, 7], [6, 11], [8, 10], [0, 1, 2], [7, 10, 11]]) 12 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1772 s_COVER_Q3_1773 s_COVER_Q3_1780 s_COVER_Q3_1781 s_COVER_Q3_1779

theorem s_COVER_Q3_1783 : FcLB (evalCNF [[0, 3], [1, 6], [3, 7], [7, 11], [0, 1, 2], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1448

theorem s_COVER_Q3_1784 : FcLB (evalCNF [[8], [0, 3], [1, 6], [3, 7], [7, 11], [0, 1, 2], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1783

theorem s_COVER_Q3_1785 : FcLB (evalCNF [[0, 3], [1, 6], [0, 1, 2], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1766

theorem s_COVER_Q3_1786 : FcLB (evalCNF [[0, 3], [1, 6], [3, 7], [0, 1, 2], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1785

theorem s_COVER_Q3_1787 : FcLB (evalCNF [[0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 10], [0, 1, 2], [2, 8, 9]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1275

theorem s_COVER_Q3_1788 : FcLB (evalCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 0 false = [[3], [1, 2], [1, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 0 true = [[1, 6], [3, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 1 false = [[6], [0, 2], [0, 3], [3, 7], [8, 10], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[6], [0, 2], [0, 3], [3, 7], [8, 10], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 1 true = [[0, 3], [3, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [3, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 2 false = [[0, 1], [0, 3], [1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 2 true = [[0, 3], [1, 6], [3, 7], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [1, 6], [3, 7], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 3 false = [[0], [7], [1, 6], [8, 10], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [7], [1, 6], [8, 10], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 3 true = [[1, 6], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 6 false = [[1], [0, 3], [3, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[1], [0, 3], [3, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 3], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 3], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 7 false = [[3], [1, 6], [8, 10], [10, 11], [0, 1, 2], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[3], [1, 6], [8, 10], [10, 11], [0, 1, 2], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 3], [1, 6], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 3], [1, 6], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 8 false = [[10], [0, 3], [1, 6], [2, 9], [3, 7], [0, 1, 2], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[10], [0, 3], [1, 6], [2, 9], [3, 7], [0, 1, 2], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 3], [1, 6], [3, 7], [0, 1, 2], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 3], [1, 6], [3, 7], [0, 1, 2], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 9 false = [[0, 3], [1, 6], [2, 8], [3, 7], [6, 11], [8, 10], [0, 1, 2], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 3], [1, 6], [2, 8], [3, 7], [6, 11], [8, 10], [0, 1, 2], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 10 false = [[8], [0, 3], [1, 6], [3, 7], [7, 11], [0, 1, 2], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[8], [0, 3], [1, 6], [3, 7], [7, 11], [0, 1, 2], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 3], [1, 6], [3, 7], [0, 1, 2], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 3], [1, 6], [3, 7], [0, 1, 2], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 10], [0, 1, 2], [2, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 10], [0, 1, 2], [2, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1744) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1753)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1754)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km3 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1760) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1770) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1771)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km3 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1784) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1786)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1760) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1768) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1770) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1771) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1784) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1786) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km4 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1755)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1758)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1760) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1760) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1768) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1760) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1760) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1768) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1760) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1760) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1768) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1760) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1760) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1768) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1768)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1770) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1770) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1771) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1771)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1770) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1770) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1771) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1771)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1770) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1770) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1771) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1771)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1784) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1786)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1784) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1784) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1786) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1786)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1789 : FcLB (evalCNF [[8, 10], [9, 11], [2, 8, 9], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1751

theorem s_COVER_Q3_1790 : FcLB (evalCNF [[1, 5], [8, 10], [9, 11], [2, 8, 9], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1789

theorem s_COVER_Q3_1791 : FcLB (evalCNF [[0, 3], [8, 10], [9, 11], [2, 8, 9], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1789

theorem s_COVER_Q3_1792 : FcLB (evalCNF [[1, 5], [5, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1506

theorem s_COVER_Q3_1793 : FcLB (evalCNF [[0], [1, 5], [5, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1792

theorem s_COVER_Q3_1794 : FcLB (evalCNF [[0, 3], [3, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1745

theorem s_COVER_Q3_1795 : FcLB (evalCNF [[1], [0, 3], [3, 7], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1794

theorem s_COVER_Q3_1796 : FcLB (evalCNF [[0, 1], [1, 5], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1797 : FcLB (evalCNF [[0, 1], [0, 3], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1798 : FcLB (evalCNF [[0], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1505

theorem s_COVER_Q3_1799 : FcLB (evalCNF [[0, 1], [8, 9], [8, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1798

theorem s_COVER_Q3_1800 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [8, 9], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1793 s_COVER_Q3_1795 s_COVER_Q3_1796 s_COVER_Q3_1797 s_COVER_Q3_1799

theorem s_COVER_Q3_1801 : FcLB (evalCNF [[8, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1750

theorem s_COVER_Q3_1802 : FcLB (evalCNF [[1, 5], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1801

theorem s_COVER_Q3_1803 : FcLB (evalCNF [[0, 3], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1801

theorem s_COVER_Q3_1804 : FcLB (evalCNF [[1], [8, 10], [9, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1507

theorem s_COVER_Q3_1805 : FcLB (evalCNF [[1, 5], [8, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1804

theorem s_COVER_Q3_1806 : FcLB (evalCNF [[3], [1, 5], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1805

theorem s_COVER_Q3_1807 : FcLB (evalCNF [[0], [8, 10], [9, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1507

theorem s_COVER_Q3_1808 : FcLB (evalCNF [[0, 3], [8, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1807

theorem s_COVER_Q3_1809 : FcLB (evalCNF [[5], [0, 3], [8, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1808

theorem s_COVER_Q3_1810 : FcLB (evalCNF [[5], [8, 10], [9, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1507

theorem s_COVER_Q3_1811 : FcLB (evalCNF [[3], [5], [8, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1810

theorem s_COVER_Q3_1812 : FcLB (evalCNF [[0, 3], [1, 5], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1802 s_COVER_Q3_1803 s_COVER_Q3_1806 s_COVER_Q3_1809 s_COVER_Q3_1811

theorem s_COVER_Q3_1813 : FcLB (evalCNF [[1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_249

theorem s_COVER_Q3_1814 : FcLB (evalCNF [[3], [1, 2], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_172

theorem s_COVER_Q3_1815 : FcLB (evalCNF [[0, 3], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1814

theorem s_COVER_Q3_1816 : FcLB (evalCNF [[1, 2], [1, 5], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_159

theorem s_COVER_Q3_1817 : FcLB (evalCNF [[3], [1, 2], [1, 5], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1816

theorem s_COVER_Q3_1818 : FcLB (evalCNF [[0, 2], [0, 3], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_698

theorem s_COVER_Q3_1819 : FcLB (evalCNF [[5], [0, 2], [0, 3], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1818

theorem s_COVER_Q3_1820 : FcLB (evalCNF [[1, 5], [3, 5], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1821 : FcLB (evalCNF [[0, 3], [3, 5], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1822 : FcLB (evalCNF [[3], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_158

theorem s_COVER_Q3_1823 : FcLB (evalCNF [[3, 5], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1822

theorem s_COVER_Q3_1824 : FcLB (evalCNF [[0, 3], [1, 5], [3, 5], [8, 10], [9, 11], [10, 11], [0, 1, 2], [2, 8, 9]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1817 s_COVER_Q3_1819 s_COVER_Q3_1820 s_COVER_Q3_1821 s_COVER_Q3_1823

theorem s_COVER_Q3_1825 : FcLB (evalCNF [[1, 2], [1, 5], [8, 10], [9, 11], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_171

theorem s_COVER_Q3_1826 : FcLB (evalCNF [[1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1825

theorem s_COVER_Q3_1827 : FcLB (evalCNF [[3], [1, 2], [8, 10], [9, 11], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_171

theorem s_COVER_Q3_1828 : FcLB (evalCNF [[0, 3], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1827

theorem s_COVER_Q3_1829 : FcLB (evalCNF [[1], [8, 10], [9, 11], [2, 8, 9]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_160

theorem s_COVER_Q3_1830 : FcLB (evalCNF [[1, 5], [8, 10], [9, 11], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1829

theorem s_COVER_Q3_1831 : FcLB (evalCNF [[0], [1, 5], [8, 10], [9, 11], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1830

theorem s_COVER_Q3_1832 : FcLB (evalCNF [[0], [8, 10], [9, 11], [2, 8, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_160

theorem s_COVER_Q3_1833 : FcLB (evalCNF [[0, 3], [8, 10], [9, 11], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1832

theorem s_COVER_Q3_1834 : FcLB (evalCNF [[1], [0, 3], [8, 10], [9, 11], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1833

theorem s_COVER_Q3_1835 : FcLB (evalCNF [[0], [1], [8, 10], [9, 11], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1829

theorem s_COVER_Q3_1836 : FcLB (evalCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9]]) 11 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1826 s_COVER_Q3_1828 s_COVER_Q3_1831 s_COVER_Q3_1834 s_COVER_Q3_1835

theorem s_COVER_Q3_1837 : FcLB (evalCNF [[0, 3], [1, 5], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1838 : FcLB (evalCNF [[2], [0, 3], [1, 5], [3, 5]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1837

theorem s_COVER_Q3_1839 : FcLB (evalCNF [[0, 3], [1, 5], [3, 5], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1840 : FcLB (evalCNF [[0, 3], [1, 5], [2, 9], [3, 5], [0, 1, 2]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1838 s_COVER_Q3_1839

theorem s_COVER_Q3_1841 : FcLB (evalCNF [[1, 5], [2, 9], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1842 : FcLB (evalCNF [[1, 5], [2, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1531

theorem s_COVER_Q3_1843 : FcLB (evalCNF [[0], [1, 5], [2, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1842

theorem s_COVER_Q3_1844 : FcLB (evalCNF [[0, 3], [1, 5], [2, 9], [0, 1, 2]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1841 s_COVER_Q3_1762 s_COVER_Q3_1843 s_COVER_Q3_1764 s_COVER_Q3_1537

theorem s_COVER_Q3_1845 : FcLB (evalCNF [[0, 3], [1, 5], [2, 9], [0, 1, 2], [3, 5, 7]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1840 s_COVER_Q3_1844

theorem s_COVER_Q3_1846 : FcLB (evalCNF [[0, 3], [1, 5], [2, 9], [9, 11], [0, 1, 2], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1845

theorem s_COVER_Q3_1847 : FcLB (evalCNF [[10], [0, 3], [1, 5], [2, 9], [9, 11], [0, 1, 2], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1846

theorem s_COVER_Q3_1848 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1849 : FcLB (evalCNF [[7], [0, 1], [0, 3], [1, 5]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1848

theorem s_COVER_Q3_1850 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1851 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [7, 10], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1849 s_COVER_Q3_1850

theorem s_COVER_Q3_1852 : FcLB (evalCNF [[0, 3], [1, 5], [7, 10], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_231 s_COVER_Q3_817 s_COVER_Q3_239 s_COVER_Q3_820 s_COVER_Q3_241

theorem s_COVER_Q3_1853 : FcLB (evalCNF [[0, 3], [1, 5], [7, 10], [0, 1, 2], [3, 5, 7]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1851 s_COVER_Q3_1852

theorem s_COVER_Q3_1854 : FcLB (evalCNF [[0, 3], [1, 5], [0, 1, 2], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1853

theorem s_COVER_Q3_1855 : FcLB (evalCNF [[0, 3], [1, 5], [9, 11], [0, 1, 2], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1854

theorem s_COVER_Q3_1856 : FcLB (evalCNF [[0, 3], [1, 5], [2, 8], [3, 5], [0, 1, 2]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1838 s_COVER_Q3_1839

theorem s_COVER_Q3_1857 : FcLB (evalCNF [[0, 3], [2, 8], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1858 : FcLB (evalCNF [[0, 3], [2, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1567

theorem s_COVER_Q3_1859 : FcLB (evalCNF [[1], [0, 3], [2, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1858

theorem s_COVER_Q3_1860 : FcLB (evalCNF [[0, 3], [1, 5], [2, 8], [0, 1, 2]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1560 s_COVER_Q3_1857 s_COVER_Q3_1566 s_COVER_Q3_1859 s_COVER_Q3_1570

theorem s_COVER_Q3_1861 : FcLB (evalCNF [[0, 3], [1, 5], [2, 8], [0, 1, 2], [3, 5, 7]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1856 s_COVER_Q3_1860

theorem s_COVER_Q3_1862 : FcLB (evalCNF [[0, 3], [1, 5], [2, 8], [8, 10], [0, 1, 2], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1861

theorem s_COVER_Q3_1863 : FcLB (evalCNF [[11], [0, 3], [1, 5], [2, 8], [8, 10], [0, 1, 2], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1862

theorem s_COVER_Q3_1864 : FcLB (evalCNF [[0, 3], [1, 5], [8, 10], [0, 1, 2], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1854

theorem s_COVER_Q3_1865 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [7, 11], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1849 s_COVER_Q3_1850

theorem s_COVER_Q3_1866 : FcLB (evalCNF [[0, 3], [1, 5], [7, 11], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_339 s_COVER_Q3_687 s_COVER_Q3_342 s_COVER_Q3_690 s_COVER_Q3_38

theorem s_COVER_Q3_1867 : FcLB (evalCNF [[0, 3], [1, 5], [7, 11], [0, 1, 2], [3, 5, 7]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1865 s_COVER_Q3_1866

theorem s_COVER_Q3_1868 : FcLB (evalCNF [[0, 3], [1, 5], [7, 11], [9, 11], [0, 1, 2], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1867

theorem s_COVER_Q3_1869 : FcLB (evalCNF [[8], [0, 3], [1, 5], [7, 11], [9, 11], [0, 1, 2], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1868

theorem s_COVER_Q3_1870 : FcLB (evalCNF [[0, 3], [1, 5], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1846

theorem s_COVER_Q3_1871 : FcLB (evalCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 0 false = [[3], [1, 2], [1, 5], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 0 true = [[1, 5], [8, 10], [9, 11], [2, 8, 9], [3, 5, 7], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 1 false = [[5], [0, 2], [0, 3], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[5], [0, 2], [0, 3], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 1 true = [[0, 3], [8, 10], [9, 11], [2, 8, 9], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [8, 10], [9, 11], [2, 8, 9], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 2 false = [[0, 1], [0, 3], [1, 5], [8, 9], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 3], [1, 5], [8, 9], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 2 true = [[0, 3], [1, 5], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [1, 5], [8, 10], [9, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 3 false = [[0], [1, 5], [5, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [1, 5], [5, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 3 true = [[1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 5 false = [[1], [0, 3], [3, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[1], [0, 3], [3, 7], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 5 true = [[0, 3], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 3], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 7 false = [[0, 3], [1, 5], [3, 5], [8, 10], [9, 11], [10, 11], [0, 1, 2], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[0, 3], [1, 5], [3, 5], [8, 10], [9, 11], [10, 11], [0, 1, 2], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 7 true = [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 8 false = [[10], [0, 3], [1, 5], [2, 9], [9, 11], [0, 1, 2], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[10], [0, 3], [1, 5], [2, 9], [9, 11], [0, 1, 2], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 8 true = [[0, 3], [1, 5], [9, 11], [0, 1, 2], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 3], [1, 5], [9, 11], [0, 1, 2], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 9 false = [[11], [0, 3], [1, 5], [2, 8], [8, 10], [0, 1, 2], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[11], [0, 3], [1, 5], [2, 8], [8, 10], [0, 1, 2], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 9 true = [[0, 3], [1, 5], [8, 10], [0, 1, 2], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 3], [1, 5], [8, 10], [0, 1, 2], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 10 false = [[8], [0, 3], [1, 5], [7, 11], [9, 11], [0, 1, 2], [3, 5, 7]] := rfl
  have hn0_10 : isNormCNF [[8], [0, 3], [1, 5], [7, 11], [9, 11], [0, 1, 2], [3, 5, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 10 true = [[0, 3], [1, 5], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 3], [1, 5], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 11 false = [[9], [0, 3], [1, 5], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[9], [0, 3], [1, 5], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] 11 true = [[0, 3], [1, 5], [8, 10], [0, 1, 2], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 3], [1, 5], [8, 10], [0, 1, 2], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1790)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1791)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1800) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1812)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1551) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1813)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1815) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1815)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1815) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1815)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1815) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1815)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1815) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1815)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1757) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1815) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1815)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1824) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1824) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1836) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1836)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1824) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1824) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1836) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1836)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1824) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1824) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1836) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1836)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1824) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1824) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1836) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1836)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1847) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1847) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1855) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1847) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1847) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1855) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1847) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1847) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1855) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1855)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1864) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1864)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1864) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1864)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1869) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1869) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1870) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1870)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1872 : FcLB (evalCNF [[0, 3], [3, 5], [8, 10], [10, 11], [0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_780

theorem s_COVER_Q3_1873 : FcLB (evalCNF [[0, 3], [2, 9], [3, 5], [0, 1, 2], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_801

theorem s_COVER_Q3_1874 : FcLB (evalCNF [[0, 3], [2, 9], [0, 1, 2], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1766

theorem s_COVER_Q3_1875 : FcLB (evalCNF [[0, 3], [2, 9], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 12 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1873 s_COVER_Q3_1874

theorem s_COVER_Q3_1876 : FcLB (evalCNF [[10], [0, 3], [2, 9], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1875

theorem s_COVER_Q3_1877 : FcLB (evalCNF [[0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_692

theorem s_COVER_Q3_1878 : FcLB (evalCNF [[0, 3], [7, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1449 s_COVER_Q3_1877

theorem s_COVER_Q3_1879 : FcLB (evalCNF [[0, 3], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1878

theorem s_COVER_Q3_1880 : FcLB (evalCNF [[5, 6], [6, 11], [7, 10, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_24

theorem s_COVER_Q3_1881 : FcLB (evalCNF [[5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1599 s_COVER_Q3_1880

theorem s_COVER_Q3_1882 : FcLB (evalCNF [[8], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1881

theorem s_COVER_Q3_1883 : FcLB (evalCNF [[5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1632

theorem s_COVER_Q3_1884 : FcLB (evalCNF [[2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1882 s_COVER_Q3_1883

theorem s_COVER_Q3_1885 : FcLB (evalCNF [[2, 8], [6, 11], [8, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1884

theorem s_COVER_Q3_1886 : FcLB (evalCNF [[8], [0, 1], [0, 3], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1440

theorem s_COVER_Q3_1887 : FcLB (evalCNF [[6, 11], [8, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1666

theorem s_COVER_Q3_1888 : FcLB (evalCNF [[0, 3], [6, 11], [8, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1887

theorem s_COVER_Q3_1889 : FcLB (evalCNF [[2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_435

theorem s_COVER_Q3_1890 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [8, 10], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_727

theorem s_COVER_Q3_1891 : FcLB (evalCNF [[0, 3], [2, 8], [8, 10], [0, 1, 2], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1890

theorem s_COVER_Q3_1892 : FcLB (evalCNF [[0, 3], [2, 8], [3, 5], [6, 11], [8, 10], [10, 11], [0, 1, 2], [1, 5, 6]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_779

theorem s_COVER_Q3_1893 : FcLB (evalCNF [[0], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1881

theorem s_COVER_Q3_1894 : FcLB (evalCNF [[0, 3], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1881

theorem s_COVER_Q3_1895 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1893 s_COVER_Q3_1894

theorem s_COVER_Q3_1896 : FcLB (evalCNF [[0, 3], [6, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1895

theorem s_COVER_Q3_1897 : FcLB (evalCNF [[0, 3], [6, 11], [7, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1462

theorem s_COVER_Q3_1898 : FcLB (evalCNF [[8], [0, 3], [6, 11], [7, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1897

theorem s_COVER_Q3_1899 : FcLB (evalCNF [[11], [0, 3], [1, 5], [2, 8], [0, 1, 2], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1861

theorem s_COVER_Q3_1900 : FcLB (evalCNF [[0, 3], [2, 8], [6, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1899

theorem s_COVER_Q3_1901 : FcLB (evalCNF [[0, 3], [2, 8], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1081

theorem s_COVER_Q3_1902 : FcLB (evalCNF [[6], [0, 3], [2, 8], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1901

theorem s_COVER_Q3_1903 : FcLB (evalCNF [[0, 3], [2, 8], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1862

theorem s_COVER_Q3_1904 : FcLB (evalCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 0 false = [[3], [1, 2], [2, 8], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 0 true = [[2, 8], [6, 11], [8, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 1 false = [[0, 2], [0, 3], [2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0, 2], [0, 3], [2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 1 true = [[0, 3], [2, 8], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [2, 8], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 2 false = [[8], [0, 1], [0, 3], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[8], [0, 1], [0, 3], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 2 true = [[0, 3], [6, 11], [8, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [6, 11], [8, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 3 false = [[0], [2, 8], [5, 7], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [2, 8], [5, 7], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 3 true = [[2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 5 false = [[0, 3], [1, 6], [2, 8], [3, 7], [6, 11], [8, 10], [0, 1, 2], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[0, 3], [1, 6], [2, 8], [3, 7], [6, 11], [8, 10], [0, 1, 2], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 5 true = [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 6 false = [[11], [0, 3], [1, 5], [2, 8], [8, 10], [0, 1, 2], [3, 5, 7]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 3], [1, 5], [2, 8], [8, 10], [0, 1, 2], [3, 5, 7]] = true := rfl
  have hr1_6 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 6 true = [[0, 3], [2, 8], [8, 10], [0, 1, 2], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 3], [2, 8], [8, 10], [0, 1, 2], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 7 false = [[0, 3], [2, 8], [3, 5], [6, 11], [8, 10], [10, 11], [0, 1, 2], [1, 5, 6]] := rfl
  have hn0_7 : isNormCNF [[0, 3], [2, 8], [3, 5], [6, 11], [8, 10], [10, 11], [0, 1, 2], [1, 5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 7 true = [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 8 false = [[2], [10], [0, 3], [6, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[2], [10], [0, 3], [6, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 8 true = [[0, 3], [6, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 3], [6, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 10 false = [[8], [0, 3], [6, 11], [7, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_10 : isNormCNF [[8], [0, 3], [6, 11], [7, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 10 true = [[0, 3], [2, 8], [6, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 3], [2, 8], [6, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 11 false = [[6], [0, 3], [2, 8], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 3], [2, 8], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] 11 true = [[0, 3], [2, 8], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 3], [2, 8], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1885)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_805)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1891)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1892) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_805)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km3 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1898) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1900)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1902) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1903)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1886) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1888)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1668) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1889)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1891)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1892) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km3 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1898) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1900)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1782) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1902) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1903)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1891) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1891)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1891) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1891)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1891) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1891)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1863) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1891) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1891)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1892) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1892) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1892) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1892) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1892) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1898) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1900)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1892) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1892) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1902) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1903)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1898) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1900) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1896) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1896)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1903) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1896) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1896)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1898) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1898) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1900) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1900)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1905 : FcLB (evalCNF [[8], [0, 3], [7, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 13 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1878

theorem s_COVER_Q3_1906 : FcLB (evalCNF [[0, 3], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1875

theorem s_COVER_Q3_1907 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_810

theorem s_COVER_Q3_1908 : FcLB (evalCNF [[6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1907

theorem s_COVER_Q3_1909 : FcLB (evalCNF [[6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_539

theorem s_COVER_Q3_1910 : FcLB (evalCNF [[0, 3], [1, 5], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1853

theorem s_COVER_Q3_1911 : FcLB (evalCNF [[9], [0, 3], [1, 5], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1910

theorem s_COVER_Q3_1912 : FcLB (evalCNF [[0, 2], [0, 3], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1065

theorem s_COVER_Q3_1913 : FcLB (evalCNF [[0, 3], [7, 10], [8, 10], [0, 1, 2], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1912

theorem s_COVER_Q3_1914 : FcLB (evalCNF [[0, 3], [3, 5], [6, 9], [0, 1, 2], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_919

theorem s_COVER_Q3_1915 : FcLB (evalCNF [[10], [0, 3], [3, 5], [6, 9], [0, 1, 2], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1914

theorem s_COVER_Q3_1916 : FcLB (evalCNF [[3], [1, 2], [6, 9], [8, 10], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_538

theorem s_COVER_Q3_1917 : FcLB (evalCNF [[0, 3], [6, 9], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1916

theorem s_COVER_Q3_1918 : FcLB (evalCNF [[0, 3], [2, 9], [6, 9], [0, 1, 2], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_812

theorem s_COVER_Q3_1919 : FcLB (evalCNF [[10], [0, 3], [2, 9], [6, 9], [0, 1, 2], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1918

theorem s_COVER_Q3_1920 : FcLB (evalCNF [[9], [0, 3], [1, 5], [7, 10], [0, 1, 2], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1853

theorem s_COVER_Q3_1921 : FcLB (evalCNF [[0, 3], [6, 9], [7, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1920

theorem s_COVER_Q3_1922 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [7, 10], [8, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1851

theorem s_COVER_Q3_1923 : FcLB (evalCNF [[0, 1], [0, 3], [7, 10], [8, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1256

theorem s_COVER_Q3_1924 : FcLB (evalCNF [[0, 1], [0, 3], [7, 10], [8, 10], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1922 s_COVER_Q3_1923

theorem s_COVER_Q3_1925 : FcLB (evalCNF [[0, 3], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1924

theorem s_COVER_Q3_1926 : FcLB (evalCNF [[0, 3], [6, 9], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1087

theorem s_COVER_Q3_1927 : FcLB (evalCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]]) 14 :=
  have hn : isNormCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 0 false = [[3], [1, 2], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]] := rfl
  have hr1_0 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 0 true = [[6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7]] := rfl
  have hr0_1 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 1 false = [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] := rfl
  have hn0_1 : isNormCNF [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 1 true = [[0, 3], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 2 false = [[0, 1], [0, 3], [6, 9], [7, 10], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 3], [6, 9], [7, 10], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 2 true = [[0, 3], [6, 9], [7, 10], [8, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [6, 9], [7, 10], [8, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 3 false = [[0], [5, 7], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[0], [5, 7], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 3 true = [[6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 5 false = [[0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 10], [0, 1, 2], [2, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 10], [0, 1, 2], [2, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 5 true = [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [2, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [2, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 6 false = [[9], [0, 3], [1, 5], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]] := rfl
  have hn0_6 : isNormCNF [[9], [0, 3], [1, 5], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]] = true := rfl
  have hr1_6 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 6 true = [[0, 3], [7, 10], [8, 10], [0, 1, 2], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_6 : isNormCNF [[0, 3], [7, 10], [8, 10], [0, 1, 2], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 7 false = [[10], [0, 3], [3, 5], [6, 9], [0, 1, 2], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[10], [0, 3], [3, 5], [6, 9], [0, 1, 2], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 7 true = [[0, 3], [6, 9], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 3], [6, 9], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 8 false = [[10], [0, 3], [2, 9], [6, 9], [0, 1, 2], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[10], [0, 3], [2, 9], [6, 9], [0, 1, 2], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 8 true = [[0, 3], [6, 9], [7, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 3], [6, 9], [7, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_9 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 9 false = [[6], [0, 3], [2, 8], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[6], [0, 3], [2, 8], [7, 10], [8, 10], [0, 1, 2], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 9 true = [[0, 3], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 3], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_10 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 10 false = [[7], [8], [0, 3], [6, 9], [0, 1, 2], [1, 5, 6]] := rfl
  have hn0_10 : isNormCNF [[7], [8], [0, 3], [6, 9], [0, 1, 2], [1, 5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] 10 true = [[0, 3], [6, 9], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 3], [6, 9], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_541) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1908)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_824)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_824)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1915) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1917)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1919) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1921)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1902) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km3 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1926)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1915) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1917)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1919) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1921)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1902) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km3 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1926)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1725) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1909)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1915) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1917)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1919) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1921)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1902) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km3 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1787) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1926)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1911) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1913)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1915) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1915) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1917) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1917)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1915) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1915) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1917) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1917)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1915) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1915) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1917) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1917)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1919) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1919) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1921) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1921)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1919) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1919) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1921) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1921)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1902) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1902) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1925) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1925)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1928 : FcLB (evalCNF [[5, 7], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1666

theorem s_COVER_Q3_1929 : FcLB (evalCNF [[8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1928

theorem s_COVER_Q3_1930 : FcLB (evalCNF [[0, 3], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1929

theorem s_COVER_Q3_1931 : FcLB (evalCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 16 :=
  have hn : isNormCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 false = [[3], [1, 2], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 true = [[8, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 1 false = [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 1 true = [[0, 3], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 false = [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 true = [[0, 3], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 false = [[0], [5, 7], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [5, 7], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 true = [[8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 false = [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[0, 3], [1, 6], [3, 7], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 3], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 3], [8, 10], [0, 1, 2], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 false = [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 3], [1, 5], [8, 10], [9, 11], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 3], [8, 10], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 3], [8, 10], [0, 1, 2], [2, 8, 9], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 false = [[0, 3], [3, 5], [8, 10], [10, 11], [0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 3], [3, 5], [8, 10], [10, 11], [0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 8 false = [[10], [0, 3], [2, 9], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[10], [0, 3], [2, 9], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 3], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 3], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 false = [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 3], [2, 8], [6, 11], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 false = [[8], [0, 3], [7, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[8], [0, 3], [7, 11], [0, 1, 2], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 3], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 3], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[0, 3], [6, 9], [7, 10], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 3], [8, 10], [0, 1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_176) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1742)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904) (fg_km3 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1905) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1927) (fg_km3 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km4 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km5 hn hn1_7 hr1_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1930 rfl (le_of_ble rfl) s_COVER_Q3_1277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1905) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1277) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1927) (fg_km4 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1927)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1520) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1743)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1905) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1927) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1788)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1905) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1927) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1871)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1905) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1872) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1927) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1927)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1876) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1879)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1905) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1927) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1904)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1905) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1905) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1906) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1906)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1932 : FcLB (evalCNF [[3, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1751

theorem s_COVER_Q3_1933 : FcLB (evalCNF [[3, 7], [9, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_253 s_COVER_Q3_1932

theorem s_COVER_Q3_1934 : FcLB (evalCNF [[3, 7], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1933

theorem s_COVER_Q3_1935 : FcLB (evalCNF [[1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1285

theorem s_COVER_Q3_1936 : FcLB (evalCNF [[1, 6], [10, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_381 s_COVER_Q3_1935

theorem s_COVER_Q3_1937 : FcLB (evalCNF [[1, 6], [0, 1, 2], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1936

theorem s_COVER_Q3_1938 : FcLB (evalCNF [[1], [3, 7], [9, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1933

theorem s_COVER_Q3_1939 : FcLB (evalCNF [[3, 7], [0, 1, 2], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_845

theorem s_COVER_Q3_1940 : FcLB (evalCNF [[3], [1, 6], [10, 11], [0, 1, 2], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1936

theorem s_COVER_Q3_1941 : FcLB (evalCNF [[1, 6], [0, 1, 2], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1541

theorem s_COVER_Q3_1942 : FcLB (evalCNF [[3, 4], [3, 7], [4, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1943 : FcLB (evalCNF [[11], [3, 4], [3, 7], [4, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1942

theorem s_COVER_Q3_1944 : FcLB (evalCNF [[3, 4], [3, 7], [4, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1945 : FcLB (evalCNF [[3, 4], [3, 7], [4, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1943 s_COVER_Q3_1944

theorem s_COVER_Q3_1946 : FcLB (evalCNF [[2, 9], [3, 4], [3, 7], [4, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1945

theorem s_COVER_Q3_1947 : FcLB (evalCNF [[1], [2, 9], [3, 4], [3, 7], [4, 10], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1946

theorem s_COVER_Q3_1948 : FcLB (evalCNF [[3, 4], [3, 7], [4, 10], [6, 11], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1943 s_COVER_Q3_1944

theorem s_COVER_Q3_1949 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [4, 10], [6, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1948

theorem s_COVER_Q3_1950 : FcLB (evalCNF [[2], [1, 6], [3, 4], [3, 7], [4, 10], [6, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1949

theorem s_COVER_Q3_1951 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [3, 7], [4, 10], [7, 10, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1952 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [4, 10], [7, 10, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1953 : FcLB (evalCNF [[1], [3, 4], [3, 7], [4, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1944

theorem s_COVER_Q3_1954 : FcLB (evalCNF [[1, 2], [3, 4], [3, 7], [4, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1953

theorem s_COVER_Q3_1955 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9], [3, 4], [3, 7], [4, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 9) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1947 s_COVER_Q3_1950 s_COVER_Q3_1951 s_COVER_Q3_1952 s_COVER_Q3_1954

theorem s_COVER_Q3_1956 : FcLB (evalCNF [[3, 7], [6, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1957 : FcLB (evalCNF [[3, 7], [6, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1410

theorem s_COVER_Q3_1958 : FcLB (evalCNF [[10], [3, 7], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1957

theorem s_COVER_Q3_1959 : FcLB (evalCNF [[3, 7], [4, 10], [6, 11], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1602 s_COVER_Q3_1956 s_COVER_Q3_1606 s_COVER_Q3_1958 s_COVER_Q3_1608

theorem s_COVER_Q3_1960 : FcLB (evalCNF [[3, 7], [4, 10], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1959

theorem s_COVER_Q3_1961 : FcLB (evalCNF [[2, 9], [3, 7], [4, 10], [6, 9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1960

theorem s_COVER_Q3_1962 : FcLB (evalCNF [[1, 6], [3, 7], [4, 10], [6, 9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1960

theorem s_COVER_Q3_1963 : FcLB (evalCNF [[3, 7], [4, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1964 : FcLB (evalCNF [[2], [3, 7], [4, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1963

theorem s_COVER_Q3_1965 : FcLB (evalCNF [[2, 9], [3, 7], [4, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1964

theorem s_COVER_Q3_1966 : FcLB (evalCNF [[6], [2, 9], [3, 7], [4, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1965

theorem s_COVER_Q3_1967 : FcLB (evalCNF [[1], [3, 7], [4, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1963

theorem s_COVER_Q3_1968 : FcLB (evalCNF [[1, 6], [3, 7], [4, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1967

theorem s_COVER_Q3_1969 : FcLB (evalCNF [[9], [1, 6], [3, 7], [4, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1968

theorem s_COVER_Q3_1970 : FcLB (evalCNF [[9], [3, 7], [4, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1963

theorem s_COVER_Q3_1971 : FcLB (evalCNF [[6], [9], [3, 7], [4, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1970

theorem s_COVER_Q3_1972 : FcLB (evalCNF [[1, 6], [2, 9], [3, 7], [4, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1961 s_COVER_Q3_1962 s_COVER_Q3_1966 s_COVER_Q3_1969 s_COVER_Q3_1971

theorem s_COVER_Q3_1973 : FcLB (evalCNF [[3, 7], [4, 10], [6, 11], [0, 3, 4], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1948 s_COVER_Q3_1959

theorem s_COVER_Q3_1974 : FcLB (evalCNF [[3, 7], [4, 10], [0, 3, 4], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1973

theorem s_COVER_Q3_1975 : FcLB (evalCNF [[2, 9], [3, 7], [4, 10], [0, 3, 4], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1974

theorem s_COVER_Q3_1976 : FcLB (evalCNF [[1, 6], [3, 7], [4, 10], [0, 3, 4], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1974

theorem s_COVER_Q3_1977 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1978 : FcLB (evalCNF [[11], [1, 2], [1, 6], [2, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1977

theorem s_COVER_Q3_1979 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1980 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9], [7, 11], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1978 s_COVER_Q3_1979

theorem s_COVER_Q3_1981 : FcLB (evalCNF [[1, 6], [7, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1982 : FcLB (evalCNF [[1, 6], [7, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_340

theorem s_COVER_Q3_1983 : FcLB (evalCNF [[9], [1, 6], [7, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1982

theorem s_COVER_Q3_1984 : FcLB (evalCNF [[1, 6], [2, 9], [7, 11], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_931 s_COVER_Q3_1981 s_COVER_Q3_935 s_COVER_Q3_1983 s_COVER_Q3_937

theorem s_COVER_Q3_1985 : FcLB (evalCNF [[1, 6], [2, 9], [7, 11], [0, 1, 2], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1980 s_COVER_Q3_1984

theorem s_COVER_Q3_1986 : FcLB (evalCNF [[1, 6], [2, 9], [0, 1, 2], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1985

theorem s_COVER_Q3_1987 : FcLB (evalCNF [[1, 6], [2, 9], [4, 10], [0, 1, 2], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1986

theorem s_COVER_Q3_1988 : FcLB (evalCNF [[1, 6], [2, 9], [3, 7], [0, 1, 2], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1986

theorem s_COVER_Q3_1989 : FcLB (evalCNF [[3, 7], [4, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1577 s_COVER_Q3_1746 s_COVER_Q3_1579 s_COVER_Q3_1749 s_COVER_Q3_1514

theorem s_COVER_Q3_1990 : FcLB (evalCNF [[3, 7], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1945 s_COVER_Q3_1989

theorem s_COVER_Q3_1991 : FcLB (evalCNF [[2, 9], [3, 7], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1990

theorem s_COVER_Q3_1992 : FcLB (evalCNF [[1], [2, 9], [3, 7], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1991

theorem s_COVER_Q3_1993 : FcLB (evalCNF [[2, 9], [3, 7], [4, 10], [0, 1, 2], [0, 3, 4], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_944

theorem s_COVER_Q3_1994 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1978 s_COVER_Q3_1979

theorem s_COVER_Q3_1995 : FcLB (evalCNF [[1, 6], [2, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_908 s_COVER_Q3_1280 s_COVER_Q3_910 s_COVER_Q3_1283 s_COVER_Q3_629

theorem s_COVER_Q3_1996 : FcLB (evalCNF [[1, 6], [2, 9], [10, 11], [0, 1, 2], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1994 s_COVER_Q3_1995

theorem s_COVER_Q3_1997 : FcLB (evalCNF [[1, 6], [2, 9], [4, 10], [10, 11], [0, 1, 2], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1996

theorem s_COVER_Q3_1998 : FcLB (evalCNF [[3], [1, 6], [2, 9], [4, 10], [10, 11], [0, 1, 2], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1997

theorem s_COVER_Q3_1999 : FcLB (evalCNF [[1, 6], [2, 9], [4, 10], [0, 1, 2], [0, 3, 4], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1615

end FcKernel.Certs
