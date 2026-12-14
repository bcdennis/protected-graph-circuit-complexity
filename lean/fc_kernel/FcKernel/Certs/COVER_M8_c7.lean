import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c3
import FcKernel.Certs.COVER_M8_c4
import FcKernel.Certs.COVER_M8_c5
import FcKernel.Certs.COVER_M8_c6

namespace FcKernel.Certs

theorem s_COVER_M8_1750 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1751 : FcLB (evalCNF [[3, 4], [4, 5], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1752 : FcLB (evalCNF [[3, 4], [3, 11], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1753 : FcLB (evalCNF [[4, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1409

theorem s_COVER_M8_1754 : FcLB (evalCNF [[3], [4, 5]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1753

theorem s_COVER_M8_1755 : FcLB (evalCNF [[3], [6], [4, 5]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1754

theorem s_COVER_M8_1756 : FcLB (evalCNF [[5], [3, 4]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1410

theorem s_COVER_M8_1757 : FcLB (evalCNF [[5], [11], [3, 4]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1756

theorem s_COVER_M8_1758 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  have hn : isNormCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 false = [[4], [11], [5, 6]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 true = [[4, 5], [5, 6], [6, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 false = [[3], [5], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 true = [[3, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 false = [[4], [6], [3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 true = [[3, 4], [3, 11], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 4], [3, 11], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 false = [[5], [11], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 true = [[3, 4], [3, 11], [4, 5]] := rfl
  have hr0_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 false = [[3], [6], [4, 5]] := rfl
  have hn0_11 : isNormCNF [[3], [6], [4, 5]] = true := rfl
  have hr1_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 true = [[3, 4], [4, 5], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1734 rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1722)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1733 rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1724)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1757 rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1755 rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1734 rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1722)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1757 rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1734 rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1722)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1757 rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1755 rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1757 rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1750)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1759 : FcLB (evalCNF [[3, 4], [3, 11], [5, 6], [6, 11], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1758

theorem s_COVER_M8_1760 : FcLB (evalCNF [[3, 4], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1759

theorem s_COVER_M8_1761 : FcLB (evalCNF [[5, 6], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1760

theorem s_COVER_M8_1762 : FcLB (evalCNF [[0, 8], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1761

theorem s_COVER_M8_1763 : FcLB (evalCNF [[0, 8], [1, 2], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1715

theorem s_COVER_M8_1764 : FcLB (evalCNF [[0, 8], [1, 2], [5, 6], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1763

theorem s_COVER_M8_1765 : FcLB (evalCNF [[8], [1, 2], [1, 9], [5, 6], [5, 9], [6, 11], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1719

theorem s_COVER_M8_1766 : FcLB (evalCNF [[5], [1, 2], [3, 8], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_905

theorem s_COVER_M8_1767 : FcLB (evalCNF [[1, 2], [3, 8], [5, 6], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_905

theorem s_COVER_M8_1768 : FcLB (evalCNF [[1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1766 s_COVER_M8_1767

theorem s_COVER_M8_1769 : FcLB (evalCNF [[0, 8], [1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1765 s_COVER_M8_1768

theorem s_COVER_M8_1770 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1771 : FcLB (evalCNF [[11], [4, 5], [4, 8], [5, 6]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1770

theorem s_COVER_M8_1772 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1773 : FcLB (evalCNF [[2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1771 s_COVER_M8_1772

theorem s_COVER_M8_1774 : FcLB (evalCNF [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1773

theorem s_COVER_M8_1775 : FcLB (evalCNF [[0, 8], [4, 5], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1776 : FcLB (evalCNF [[1], [0, 8], [4, 5], [4, 8]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1775

theorem s_COVER_M8_1777 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1778 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1776 s_COVER_M8_1777

theorem s_COVER_M8_1779 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1778

theorem s_COVER_M8_1780 : FcLB (evalCNF [[8], [4, 5], [5, 6], [6, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1724

theorem s_COVER_M8_1781 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1782 : FcLB (evalCNF [[0, 8], [4, 5], [4, 8], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1780 s_COVER_M8_1781

theorem s_COVER_M8_1783 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1782

theorem s_COVER_M8_1784 : FcLB (evalCNF [[4, 5], [5, 6], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1785 : FcLB (evalCNF [[2], [4, 5], [5, 6], [6, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1784

theorem s_COVER_M8_1786 : FcLB (evalCNF [[2, 11], [4, 5], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1787 : FcLB (evalCNF [[1, 2], [2, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1785 s_COVER_M8_1786

theorem s_COVER_M8_1788 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1787

theorem s_COVER_M8_1789 : FcLB (evalCNF [[2, 11], [5, 6], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1790 : FcLB (evalCNF [[1], [2, 11], [5, 6], [6, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1789

theorem s_COVER_M8_1791 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1790 s_COVER_M8_968

theorem s_COVER_M8_1792 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1791

theorem s_COVER_M8_1793 : FcLB (evalCNF [[2, 11], [5, 6], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1794 : FcLB (evalCNF [[4], [2, 11], [5, 6], [6, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1793

theorem s_COVER_M8_1795 : FcLB (evalCNF [[2, 11], [4, 5], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1796 : FcLB (evalCNF [[2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1794 s_COVER_M8_1795

theorem s_COVER_M8_1797 : FcLB (evalCNF [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1796

theorem s_COVER_M8_1798 : FcLB (evalCNF [[1, 2], [2, 11], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1799 : FcLB (evalCNF [[0], [1, 2], [2, 11], [6, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1798

theorem s_COVER_M8_1800 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1801 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [6, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1799 s_COVER_M8_1800

theorem s_COVER_M8_1802 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1801

theorem s_COVER_M8_1803 : FcLB (evalCNF [[0], [4, 5], [4, 8], [5, 6]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1451

theorem s_COVER_M8_1804 : FcLB (evalCNF [[0, 8], [4, 5], [4, 8], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1805 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1803 s_COVER_M8_1804

theorem s_COVER_M8_1806 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1805

theorem s_COVER_M8_1807 : FcLB (evalCNF [[8], [2, 11], [4, 5], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1795

theorem s_COVER_M8_1808 : FcLB (evalCNF [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1807

theorem s_COVER_M8_1809 : FcLB (evalCNF [[0], [4, 5], [4, 8], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1772

theorem s_COVER_M8_1810 : FcLB (evalCNF [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1809

theorem s_COVER_M8_1811 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1812 : FcLB (evalCNF [[6], [0, 1], [0, 8], [1, 2], [2, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1811

theorem s_COVER_M8_1813 : FcLB (evalCNF [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1812

theorem s_COVER_M8_1814 : FcLB (evalCNF [[8], [0, 1], [1, 2], [2, 11], [6, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1800

theorem s_COVER_M8_1815 : FcLB (evalCNF [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1814

theorem s_COVER_M8_1816 : FcLB (evalCNF [[0], [1, 2], [2, 11], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_968

theorem s_COVER_M8_1817 : FcLB (evalCNF [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1816

theorem s_COVER_M8_1818 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1819 : FcLB (evalCNF [[5], [0, 1], [0, 8], [1, 2], [4, 8]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1818

theorem s_COVER_M8_1820 : FcLB (evalCNF [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1819

theorem s_COVER_M8_1821 : FcLB (evalCNF [[1], [0, 8], [4, 5], [4, 8], [5, 6]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1804

theorem s_COVER_M8_1822 : FcLB (evalCNF [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1821

theorem s_COVER_M8_1823 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 false = [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 true = [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 false = [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 true = [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 false = [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 true = [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 false = [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 true = [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 false = [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 false = [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 false = [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 true = [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 false = [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 true = [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1808 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1808 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1808 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1808 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1808 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1808 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1808 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1815 rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1810 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1810 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1815 rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1792)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1815 rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1792)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1813 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1779)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1824 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [4, 5], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1823

theorem s_COVER_M8_1825 : FcLB (evalCNF [[1, 2], [3, 4], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1737

theorem s_COVER_M8_1826 : FcLB (evalCNF [[0], [1, 2], [3, 4], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1825

theorem s_COVER_M8_1827 : FcLB (evalCNF [[0, 8], [0, 9], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1828 : FcLB (evalCNF [[0, 8], [0, 9], [4, 5, 9]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1827

theorem s_COVER_M8_1829 : FcLB (evalCNF [[0, 8], [0, 9], [3, 4, 8], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1617 s_COVER_M8_1828

theorem s_COVER_M8_1830 : FcLB (evalCNF [[6], [0, 8], [0, 9], [3, 4, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1829

theorem s_COVER_M8_1831 : FcLB (evalCNF [[0, 8], [0, 9], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1832 : FcLB (evalCNF [[0, 8], [0, 9], [3, 4, 8]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1831

theorem s_COVER_M8_1833 : FcLB (evalCNF [[0, 8], [0, 9], [3, 4, 8], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1365 s_COVER_M8_1832

theorem s_COVER_M8_1834 : FcLB (evalCNF [[0, 8], [0, 9], [5, 6], [3, 4, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1833

theorem s_COVER_M8_1835 : FcLB (evalCNF [[0, 8], [0, 9], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1830 s_COVER_M8_1834

theorem s_COVER_M8_1836 : FcLB (evalCNF [[2], [0, 8], [0, 9], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1835

theorem s_COVER_M8_1837 : FcLB (evalCNF [[4], [11], [5, 6]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1608

theorem s_COVER_M8_1838 : FcLB (evalCNF [[4, 5]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_506

theorem s_COVER_M8_1839 : FcLB (evalCNF [[6], [4, 5]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1838

theorem s_COVER_M8_1840 : FcLB (evalCNF [[3], [6], [4, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1839

theorem s_COVER_M8_1841 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  have hn : isNormCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 false = [[4], [11], [5, 6]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 true = [[4, 5], [5, 6], [6, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 false = [[3], [5], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 true = [[3, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 false = [[4], [6], [3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 true = [[3, 4], [3, 11], [6, 11]] := rfl
  have hr0_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 false = [[5], [11], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 true = [[3, 4], [3, 11], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[3, 4], [3, 11], [4, 5]] = true := rfl
  have hr0_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 false = [[3], [6], [4, 5]] := rfl
  have hn0_11 : isNormCNF [[3], [6], [4, 5]] = true := rfl
  have hr1_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 true = [[3, 4], [4, 5], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1837 rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1784)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1728 rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1837 rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1784)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1837 rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1784)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1728 rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1731 rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1840 rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1728 rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1725)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1728 rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1725)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1731 rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1723)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1842 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [6, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1841

theorem s_COVER_M8_1843 : FcLB (evalCNF [[3, 11], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1842

theorem s_COVER_M8_1844 : FcLB (evalCNF [[0, 8], [3, 11], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1843

theorem s_COVER_M8_1845 : FcLB (evalCNF [[1], [0, 8], [3, 11], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1844

theorem s_COVER_M8_1846 : FcLB (evalCNF [[1], [0, 8], [3, 11], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1844

theorem s_COVER_M8_1847 : FcLB (evalCNF [[1], [0, 8], [4, 8], [4, 9]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1740

theorem s_COVER_M8_1848 : FcLB (evalCNF [[0, 8], [1, 2], [4, 8], [4, 9], [0, 1, 9]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1847 s_COVER_M8_1478

theorem s_COVER_M8_1849 : FcLB (evalCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1848 s_COVER_M8_1638

theorem s_COVER_M8_1850 : FcLB (evalCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1493 s_COVER_M8_1849

theorem s_COVER_M8_1851 : FcLB (evalCNF [[6], [0, 8], [1, 2], [4, 9], [0, 1, 9], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1850

theorem s_COVER_M8_1852 : FcLB (evalCNF [[0, 8], [4, 5], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1853 : FcLB (evalCNF [[6], [0, 8], [4, 5], [4, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1852

theorem s_COVER_M8_1854 : FcLB (evalCNF [[0, 8], [4, 5], [4, 8], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1855 : FcLB (evalCNF [[0, 8], [4, 5], [4, 8], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1853 s_COVER_M8_1854

theorem s_COVER_M8_1856 : FcLB (evalCNF [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1855

theorem s_COVER_M8_1857 : FcLB (evalCNF [[0, 1], [0, 8], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1858 : FcLB (evalCNF [[2], [0, 1], [0, 8], [4, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1857

theorem s_COVER_M8_1859 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1860 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1858 s_COVER_M8_1859

theorem s_COVER_M8_1861 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1860

theorem s_COVER_M8_1862 : FcLB (evalCNF [[0], [4, 5], [4, 8], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1781

theorem s_COVER_M8_1863 : FcLB (evalCNF [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1862

theorem s_COVER_M8_1864 : FcLB (evalCNF [[1], [0, 8], [4, 5], [4, 8], [5, 6]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1854

theorem s_COVER_M8_1865 : FcLB (evalCNF [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1864

theorem s_COVER_M8_1866 : FcLB (evalCNF [[5], [0, 1], [1, 2], [2, 11], [6, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1800

theorem s_COVER_M8_1867 : FcLB (evalCNF [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1866

theorem s_COVER_M8_1868 : FcLB (evalCNF [[1], [2, 11], [4, 5], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1786

theorem s_COVER_M8_1869 : FcLB (evalCNF [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1868

theorem s_COVER_M8_1870 : FcLB (evalCNF [[4], [0, 1], [0, 8], [1, 2], [2, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1811

theorem s_COVER_M8_1871 : FcLB (evalCNF [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1870

theorem s_COVER_M8_1872 : FcLB (evalCNF [[2], [0, 1], [0, 8], [4, 5], [4, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1777

theorem s_COVER_M8_1873 : FcLB (evalCNF [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1872

theorem s_COVER_M8_1874 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 false = [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 true = [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 false = [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 true = [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 false = [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 true = [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 false = [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 true = [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 false = [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 false = [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 false = [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 true = [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 false = [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 true = [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1865 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1865 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1867 rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1792)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1817 rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1875 : FcLB (evalCNF [[0, 8], [1, 2], [2, 11], [4, 8], [5, 6], [6, 11], [0, 1, 9], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1874

theorem s_COVER_M8_1876 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 false = [[2], [9], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 true = [[2, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 false = [[1], [11], [5, 6], [5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [5, 6], [5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 true = [[1, 9], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 false = [[6], [9], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 true = [[1, 2], [1, 9], [2, 11], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 11], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 false = [[5], [11], [1, 2], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [1, 2], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 true = [[1, 2], [1, 9], [2, 11], [5, 9]] := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 false = [[1], [5], [2, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 true = [[1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 false = [[2], [6], [1, 9], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [1, 9], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 true = [[1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_637 rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_626)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_637 rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_626)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_640 rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_637 rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_626)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_637 rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_626) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_626)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_640 rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_643 rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_640 rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_627)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_643 rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_634 rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_640 rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_627)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_640 rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_627) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_627)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_643 rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_630)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1877 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [6, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1876

theorem s_COVER_M8_1878 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1877

theorem s_COVER_M8_1879 : FcLB (evalCNF [[8], [1, 2], [1, 9], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1878

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_1880 : FcLB (evalCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 14 :=
  have hn : isNormCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 0 false = [[8], [1, 2], [1, 9], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 2], [1, 9], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 0 true = [[1, 2], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 1 false = [[2], [0, 8], [0, 9], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 8], [0, 9], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 1 true = [[0, 8], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 2 false = [[1], [0, 8], [3, 11], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [0, 8], [3, 11], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 2 true = [[0, 8], [5, 6], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [5, 6], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 3 false = [[0, 8], [1, 2], [2, 11], [4, 8], [5, 6], [6, 11], [0, 1, 9], [4, 5, 9]] := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 3 true = [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [4, 5, 9]] := rfl
  have hr0_4 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 4 false = [[0, 8], [1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 8], [1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 4 true = [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 5 false = [[6], [0, 8], [1, 2], [4, 9], [0, 1, 9], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 8], [1, 2], [4, 9], [0, 1, 9], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 5 true = [[0, 8], [1, 2], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [1, 2], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 6 false = [[5], [11], [0, 8], [1, 2], [0, 1, 9], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 8], [1, 2], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 6 true = [[0, 8], [1, 2], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [1, 2], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 8 false = [[0], [1, 2], [3, 4], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 2], [3, 4], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 8 true = [[1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 9 false = [[0, 1], [0, 8], [1, 2], [4, 5], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [0, 8], [1, 2], [4, 5], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 9 true = [[0, 8], [1, 2], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [1, 2], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 11 false = [[6], [0, 8], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 8], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] 11 true = [[0, 8], [1, 2], [5, 6], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [1, 2], [5, 6], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1739) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1739)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1739) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1739)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1739) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1739)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1739) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1739)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1739) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1739)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1739) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1739)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1739) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1739)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1879) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1739) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1739)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1749) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1749)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1762)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1762) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1762)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1717) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1762) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1721) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1721)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1824) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1824) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1762)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1845) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1749) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1749) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1749) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1749) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1749)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1875) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1683)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km3 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1721)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1824) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1769)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1717) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1683) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1721) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1721)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1824) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1824) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1683)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1721) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1721)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1824) (fg_km4 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1824) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1824) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1824) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1824) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1721)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1764)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1881 : FcLB (evalCNF [[5, 6], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1536

theorem s_COVER_M8_1882 : FcLB (evalCNF [[4, 5], [5, 6], [7, 8], [3, 4, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1883 : FcLB (evalCNF [[3, 11], [7, 8], [7, 11], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1884 : FcLB (evalCNF [[3, 11], [7, 8], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1885 : FcLB (evalCNF [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1883 s_COVER_M8_1884

theorem s_COVER_M8_1886 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [3, 4, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1887 : FcLB (evalCNF [[4, 5], [5, 6], [7, 8], [6, 7, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1888 : FcLB (evalCNF [[4, 5], [7, 8], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1889 : FcLB (evalCNF [[3, 11], [4, 5], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1890 : FcLB (evalCNF [[4, 5], [7, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1453

theorem s_COVER_M8_1891 : FcLB (evalCNF [[3], [4, 5], [7, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1890

theorem s_COVER_M8_1892 : FcLB (evalCNF [[3, 11]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_24

theorem s_COVER_M8_1893 : FcLB (evalCNF [[4], [3, 11]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1892

theorem s_COVER_M8_1894 : FcLB (evalCNF [[3, 11], [4, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1893

theorem s_COVER_M8_1895 : FcLB (evalCNF [[8], [3, 11], [4, 5]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1894

theorem s_COVER_M8_1896 : FcLB (evalCNF [[8], [4, 5]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1753

theorem s_COVER_M8_1897 : FcLB (evalCNF [[3], [8], [4, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1896

theorem s_COVER_M8_1898 : FcLB (evalCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1888 s_COVER_M8_1889 s_COVER_M8_1891 s_COVER_M8_1895 s_COVER_M8_1897

theorem s_COVER_M8_1899 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [6, 7, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1900 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1901 : FcLB (evalCNF [[8], [3, 11], [4, 5], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1900

theorem s_COVER_M8_1902 : FcLB (evalCNF [[4, 5], [5, 6], [6, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1903 : FcLB (evalCNF [[3], [4, 5], [5, 6], [6, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1902

theorem s_COVER_M8_1904 : FcLB (evalCNF [[3, 11], [7, 8], [7, 11], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1905 : FcLB (evalCNF [[5], [3, 11], [7, 8], [7, 11], [3, 4, 8]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1904

theorem s_COVER_M8_1906 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1907 : FcLB (evalCNF [[7], [3, 4], [3, 11], [4, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1906

theorem s_COVER_M8_1908 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1909 : FcLB (evalCNF [[11], [4, 5], [4, 8], [5, 6], [7, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1908

theorem s_COVER_M8_1910 : FcLB (evalCNF [[3, 11], [5, 6], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1911 : FcLB (evalCNF [[3, 11], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1912 : FcLB (evalCNF [[3, 11], [5, 6]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1732

theorem s_COVER_M8_1913 : FcLB (evalCNF [[7], [3, 11], [5, 6]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1912

theorem s_COVER_M8_1914 : FcLB (evalCNF [[11], [7, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1452

theorem s_COVER_M8_1915 : FcLB (evalCNF [[3, 11], [7, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1914

theorem s_COVER_M8_1916 : FcLB (evalCNF [[6], [3, 11], [7, 8]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1915

theorem s_COVER_M8_1917 : FcLB (evalCNF [[6], [3, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1892

theorem s_COVER_M8_1918 : FcLB (evalCNF [[6], [7], [3, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1917

theorem s_COVER_M8_1919 : FcLB (evalCNF [[3, 11], [5, 6], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1910 s_COVER_M8_1911 s_COVER_M8_1913 s_COVER_M8_1916 s_COVER_M8_1918

theorem s_COVER_M8_1920 : FcLB (evalCNF [[5], [3, 8], [3, 11], [7, 8], [6, 7, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1000

theorem s_COVER_M8_1921 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  have hn : isNormCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 3 false = [[11], [4, 5], [4, 8], [5, 6], [7, 8]] := rfl
  have hr1_3 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 3 true = [[4, 5], [5, 6], [7, 8], [6, 7, 11]] := rfl
  have hr0_4 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 4 false = [[5], [3, 8], [3, 11], [7, 8], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [3, 8], [3, 11], [7, 8], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 4 true = [[3, 11], [5, 6], [7, 8], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 11], [5, 6], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 5 false = [[4], [6], [3, 11], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [3, 11], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 5 true = [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 6 false = [[5], [3, 11], [7, 8], [7, 11], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [3, 11], [7, 8], [7, 11], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 6 true = [[3, 11], [4, 5], [7, 8], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 7 false = [[8], [3, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_7 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 7 true = [[3, 11], [4, 5], [5, 6], [3, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[3, 11], [4, 5], [5, 6], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 8 false = [[7], [3, 4], [3, 11], [4, 5], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[7], [3, 4], [3, 11], [4, 5], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 8 true = [[3, 11], [4, 5], [5, 6], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 11], [4, 5], [5, 6], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 11 false = [[3], [4, 5], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_11 : isNormCNF [[3], [4, 5], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 11 true = [[4, 5], [5, 6], [7, 8], [3, 4, 8]] := rfl
  have hn1_11 : isNormCNF [[4, 5], [5, 6], [7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1920) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1885) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1919) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1905) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1898) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1905) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1898)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1907) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1907) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1905) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1898) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1885) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1885) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1907) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1885) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1885) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1885)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1907) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1907) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1922 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1842

theorem s_COVER_M8_1923 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1921 s_COVER_M8_1922

theorem s_COVER_M8_1924 : FcLB (evalCNF [[4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1923

theorem s_COVER_M8_1925 : FcLB (evalCNF [[5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1924

theorem s_COVER_M8_1926 : FcLB (evalCNF [[6], [8], [4, 5]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1839

theorem s_COVER_M8_1927 : FcLB (evalCNF [[4], [7], [5, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1608

theorem s_COVER_M8_1928 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  have hn : isNormCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 false = [[5], [8], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 true = [[5, 6], [6, 7], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 false = [[4], [6], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 true = [[4, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[4, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 false = [[5], [7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 true = [[4, 5], [4, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [4, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 false = [[6], [8], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 true = [[4, 5], [4, 8], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[4, 5], [4, 8], [5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 false = [[4], [7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 true = [[4, 5], [5, 6], [6, 7]] := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1454 rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1450)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1457 rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1926 rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1927 rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1454 rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1450)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1454 rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1450)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1927 rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1926 rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1927 rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1927 rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1929 : FcLB (evalCNF [[4, 8], [5, 6], [6, 7], [7, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1928

theorem s_COVER_M8_1930 : FcLB (evalCNF [[5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1929

theorem s_COVER_M8_1931 : FcLB (evalCNF [[5, 6], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1930

theorem s_COVER_M8_1932 : FcLB (evalCNF [[1, 9], [5, 6], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1931

theorem s_COVER_M8_1933 : FcLB (evalCNF [[2, 11], [5, 6], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1934 : FcLB (evalCNF [[5, 6], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1935 : FcLB (evalCNF [[2, 11]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_24

theorem s_COVER_M8_1936 : FcLB (evalCNF [[6], [2, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1935

theorem s_COVER_M8_1937 : FcLB (evalCNF [[2, 11], [5, 6]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1936

theorem s_COVER_M8_1938 : FcLB (evalCNF [[7], [2, 11], [5, 6]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1937

theorem s_COVER_M8_1939 : FcLB (evalCNF [[6], [7, 8]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1452

theorem s_COVER_M8_1940 : FcLB (evalCNF [[5, 6], [7, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1939

theorem s_COVER_M8_1941 : FcLB (evalCNF [[11], [5, 6], [7, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1940

theorem s_COVER_M8_1942 : FcLB (evalCNF [[7], [11], [5, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1732

theorem s_COVER_M8_1943 : FcLB (evalCNF [[2, 11], [5, 6], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1933 s_COVER_M8_1934 s_COVER_M8_1938 s_COVER_M8_1941 s_COVER_M8_1942

theorem s_COVER_M8_1944 : FcLB (evalCNF [[1], [2, 11], [5, 6], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1943

theorem s_COVER_M8_1945 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1943

theorem s_COVER_M8_1946 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [7, 8], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1944 s_COVER_M8_1945

theorem s_COVER_M8_1947 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1946

theorem s_COVER_M8_1948 : FcLB (evalCNF [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_661 s_COVER_M8_1911

theorem s_COVER_M8_1949 : FcLB (evalCNF [[3, 11], [5, 6], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1950 : FcLB (evalCNF [[3, 11], [5, 6]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1917

theorem s_COVER_M8_1951 : FcLB (evalCNF [[7], [3, 11], [5, 6]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1950

theorem s_COVER_M8_1952 : FcLB (evalCNF [[3, 11], [5, 6], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1949 s_COVER_M8_1934 s_COVER_M8_1951 s_COVER_M8_1941 s_COVER_M8_1942

theorem s_COVER_M8_1953 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1954 : FcLB (evalCNF [[7], [3, 4], [3, 11], [4, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1953

theorem s_COVER_M8_1955 : FcLB (evalCNF [[4, 5], [5, 6], [6, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1956 : FcLB (evalCNF [[3], [4, 5], [5, 6], [6, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1955

theorem s_COVER_M8_1957 : FcLB (evalCNF [[4, 5], [7, 8], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1958 : FcLB (evalCNF [[4, 5], [7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1896

theorem s_COVER_M8_1959 : FcLB (evalCNF [[3], [4, 5], [7, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1958

theorem s_COVER_M8_1960 : FcLB (evalCNF [[8], [3, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1892

theorem s_COVER_M8_1961 : FcLB (evalCNF [[3, 11], [7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1960

theorem s_COVER_M8_1962 : FcLB (evalCNF [[4], [3, 11], [7, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1961

theorem s_COVER_M8_1963 : FcLB (evalCNF [[3], [4], [7, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1453

theorem s_COVER_M8_1964 : FcLB (evalCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1957 s_COVER_M8_1884 s_COVER_M8_1959 s_COVER_M8_1962 s_COVER_M8_1963

theorem s_COVER_M8_1965 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  have hn : isNormCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 3 false = [[11], [4, 5], [4, 8], [5, 6], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[11], [4, 5], [4, 8], [5, 6], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 3 true = [[4, 5], [5, 6], [7, 8], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [5, 6], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 4 false = [[5], [3, 8], [3, 11], [7, 8], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [3, 8], [3, 11], [7, 8], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 4 true = [[3, 11], [5, 6], [7, 8], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 11], [5, 6], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 5 false = [[4], [6], [3, 11], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [3, 11], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 5 true = [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 6 false = [[5], [3, 11], [7, 8], [7, 11], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [3, 11], [7, 8], [7, 11], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 6 true = [[3, 11], [4, 5], [7, 8], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 7 false = [[8], [3, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hr1_7 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 7 true = [[3, 11], [4, 5], [5, 6], [3, 4, 8]] := rfl
  have hr0_8 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 8 false = [[7], [3, 4], [3, 11], [4, 5], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[7], [3, 4], [3, 11], [4, 5], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 8 true = [[3, 11], [4, 5], [5, 6], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 11], [4, 5], [5, 6], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 11 false = [[3], [4, 5], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_11 : isNormCNF [[3], [4, 5], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 11 true = [[4, 5], [5, 6], [7, 8], [3, 4, 8]] := rfl
  have hn1_11 : isNormCNF [[4, 5], [5, 6], [7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1948) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1920) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1948) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1952) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1920) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1920) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1952) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1952)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1956) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1956) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1905) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1964) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1948) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1948)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1948) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1948)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1956) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1948) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1948)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1956) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1956) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1966 : FcLB (evalCNF [[6], [3, 8], [3, 11], [7, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_665

theorem s_COVER_M8_1967 : FcLB (evalCNF [[3, 8], [3, 11], [5, 6], [7, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1966 s_COVER_M8_1000

theorem s_COVER_M8_1968 : FcLB (evalCNF [[3, 11], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1967 s_COVER_M8_1919

theorem s_COVER_M8_1969 : FcLB (evalCNF [[3, 11], [5, 6], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1965 s_COVER_M8_1968

theorem s_COVER_M8_1970 : FcLB (evalCNF [[5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1969

theorem s_COVER_M8_1971 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 false = [[2], [9], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 true = [[2, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 false = [[1], [11], [5, 6], [5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [5, 6], [5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 true = [[1, 9], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 false = [[6], [9], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 true = [[1, 2], [1, 9], [2, 11], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 11], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 false = [[5], [11], [1, 2], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [1, 2], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 true = [[1, 2], [1, 9], [2, 11], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 false = [[1], [5], [2, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 true = [[1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 false = [[2], [6], [1, 9], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [1, 9], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 true = [[1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_634 rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_634 rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_630) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_628)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1972 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [6, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1971

theorem s_COVER_M8_1973 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1972

theorem s_COVER_M8_1974 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [2, 3, 11], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1973

theorem s_COVER_M8_1975 : FcLB (evalCNF [[3], [9], [1, 2]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1393

theorem s_COVER_M8_1976 : FcLB (evalCNF [[1, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_406

theorem s_COVER_M8_1977 : FcLB (evalCNF [[2], [1, 9]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1976

theorem s_COVER_M8_1978 : FcLB (evalCNF [[2], [4], [1, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1977

theorem s_COVER_M8_1979 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 false = [[2], [9], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 true = [[2, 3], [3, 4], [4, 9]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 false = [[1], [3], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 true = [[1, 9], [3, 4], [4, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [4, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 false = [[2], [4], [1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 true = [[1, 2], [1, 9], [4, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [4, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 false = [[3], [9], [1, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [1, 2]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 true = [[1, 2], [1, 9], [2, 3]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 false = [[1], [4], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[1], [4], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 true = [[1, 2], [2, 3], [3, 4]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 4]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1412 rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1407)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1412 rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1407)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1412 rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1407)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1412 rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1407)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1415 rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1406)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1975 rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1415 rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1406)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1975 rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1978 rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1408)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1975 rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_430)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1980 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1979

theorem s_COVER_M8_1981 : FcLB (evalCNF [[1, 2], [1, 9], [3, 4], [2, 3, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1980

theorem s_COVER_M8_1982 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1981

theorem s_COVER_M8_1983 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1982

theorem s_COVER_M8_1984 : FcLB (evalCNF [[1], [3, 8], [7, 8], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1006

theorem s_COVER_M8_1985 : FcLB (evalCNF [[1, 2], [3, 8], [7, 8], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1002

theorem s_COVER_M8_1986 : FcLB (evalCNF [[1, 2], [1, 9], [3, 8], [7, 8], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1984 s_COVER_M8_1985

theorem s_COVER_M8_1987 : FcLB (evalCNF [[1, 2], [1, 9], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1986

theorem s_COVER_M8_1988 : FcLB (evalCNF [[1], [4], [2, 3]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1484

theorem s_COVER_M8_1989 : FcLB (evalCNF [[2], [3, 4]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1729

theorem s_COVER_M8_1990 : FcLB (evalCNF [[2], [9], [3, 4]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1989

theorem s_COVER_M8_1991 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 false = [[2], [9], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 true = [[2, 3], [3, 4], [4, 9]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 false = [[1], [3], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 true = [[1, 9], [3, 4], [4, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [4, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 false = [[2], [4], [1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 true = [[1, 2], [1, 9], [4, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [4, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 false = [[3], [9], [1, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [1, 2]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 true = [[1, 2], [1, 9], [2, 3]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 false = [[1], [4], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[1], [4], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 true = [[1, 2], [2, 3], [3, 4]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 4]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1990 rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1432)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1990 rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1432)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1990 rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1432)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1990 rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1432)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1978 rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1975 rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1988 rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1978 rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1408)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1978 rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1408)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1988 rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1992 : FcLB (evalCNF [[1, 2], [1, 9], [3, 4], [4, 9], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1991

theorem s_COVER_M8_1993 : FcLB (evalCNF [[1, 2], [1, 9], [3, 4], [2, 3, 11], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1992

theorem s_COVER_M8_1994 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1993

theorem s_COVER_M8_1995 : FcLB (evalCNF [[1, 2], [1, 9], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1994

theorem s_COVER_M8_1996 : FcLB (evalCNF [[5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1968

theorem s_COVER_M8_1997 : FcLB (evalCNF [[1, 2], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1996

theorem s_COVER_M8_1998 : FcLB (evalCNF [[8], [1, 2], [1, 9], [2, 11], [5, 6], [6, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1972

theorem s_COVER_M8_1999 : FcLB (evalCNF [[1, 9], [4, 8], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
