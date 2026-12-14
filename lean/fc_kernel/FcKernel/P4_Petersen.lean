import FcKernel.P4_Helpers
import FcKernel.StarAttach
import FcKernel.Theorem3
import FcKernel.Theorem4
import FcKernel.Certs.P4_Petersen_n0_cov
import FcKernel.Certs.P4_Petersen_n1_cov
import FcKernel.Certs.P4_Petersen_n2_direct
import FcKernel.Certs.P4_Petersen_n3_cov
import FcKernel.Certs.P4_Petersen_n4_cov
import FcKernel.Certs.P4_Petersen_n5_direct
import FcKernel.Certs.P4_Petersen_n6_direct
import FcKernel.Certs.P4_Petersen_n7_direct
import FcKernel.Certs.P4_Petersen_n8_cov
import FcKernel.Certs.P4_Petersen_n9_cov
import FcKernel.Certs.P4_Petersen_n11_cov
import FcKernel.Certs.P4_Petersen_n12_cov
import FcKernel.Certs.P4_Petersen_n15_direct
import FcKernel.Certs.P4_Petersen_n16_cov
import FcKernel.Certs.P4_Petersen_n17_direct
import FcKernel.Certs.P4_Petersen_n18_cov
import FcKernel.Certs.P4_Petersen_n21_direct
import FcKernel.Certs.P4_Petersen_n22_direct
import FcKernel.Certs.P4_Petersen_n23_direct
import FcKernel.Certs.P4_Petersen_n24_direct
import FcKernel.Certs.P4_Petersen_n25_direct
import FcKernel.Certs.P4_Petersen_n26_direct
import FcKernel.Certs.P4_Petersen_n27_direct

namespace FcKernel.P4_Petersen

open FcKernel FcKernel.P4 FcKernel.Certs

/-!
# Milestone 3B: Pure-Kernel Lean 4 Exact Complexity of the Petersen Graph `Petersen^+ = 34`

100% pure Lean 4.36.0 kernel verification (`Init`/`Std` only, ZERO `sorry`, ZERO `native_decide`,
ZERO extra axioms), replaying all 37 nodes of the Petersen certificate DAG (`88,465` formal FC
derivation steps across 23 `.cert` modules + 5 Theorem 1 star-peeling reductions + 9 exact
pseudoforest base cases proved via Theorems 1, 3, and 4 + `pin1_add`) and matching UB `ν = 5`!
-/

def graph_p0 : FinGraph := mkFinGraph 10 [(0, 1), (0, 5), (5, 7), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p1 : FinGraph := mkFinGraph 10 [(0, 5), (5, 7), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p2 : FinGraph := mkFinGraph 10 [(5, 7), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p3 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p4 : FinGraph := mkFinGraph 10 [(0, 5), (5, 7), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p5 : FinGraph := mkFinGraph 10 [(1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p6 : FinGraph := mkFinGraph 10 [(0, 5), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p7 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (6, 8), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p8 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p9 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p10 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (4, 0), (4, 9), (9, 6)] rfl
def graph_p11 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9)] rfl
def graph_p12 : FinGraph := mkFinGraph 10 [(0, 5), (5, 7), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (3, 4), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p13 : FinGraph := mkFinGraph 10 [(1, 2), (1, 6), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p14 : FinGraph := mkFinGraph 10 [(0, 5), (1, 6), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p15 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p16 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p17 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (2, 3), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p18 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (7, 9), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p19 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (7, 9), (3, 4), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p20 : FinGraph := mkFinGraph 10 [(1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p21 : FinGraph := mkFinGraph 10 [(0, 5), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p22 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (6, 8), (2, 3), (2, 7), (7, 9), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p23 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p24 : FinGraph := mkFinGraph 8 [(0, 1), (0, 4), (4, 6), (1, 2), (1, 5), (5, 7), (2, 3), (2, 6), (3, 7), (7, 4)] rfl
def graph_p25 : FinGraph := mkFinGraph 10 [(1, 2), (1, 6), (6, 8), (2, 3), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9)] rfl
def graph_p26 : FinGraph := mkFinGraph 8 [(1, 2), (1, 5), (2, 3), (2, 6), (6, 7), (3, 4), (4, 0), (4, 7), (7, 5)] rfl
def graph_p27 : FinGraph := mkFinGraph 8 [(0, 4), (1, 2), (1, 5), (5, 7), (2, 3), (2, 6), (6, 4), (3, 0), (3, 7)] rfl
def graph_p28 : FinGraph := mkFinGraph 10 [(1, 2), (1, 6), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p29 : FinGraph := mkFinGraph 10 [(0, 5), (1, 6), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p30 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (2, 7), (3, 4), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p31 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (2, 7), (7, 9), (3, 4), (3, 8), (8, 5), (4, 0), (9, 6)] rfl
def graph_p32 : FinGraph := mkFinGraph 10 [(1, 2), (1, 6), (2, 3), (2, 7), (7, 9), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p33 : FinGraph := mkFinGraph 10 [(0, 5), (1, 6), (2, 3), (2, 7), (7, 9), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p34 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (2, 3), (2, 7), (7, 9), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p35 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (2, 3), (7, 9), (3, 8), (8, 5), (4, 0), (4, 9), (9, 6)] rfl
def graph_p36 : FinGraph := mkFinGraph 10 [(0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (7, 9), (8, 5), (4, 0), (4, 9), (9, 6)] rfl

abbrev graph_Petersen : FinGraph := graph_p0

private def sh_p36 : FinGraph := singleHubGraph 5 (by decide) [0] (by intro i hi; match i with
    | 0 => simp
    | _ + 1 => simp at hi <;> omega)
private def s1_p36 : FinGraph := starAttach sh_p36 3 (by decide) 1

theorem lb_p36 : FcLB (protectedFn graph_p36) 24 := by
  have hsh : FcLB (protectedFn sh_p36) sh_p36.phi := (theorem_4_single_hub_unicyclic 5 (by decide) [0] (by intro i hi; match i with
    | 0 => simp
    | _ + 1 => simp at hi <;> omega)).1
  have hnu := two_mul_nu_le_n sh_p36
  have h14 : FcLB (protectedFn sh_p36) 14 :=
    fcLB_mono hsh (by unfold FinGraph.phi; have hn : sh_p36.n = 6 := rfl; have he : sh_p36.edges.length = 6 := rfl; omega)
  have h19 : FcLB (protectedFn s1_p36) 19 := (theorem_1_star_attach sh_p36 3 (by decide) 1 (by decide) 14 h14).1
  have h24 := (theorem_1_star_attach s1_p36 7 (by decide) 1 (by decide) 19 h19).1
  exact fcLB_of_graphIso (graphIso_of_check (G1 := starAttach s1_p36 7 (by decide) 1) (G2 := graph_p36) (vfwd := [2, 1, 6, 9, 7, 3, 4, 0, 5, 8]) (vbwd := [7, 1, 0, 5, 6, 8, 2, 4, 9, 3]) (efwd := [1, 2, 9, 5, 4, 3, 8, 7, 0, 6]) (ebwd := [8, 0, 1, 5, 4, 3, 9, 7, 6, 2]) rfl) h24

private def sh_p35 : FinGraph := singleHubGraph 9 (by decide) [0] (by intro i hi; match i with
    | 0 => simp
    | _ + 1 => simp at hi <;> omega)

theorem lb_p35 : FcLB (protectedFn graph_p35) 24 := by
  have hsh : FcLB (protectedFn sh_p35) sh_p35.phi := (theorem_4_single_hub_unicyclic 9 (by decide) [0] (by intro i hi; match i with
    | 0 => simp
    | _ + 1 => simp at hi <;> omega)).1
  have hnu := two_mul_nu_le_n sh_p35
  have h24 : FcLB (protectedFn sh_p35) 24 :=
    fcLB_mono hsh (by unfold FinGraph.phi; have hn : sh_p35.n = 10 := rfl; have he : sh_p35.edges.length = 10 := rfl; omega)
  exact fcLB_of_graphIso (graphIso_of_check (G1 := sh_p35) (G2 := graph_p35) (vfwd := [9, 4, 0, 5, 8, 3, 2, 1, 6, 7]) (vbwd := [2, 7, 6, 5, 1, 3, 8, 9, 4, 0]) (efwd := [8, 7, 0, 6, 5, 3, 1, 2, 9, 4]) (ebwd := [2, 6, 7, 5, 9, 4, 3, 1, 0, 8]) rfl) h24

private def s1_p34 : FinGraph := starAttach (pathGraph 3) 2 (by decide) 2
private def s2_p34 : FinGraph := starAttach s1_p34 1 (by decide) 1
private def s3_p34 : FinGraph := starAttach s2_p34 7 (by decide) 1

theorem lb_p34 : FcLB (protectedFn graph_p34) 24 := by
  have h5 : FcLB (protectedFn (pathGraph 3)) 5 := by
    have h := (pathGraph_exact 3 (by decide)).1
    rw [pathGraph_phi (by decide)] at h; exact h
  have h13 : FcLB (protectedFn s1_p34) 13 := (theorem_1_star_attach (pathGraph 3) 2 (by decide) 2 (by decide) 5 h5).1
  have h18 : FcLB (protectedFn s2_p34) 18 := (theorem_1_star_attach s1_p34 1 (by decide) 1 (by decide) 13 h13).1
  have h23_s : FcLB (protectedFn s3_p34) 23 := (theorem_1_star_attach s2_p34 7 (by decide) 1 (by decide) 18 h18).1
  have h23 : FcLB (protectedFn (graph_p34.deleteEdge 7)) 23 :=
    fcLB_of_graphIso (graphIso_of_check (G1 := s3_p34) (G2 := graph_p34.deleteEdge 7) (vfwd := [1, 2, 7, 9, 4, 6, 3, 8, 5, 0]) (vbwd := [9, 0, 1, 6, 4, 8, 5, 2, 7, 3]) (efwd := [1, 3, 4, 7, 8, 2, 5, 6, 0]) (ebwd := [8, 0, 5, 1, 2, 6, 7, 3, 4]) rfl) h23_s
  have hsub : FcLB (restrictFn (protectedFn graph_p34) (graph_p34.n + 7) false) 23 :=
    fcLB_restrict_edge_false_of_deleteEdge (by decide) h23
  exact pin1_add (protectedFn_dependsOn_edge (G := graph_p34) (j := 7) (by decide)) ⟨fun _ => false, fun _ => true, by decide⟩ hsub

private def sh_p33 : FinGraph := singleHubGraph 8 (by decide) [0, 8] (by intro i hi; match i with
    | 0 => simp
    | 1 => simp
    | _ + 2 => simp at hi <;> omega)

theorem lb_p33 : FcLB (protectedFn graph_p33) 24 := by
  have hsh : FcLB (protectedFn sh_p33) sh_p33.phi := (theorem_4_single_hub_unicyclic 8 (by decide) [0, 8] (by intro i hi; match i with
    | 0 => simp
    | 1 => simp
    | _ + 2 => simp at hi <;> omega)).1
  have hnu := two_mul_nu_le_n sh_p33
  have h24 : FcLB (protectedFn sh_p33) 24 :=
    fcLB_mono hsh (by unfold FinGraph.phi; have hn : sh_p33.n = 10 := rfl; have he : sh_p33.edges.length = 10 := rfl; omega)
  exact fcLB_of_graphIso (graphIso_of_check (G1 := sh_p33) (G2 := graph_p33) (vfwd := [9, 4, 0, 5, 8, 3, 2, 7, 6, 1]) (vbwd := [2, 9, 6, 5, 1, 3, 8, 7, 4, 0]) (efwd := [8, 7, 0, 6, 5, 2, 3, 4, 9, 1]) (ebwd := [2, 9, 5, 6, 7, 4, 3, 1, 0, 8]) rfl) h24

private def sh_p32 : FinGraph := singleHubGraph 5 (by decide) [0, 5, 6] (by intro i hi; match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | _ + 3 => simp at hi <;> omega)

theorem lb_p32 : FcLB (protectedFn graph_p32) 24 := by
  have hsh : FcLB (protectedFn sh_p32) sh_p32.phi := (theorem_4_single_hub_unicyclic 5 (by decide) [0, 5, 6] (by intro i hi; match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | _ + 3 => simp at hi <;> omega)).1
  have hnu := two_mul_nu_le_n sh_p32
  have h19 : FcLB (protectedFn sh_p32) 19 :=
    fcLB_mono hsh (by unfold FinGraph.phi; have hn : sh_p32.n = 8 := rfl; have he : sh_p32.edges.length = 8 := rfl; omega)
  have hst := (theorem_1_star_attach sh_p32 3 (by decide) 1 (by decide) 19 h19).1
  exact fcLB_of_graphIso (graphIso_of_check (G1 := starAttach sh_p32 3 (by decide) 1) (G2 := graph_p32) (vfwd := [2, 1, 6, 9, 7, 3, 8, 5, 4, 0]) (vbwd := [9, 1, 0, 5, 8, 7, 2, 4, 6, 3]) (efwd := [0, 1, 9, 4, 3, 2, 5, 6, 8, 7]) (ebwd := [0, 1, 5, 4, 3, 6, 7, 9, 8, 2]) rfl) hst

theorem lb_p31 : FcLB (protectedFn graph_p31) 24 := by
  have hD : ∀ v < graph_p31.n, graph_p31.deg v ≤ 2 := by
    intro v hv; match v with
    | 0 => exact le_of_ble (rfl : Nat.ble (graph_p31.deg 0) 2 = true)
    | 1 => exact le_of_ble (rfl : Nat.ble (graph_p31.deg 1) 2 = true)
    | 2 => exact le_of_ble (rfl : Nat.ble (graph_p31.deg 2) 2 = true)
    | 3 => exact le_of_ble (rfl : Nat.ble (graph_p31.deg 3) 2 = true)
    | 4 => exact le_of_ble (rfl : Nat.ble (graph_p31.deg 4) 2 = true)
    | 5 => exact le_of_ble (rfl : Nat.ble (graph_p31.deg 5) 2 = true)
    | 6 => exact le_of_ble (rfl : Nat.ble (graph_p31.deg 6) 2 = true)
    | 7 => exact le_of_ble (rfl : Nat.ble (graph_p31.deg 7) 2 = true)
    | 8 => exact le_of_ble (rfl : Nat.ble (graph_p31.deg 8) 2 = true)
    | 9 => exact le_of_ble (rfl : Nat.ble (graph_p31.deg 9) 2 = true)
    | _ + 10 => exact absurd hv (by simp [graph_p31, mkFinGraph])
  have hex := (theorem_3_delta_le_2 graph_p31 (by decide) hD).1
  have hnu := two_mul_nu_le_n graph_p31
  exact fcLB_mono hex (by unfold FinGraph.phi; simp [graph_p31, mkFinGraph] at hnu ⊢; omega)

private def sh_p30 : FinGraph := singleHubGraph 5 (by decide) [0, 5, 6, 7, 8] (by intro i hi; match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 => simp
    | _ + 5 => simp at hi <;> omega)

theorem lb_p30 : FcLB (protectedFn graph_p30) 24 := by
  have hsh : FcLB (protectedFn sh_p30) sh_p30.phi := (theorem_4_single_hub_unicyclic 5 (by decide) [0, 5, 6, 7, 8] (by intro i hi; match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 => simp
    | _ + 5 => simp at hi <;> omega)).1
  have hnu := two_mul_nu_le_n sh_p30
  have h24 : FcLB (protectedFn sh_p30) 24 :=
    fcLB_mono hsh (by unfold FinGraph.phi; have hn : sh_p30.n = 10 := rfl; have he : sh_p30.edges.length = 10 := rfl; omega)
  exact fcLB_of_graphIso (graphIso_of_check (G1 := sh_p30) (G2 := graph_p30) (vfwd := [4, 0, 5, 8, 3, 9, 6, 1, 2, 7]) (vbwd := [1, 7, 8, 4, 0, 2, 6, 9, 3, 5]) (efwd := [7, 0, 6, 5, 4, 8, 9, 2, 1, 3]) (ebwd := [1, 8, 7, 9, 4, 3, 2, 0, 5, 6]) rfl) h24

private def sh_p29 : FinGraph := singleHubGraph 5 (by decide) [0, 5, 5, 6, 7] (by intro i hi; match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 => simp
    | _ + 5 => simp at hi <;> omega)

theorem lb_p29 : FcLB (protectedFn graph_p29) 24 := by
  have hsh : FcLB (protectedFn sh_p29) sh_p29.phi := (theorem_4_single_hub_unicyclic 5 (by decide) [0, 5, 5, 6, 7] (by intro i hi; match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 => simp
    | _ + 5 => simp at hi <;> omega)).1
  have hnu := two_mul_nu_le_n sh_p29
  have h24 : FcLB (protectedFn sh_p29) 24 :=
    fcLB_mono hsh (by unfold FinGraph.phi; have hn : sh_p29.n = 10 := rfl; have he : sh_p29.edges.length = 10 := rfl; omega)
  exact fcLB_of_graphIso (graphIso_of_check (G1 := sh_p29) (G2 := graph_p29) (vfwd := [4, 0, 5, 8, 3, 9, 6, 7, 1, 2]) (vbwd := [1, 8, 9, 4, 0, 2, 6, 7, 3, 5]) (efwd := [7, 0, 6, 5, 4, 8, 9, 3, 1, 2]) (ebwd := [1, 8, 9, 7, 4, 3, 2, 0, 5, 6]) rfl) h24

private def sh_p28 : FinGraph := singleHubGraph 5 (by decide) [0, 5, 5, 7, 8] (by intro i hi; match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 => simp
    | _ + 5 => simp at hi <;> omega)

theorem lb_p28 : FcLB (protectedFn graph_p28) 24 := by
  have hsh : FcLB (protectedFn sh_p28) sh_p28.phi := (theorem_4_single_hub_unicyclic 5 (by decide) [0, 5, 5, 7, 8] (by intro i hi; match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 => simp
    | _ + 5 => simp at hi <;> omega)).1
  have hnu := two_mul_nu_le_n sh_p28
  have h24 : FcLB (protectedFn sh_p28) 24 :=
    fcLB_mono hsh (by unfold FinGraph.phi; have hn : sh_p28.n = 10 := rfl; have he : sh_p28.edges.length = 10 := rfl; omega)
  exact fcLB_of_graphIso (graphIso_of_check (G1 := sh_p28) (G2 := graph_p28) (vfwd := [9, 6, 1, 2, 7, 4, 0, 3, 8, 5]) (vbwd := [6, 2, 3, 7, 5, 9, 1, 4, 8, 0]) (efwd := [9, 1, 0, 2, 3, 8, 7, 4, 5, 6]) (ebwd := [2, 1, 3, 4, 7, 8, 9, 6, 5, 0]) rfl) h24

theorem lb_p27 : FcLB (protectedFn graph_p27) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n27_direct

theorem lb_p26 : FcLB (protectedFn graph_p26) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n26_direct

theorem lb_p25 : FcLB (protectedFn graph_p25) 26 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n25_direct

theorem lb_p24 : FcLB (protectedFn graph_p24) 23 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n24_direct

theorem lb_p23 : FcLB (protectedFn graph_p23) 26 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n23_direct

theorem lb_p22 : FcLB (protectedFn graph_p22) 27 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n22_direct

theorem lb_p21 : FcLB (protectedFn graph_p21) 26 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n21_direct

theorem lb_p20 : FcLB (protectedFn graph_p20) 26 := by
  have hst := (theorem_1_star_attach graph_p26 5 (by decide) 1 (by decide) 21 lb_p26).1
  exact fcLB_of_graphIso (graphIso_of_check (G1 := starAttach graph_p26 5 (by decide) 1) (G2 := graph_p20) (vfwd := [5, 7, 2, 3, 8, 9, 1, 6, 4, 0]) (vbwd := [9, 6, 2, 3, 8, 0, 7, 1, 4, 5]) (efwd := [4, 5, 3, 0, 1, 6, 7, 2, 10, 9, 8]) (ebwd := [3, 4, 7, 2, 0, 1, 5, 6, 10, 9, 8]) rfl) hst

theorem lb_p19 : FcLB (protectedFn graph_p19) 26 := by
  have hst := (theorem_1_star_attach graph_p26 0 (by decide) 1 (by decide) 21 lb_p26).1
  exact fcLB_of_graphIso (graphIso_of_check (G1 := starAttach graph_p26 0 (by decide) 1) (G2 := graph_p19) (vfwd := [0, 1, 2, 3, 4, 6, 7, 9, 5, 8]) (vbwd := [0, 1, 2, 3, 4, 8, 5, 6, 9, 7]) (efwd := [1, 2, 3, 4, 5, 6, 8, 9, 10, 0, 7]) (ebwd := [9, 0, 1, 2, 3, 4, 5, 10, 6, 7, 8]) rfl) hst

theorem lb_cov_p18 : FcLB (coverFn graph_p18) 15 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_Petersen_n18_cov

theorem lb_p18 : FcLB (protectedFn graph_p18) 26 := by
  apply theorem_5_amplification (G := graph_p18) (N := 26) (by decide) ?_ ?_ lb_cov_p18 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_p18.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_p18.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_p18.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_p18.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_p18.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_p18.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_p18.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_p18.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_p18.deg 8) = true)
  | 9 => exact le_of_ble (rfl : Nat.ble 2 (graph_p18.deg 9) = true)
  | _ + 10 => exact absurd hv (by simp [graph_p18, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p32) (G2 := graph_p18.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_p32
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p33) (G2 := graph_p18.deleteEdge 1) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_p33
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p34) (G2 := graph_p18.deleteEdge 2) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_p34
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p30) (G2 := graph_p18.deleteEdge 3) (vfwd := [6, 5, 8, 7, 9, 1, 0, 3, 2, 4]) (vbwd := [6, 5, 8, 7, 9, 1, 0, 3, 2, 4]) (efwd := [2, 6, 0, 5, 4, 3, 1, 9, 8, 7]) (ebwd := [2, 6, 0, 5, 4, 3, 1, 9, 8, 7]) rfl) lb_p30
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p35) (G2 := graph_p18.deleteEdge 4) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_p35
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p35) (G2 := graph_p18.deleteEdge 5) (vfwd := [6, 8, 5, 0, 1, 9, 3, 7, 4, 2]) (vbwd := [3, 4, 9, 6, 8, 2, 0, 7, 1, 5]) (efwd := [9, 6, 5, 0, 4, 7, 8, 2, 1, 3]) (ebwd := [3, 8, 7, 9, 4, 2, 1, 5, 6, 0]) rfl) lb_p35
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p36) (G2 := graph_p18.deleteEdge 6) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_p36
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p32) (G2 := graph_p18.deleteEdge 7) (vfwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (vbwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (efwd := [9, 2, 8, 5, 4, 7, 0, 6, 3, 1]) (ebwd := [6, 9, 1, 8, 4, 3, 7, 5, 2, 0]) rfl) lb_p32
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p36) (G2 := graph_p18.deleteEdge 8) (vfwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (vbwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (efwd := [7, 9, 2, 8, 5, 4, 0, 6, 3, 1]) (ebwd := [6, 9, 2, 8, 5, 4, 7, 0, 3, 1]) rfl) lb_p36
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p30) (G2 := graph_p18.deleteEdge 9) (vfwd := [1, 5, 0, 7, 2, 6, 8, 4, 9, 3]) (vbwd := [2, 0, 4, 9, 7, 1, 5, 3, 6, 8]) (efwd := [2, 0, 7, 8, 4, 5, 9, 1, 3, 6]) (ebwd := [1, 7, 0, 8, 4, 5, 9, 2, 3, 6]) rfl) lb_p30
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p33) (G2 := graph_p18.deleteEdge 10) (vfwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (vbwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (efwd := [7, 2, 9, 5, 4, 8, 0, 6, 3, 1]) (ebwd := [6, 9, 1, 8, 4, 3, 7, 0, 5, 2]) rfl) lb_p33
  | _ + 11 => exact absurd hj (by simp [graph_p18, mkFinGraph])

theorem lb_p17 : FcLB (protectedFn graph_p17) 26 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n17_direct

theorem lb_cov_p16 : FcLB (coverFn graph_p16) 15 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_Petersen_n16_cov

theorem lb_p16 : FcLB (protectedFn graph_p16) 26 := by
  apply theorem_5_amplification (G := graph_p16) (N := 26) (by decide) ?_ ?_ lb_cov_p16 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_p16.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_p16.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_p16.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_p16.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_p16.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_p16.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_p16.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_p16.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_p16.deg 8) = true)
  | 9 => exact le_of_ble (rfl : Nat.ble 2 (graph_p16.deg 9) = true)
  | _ + 10 => exact absurd hv (by simp [graph_p16, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p28) (G2 := graph_p16.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_p28
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p29) (G2 := graph_p16.deleteEdge 1) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_p29
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p28) (G2 := graph_p16.deleteEdge 2) (vfwd := [6, 5, 8, 7, 9, 1, 0, 3, 2, 4]) (vbwd := [6, 5, 8, 7, 9, 1, 0, 3, 2, 4]) (efwd := [6, 0, 5, 4, 3, 2, 1, 9, 8, 7]) (ebwd := [1, 6, 5, 4, 3, 2, 0, 9, 8, 7]) rfl) lb_p28
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p28) (G2 := graph_p16.deleteEdge 3) (vfwd := [7, 5, 8, 6, 9, 2, 0, 3, 1, 4]) (vbwd := [6, 8, 5, 7, 9, 1, 3, 0, 2, 4]) (efwd := [6, 0, 5, 4, 9, 2, 1, 3, 8, 7]) (ebwd := [1, 6, 5, 7, 3, 2, 0, 9, 8, 4]) rfl) lb_p28
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p30) (G2 := graph_p16.deleteEdge 4) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_p30
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p30) (G2 := graph_p16.deleteEdge 5) (vfwd := [6, 5, 8, 7, 9, 1, 0, 3, 2, 4]) (vbwd := [6, 5, 8, 7, 9, 1, 0, 3, 2, 4]) (efwd := [2, 6, 0, 5, 4, 3, 1, 9, 8, 7]) (ebwd := [2, 6, 0, 5, 4, 3, 1, 9, 8, 7]) rfl) lb_p30
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p28) (G2 := graph_p16.deleteEdge 6) (vfwd := [3, 1, 2, 0, 4, 8, 6, 7, 5, 9]) (vbwd := [3, 1, 2, 0, 4, 8, 6, 7, 5, 9]) (efwd := [1, 2, 3, 4, 7, 0, 6, 5, 8, 9]) (ebwd := [5, 0, 1, 2, 3, 7, 6, 4, 8, 9]) rfl) lb_p28
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p29) (G2 := graph_p16.deleteEdge 7) (vfwd := [6, 5, 8, 7, 9, 1, 0, 3, 2, 4]) (vbwd := [6, 5, 8, 7, 9, 1, 0, 3, 2, 4]) (efwd := [2, 0, 6, 5, 4, 3, 1, 9, 8, 7]) (ebwd := [1, 6, 0, 5, 4, 3, 2, 9, 8, 7]) rfl) lb_p29
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p30) (G2 := graph_p16.deleteEdge 8) (vfwd := [6, 8, 5, 7, 9, 1, 3, 0, 2, 4]) (vbwd := [7, 5, 8, 6, 9, 2, 0, 3, 1, 4]) (efwd := [2, 7, 6, 0, 4, 3, 1, 9, 8, 5]) (ebwd := [3, 6, 0, 5, 4, 9, 2, 1, 8, 7]) rfl) lb_p30
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p31) (G2 := graph_p16.deleteEdge 9) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_p31
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p30) (G2 := graph_p16.deleteEdge 10) (vfwd := [0, 2, 1, 3, 4, 5, 7, 6, 8, 9]) (vbwd := [0, 2, 1, 3, 4, 5, 7, 6, 8, 9]) (efwd := [0, 1, 3, 2, 5, 6, 7, 8, 9, 4]) (ebwd := [0, 1, 3, 2, 9, 4, 5, 6, 7, 8]) rfl) lb_p30
  | _ + 11 => exact absurd hj (by simp [graph_p16, mkFinGraph])

theorem lb_p15 : FcLB (protectedFn graph_p15) 27 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n15_direct

theorem lb_p14 : FcLB (protectedFn graph_p14) 26 := by
  have hst := (theorem_1_star_attach graph_p27 0 (by decide) 1 (by decide) 21 lb_p27).1
  exact fcLB_of_graphIso (graphIso_of_check (G1 := starAttach graph_p27 0 (by decide) 1) (G2 := graph_p14) (vfwd := [9, 8, 3, 4, 7, 5, 2, 0, 6, 1]) (vbwd := [7, 9, 6, 2, 3, 5, 8, 4, 1, 0]) (efwd := [4, 6, 7, 0, 5, 2, 3, 9, 8, 10, 1]) (ebwd := [3, 10, 5, 6, 0, 4, 1, 2, 8, 7, 9]) rfl) hst

theorem lb_p13 : FcLB (protectedFn graph_p13) 26 := by
  have hst := (theorem_1_star_attach graph_p26 3 (by decide) 1 (by decide) 21 lb_p26).1
  exact fcLB_of_graphIso (graphIso_of_check (G1 := starAttach graph_p26 3 (by decide) 1) (G2 := graph_p13) (vfwd := [0, 1, 2, 3, 4, 6, 7, 9, 8, 5]) (vbwd := [0, 1, 2, 3, 4, 9, 5, 6, 8, 7]) (efwd := [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8]) rfl) hst

theorem lb_cov_p12 : FcLB (coverFn graph_p12) 18 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_Petersen_n12_cov

theorem lb_p12 : FcLB (protectedFn graph_p12) 29 := by
  apply theorem_5_amplification (G := graph_p12) (N := 29) (by decide) ?_ ?_ lb_cov_p12 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_p12.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_p12.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_p12.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_p12.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_p12.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_p12.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_p12.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_p12.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_p12.deg 8) = true)
  | 9 => exact le_of_ble (rfl : Nat.ble 2 (graph_p12.deg 9) = true)
  | _ + 10 => exact absurd hv (by simp [graph_p12, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 0) (vfwd := [5, 0, 4, 3, 8, 7, 1, 9, 2, 6]) (vbwd := [1, 6, 8, 3, 2, 0, 9, 5, 4, 7]) (efwd := [0, 8, 1, 6, 9, 10, 4, 5, 7, 3, 2]) (ebwd := [0, 2, 10, 9, 6, 7, 3, 8, 1, 4, 5]) rfl) lb_p22
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 1) (vfwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (vbwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (efwd := [0, 5, 9, 4, 1, 2, 6, 8, 7, 3, 10]) (ebwd := [0, 4, 5, 9, 3, 1, 6, 8, 7, 2, 10]) rfl) lb_p22
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 2) (vfwd := [2, 1, 6, 9, 7, 3, 0, 8, 4, 5]) (vbwd := [6, 1, 0, 5, 8, 9, 2, 4, 7, 3]) (efwd := [4, 2, 8, 10, 3, 7, 9, 6, 5, 1, 0]) (ebwd := [10, 9, 1, 4, 0, 8, 7, 5, 2, 6, 3]) rfl) lb_p22
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 3) (vfwd := [6, 1, 2, 3, 8, 9, 0, 7, 4, 5]) (vbwd := [6, 1, 2, 3, 8, 9, 0, 7, 4, 5]) (efwd := [10, 2, 8, 4, 5, 1, 6, 9, 3, 7, 0]) (ebwd := [10, 5, 1, 8, 3, 4, 6, 9, 2, 7, 0]) rfl) lb_p22
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 4) (vfwd := [6, 8, 5, 7, 9, 1, 3, 0, 2, 4]) (vbwd := [7, 5, 8, 6, 9, 2, 0, 3, 1, 4]) (efwd := [3, 7, 4, 1, 0, 8, 5, 2, 10, 9, 6]) (ebwd := [4, 3, 7, 0, 2, 6, 10, 1, 5, 9, 8]) rfl) lb_p22
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 5) (vfwd := [2, 3, 4, 0, 1, 7, 8, 9, 5, 6]) (vbwd := [3, 4, 0, 1, 2, 8, 9, 5, 6, 7]) (efwd := [5, 6, 7, 8, 9, 10, 0, 1, 2, 3, 4]) (ebwd := [6, 7, 8, 9, 10, 0, 1, 2, 3, 4, 5]) rfl) lb_p22
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 6) (vfwd := [2, 7, 5, 0, 1, 3, 9, 8, 4, 6]) (vbwd := [3, 4, 0, 5, 8, 2, 9, 1, 7, 6]) (efwd := [5, 1, 9, 0, 7, 4, 8, 6, 2, 3, 10]) (ebwd := [3, 1, 8, 9, 5, 0, 7, 4, 6, 2, 10]) rfl) lb_p22
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 7) (vfwd := [4, 3, 2, 7, 9, 0, 8, 1, 5, 6]) (vbwd := [5, 7, 2, 1, 0, 8, 9, 3, 6, 4]) (efwd := [8, 5, 7, 6, 2, 3, 1, 0, 9, 10, 4]) (ebwd := [7, 6, 4, 5, 10, 1, 3, 2, 0, 8, 9]) rfl) lb_p22
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 8) (vfwd := [5, 8, 6, 1, 0, 7, 3, 9, 2, 4]) (vbwd := [4, 3, 8, 6, 9, 0, 2, 5, 1, 7]) (efwd := [1, 4, 5, 3, 10, 9, 2, 6, 0, 8, 7]) (ebwd := [8, 0, 6, 3, 1, 2, 7, 10, 9, 5, 4]) rfl) lb_p22
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 9) (vfwd := [4, 0, 5, 7, 9, 3, 1, 8, 2, 6]) (vbwd := [1, 6, 8, 5, 0, 2, 9, 3, 7, 4]) (efwd := [7, 0, 2, 1, 8, 4, 6, 5, 9, 10, 3]) (ebwd := [1, 3, 2, 10, 5, 7, 6, 0, 4, 8, 9]) rfl) lb_p22
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 10) (vfwd := [4, 9, 6, 1, 0, 3, 7, 8, 2, 5]) (vbwd := [4, 3, 8, 5, 0, 9, 2, 6, 7, 1]) (efwd := [7, 10, 6, 3, 4, 8, 2, 5, 9, 0, 1]) (ebwd := [9, 10, 6, 3, 4, 7, 2, 0, 5, 8, 1]) rfl) lb_p22
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p12.deleteEdge 11) (vfwd := [6, 9, 4, 3, 8, 1, 7, 0, 2, 5]) (vbwd := [7, 5, 8, 3, 2, 9, 0, 6, 4, 1]) (efwd := [3, 10, 6, 7, 9, 0, 5, 2, 4, 8, 1]) (ebwd := [5, 10, 7, 0, 8, 6, 2, 3, 9, 4, 1]) rfl) lb_p22
  | _ + 12 => exact absurd hj (by simp [graph_p12, mkFinGraph])

theorem lb_cov_p11 : FcLB (coverFn graph_p11) 17 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_Petersen_n11_cov

theorem lb_p11 : FcLB (protectedFn graph_p11) 28 := by
  apply theorem_5_amplification (G := graph_p11) (N := 28) (by decide) ?_ ?_ lb_cov_p11 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_p11.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_p11.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_p11.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_p11.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_p11.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_p11.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_p11.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_p11.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_p11.deg 8) = true)
  | 9 => exact le_of_ble (rfl : Nat.ble 2 (graph_p11.deg 9) = true)
  | _ + 10 => exact absurd hv (by simp [graph_p11, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p25) (G2 := graph_p11.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p25
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p14) (G2 := graph_p11.deleteEdge 1) (vfwd := [2, 1, 0, 4, 3, 7, 6, 5, 9, 8]) (vbwd := [2, 1, 0, 4, 3, 7, 6, 5, 9, 8]) (efwd := [4, 1, 9, 0, 8, 6, 10, 5, 3, 7, 2]) (ebwd := [3, 1, 10, 8, 0, 7, 5, 9, 4, 2, 6]) rfl) lb_p14
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p25) (G2 := graph_p11.deleteEdge 2) (vfwd := [1, 0, 4, 3, 2, 6, 5, 9, 8, 7]) (vbwd := [1, 0, 4, 3, 2, 6, 5, 9, 8, 7]) (efwd := [9, 0, 8, 6, 10, 5, 3, 7, 2, 1, 4]) (ebwd := [1, 9, 8, 6, 10, 5, 3, 7, 2, 0, 4]) rfl) lb_p25
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p14) (G2 := graph_p11.deleteEdge 3) (vfwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (vbwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (efwd := [8, 2, 10, 5, 4, 6, 9, 0, 7, 3, 1]) (ebwd := [7, 10, 1, 9, 4, 3, 5, 8, 0, 6, 2]) rfl) lb_p14
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p18) (G2 := graph_p11.deleteEdge 4) (vfwd := [1, 0, 4, 9, 6, 2, 5, 3, 7, 8]) (vbwd := [1, 0, 5, 7, 2, 6, 4, 8, 9, 3]) (efwd := [1, 9, 0, 10, 6, 7, 5, 4, 2, 3, 8]) (ebwd := [2, 0, 8, 9, 7, 6, 4, 5, 10, 1, 3]) rfl) lb_p18
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p14) (G2 := graph_p11.deleteEdge 5) (vfwd := [2, 7, 5, 8, 3, 1, 9, 0, 6, 4]) (vbwd := [7, 5, 0, 4, 9, 2, 8, 1, 3, 6]) (efwd := [1, 5, 8, 0, 9, 7, 3, 2, 4, 6, 10]) (ebwd := [3, 0, 7, 6, 8, 1, 9, 5, 2, 4, 10]) rfl) lb_p14
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p25) (G2 := graph_p11.deleteEdge 6) (vfwd := [7, 5, 8, 3, 2, 9, 0, 6, 4, 1]) (vbwd := [6, 9, 4, 3, 8, 1, 7, 0, 2, 5]) (efwd := [8, 0, 9, 7, 3, 2, 4, 6, 10, 5, 1]) (ebwd := [1, 10, 5, 4, 6, 9, 7, 3, 0, 2, 8]) rfl) lb_p25
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p18) (G2 := graph_p11.deleteEdge 7) (vfwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (vbwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (efwd := [9, 1, 2, 5, 4, 7, 6, 10, 0, 8, 3]) (ebwd := [8, 1, 2, 10, 4, 3, 6, 5, 9, 0, 7]) rfl) lb_p18
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p18) (G2 := graph_p11.deleteEdge 8) (vfwd := [5, 7, 2, 1, 0, 8, 9, 3, 6, 4]) (vbwd := [4, 3, 2, 7, 9, 0, 8, 1, 5, 6]) (efwd := [8, 5, 6, 1, 4, 7, 2, 3, 0, 9, 10]) (ebwd := [8, 3, 6, 7, 4, 1, 2, 5, 0, 9, 10]) rfl) lb_p18
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p14) (G2 := graph_p11.deleteEdge 9) (vfwd := [8, 5, 7, 2, 3, 6, 0, 9, 1, 4]) (vbwd := [6, 8, 3, 4, 9, 1, 5, 2, 0, 7]) (efwd := [3, 0, 5, 6, 10, 4, 1, 2, 8, 7, 9]) (ebwd := [1, 6, 7, 0, 5, 2, 3, 9, 8, 10, 4]) rfl) lb_p14
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p14) (G2 := graph_p11.deleteEdge 10) (vfwd := [4, 0, 1, 2, 3, 9, 5, 6, 7, 8]) (vbwd := [1, 2, 3, 4, 0, 6, 7, 8, 9, 5]) (efwd := [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]) rfl) lb_p14
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p14) (G2 := graph_p11.deleteEdge 11) (vfwd := [4, 9, 6, 8, 3, 0, 7, 1, 5, 2]) (vbwd := [5, 7, 9, 4, 0, 8, 2, 6, 3, 1]) (efwd := [10, 6, 3, 2, 1, 8, 9, 0, 7, 4, 5]) (ebwd := [7, 4, 3, 2, 9, 10, 1, 8, 5, 6, 0]) rfl) lb_p14
  | _ + 12 => exact absurd hj (by simp [graph_p11, mkFinGraph])

theorem lb_p10 : FcLB (protectedFn graph_p10) 28 := by
  have hst := (theorem_1_star_attach graph_p24 0 (by decide) 1 (by decide) 23 lb_p24).1
  exact fcLB_of_graphIso (graphIso_of_check (G1 := starAttach graph_p24 0 (by decide) 1) (G2 := graph_p10) (vfwd := [4, 9, 6, 1, 3, 7, 8, 2, 0, 5]) (vbwd := [8, 3, 7, 4, 0, 9, 2, 5, 6, 1]) (efwd := [10, 7, 8, 11, 6, 5, 2, 3, 1, 4, 9, 0]) (ebwd := [11, 8, 6, 7, 9, 5, 4, 1, 2, 10, 0, 3]) rfl) hst

theorem lb_cov_p9 : FcLB (coverFn graph_p9) 17 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_Petersen_n9_cov

theorem lb_p9 : FcLB (protectedFn graph_p9) 28 := by
  apply theorem_5_amplification (G := graph_p9) (N := 28) (by decide) ?_ ?_ lb_cov_p9 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_p9.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_p9.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_p9.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_p9.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_p9.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_p9.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_p9.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_p9.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_p9.deg 8) = true)
  | 9 => exact le_of_ble (rfl : Nat.ble 2 (graph_p9.deg 9) = true)
  | _ + 10 => exact absurd hv (by simp [graph_p9, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p20) (G2 := graph_p9.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p20
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p21) (G2 := graph_p9.deleteEdge 1) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p21
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p22) (G2 := graph_p9.deleteEdge 2) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) (fcLB_mono lb_p22 (by decide))
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p18) (G2 := graph_p9.deleteEdge 3) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p18
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p17) (G2 := graph_p9.deleteEdge 4) (vfwd := [1, 0, 4, 9, 6, 2, 5, 3, 7, 8]) (vbwd := [1, 0, 5, 7, 2, 6, 4, 8, 9, 3]) (efwd := [1, 8, 0, 9, 6, 10, 5, 4, 2, 3, 7]) (ebwd := [2, 0, 8, 9, 7, 6, 4, 10, 1, 3, 5]) rfl) lb_p17
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p17) (G2 := graph_p9.deleteEdge 5) (vfwd := [1, 0, 5, 8, 6, 2, 4, 7, 3, 9]) (vbwd := [1, 0, 5, 8, 6, 2, 4, 7, 3, 9]) (efwd := [1, 0, 8, 7, 5, 3, 6, 4, 2, 10, 9]) (ebwd := [1, 0, 8, 5, 7, 4, 6, 3, 2, 10, 9]) rfl) lb_p17
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p23) (G2 := graph_p9.deleteEdge 6) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p23
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p23) (G2 := graph_p9.deleteEdge 7) (vfwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (vbwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (efwd := [8, 1, 2, 10, 5, 4, 6, 9, 0, 7, 3]) (ebwd := [8, 1, 2, 10, 5, 4, 6, 9, 0, 7, 3]) rfl) lb_p23
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p19) (G2 := graph_p9.deleteEdge 8) (vfwd := [4, 3, 2, 7, 9, 0, 8, 1, 5, 6]) (vbwd := [5, 7, 2, 1, 0, 8, 9, 3, 6, 4]) (efwd := [8, 4, 7, 5, 1, 2, 6, 0, 9, 10, 3]) (ebwd := [7, 4, 5, 10, 1, 3, 6, 2, 0, 8, 9]) rfl) lb_p19
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p20) (G2 := graph_p9.deleteEdge 9) (vfwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (vbwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (efwd := [1, 2, 10, 5, 4, 7, 6, 9, 0, 8, 3]) (ebwd := [8, 0, 1, 10, 4, 3, 6, 5, 9, 7, 2]) rfl) lb_p20
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p19) (G2 := graph_p9.deleteEdge 10) (vfwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (vbwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (efwd := [0, 5, 6, 4, 1, 2, 7, 9, 8, 3, 10]) (ebwd := [0, 4, 5, 9, 3, 1, 2, 6, 8, 7, 10]) rfl) lb_p19
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p18) (G2 := graph_p9.deleteEdge 11) (vfwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (vbwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (efwd := [9, 1, 2, 5, 4, 7, 6, 10, 0, 8, 3]) (ebwd := [8, 1, 2, 10, 4, 3, 6, 5, 9, 0, 7]) rfl) lb_p18
  | _ + 12 => exact absurd hj (by simp [graph_p9, mkFinGraph])

theorem lb_cov_p8 : FcLB (coverFn graph_p8) 17 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_Petersen_n8_cov

theorem lb_p8 : FcLB (protectedFn graph_p8) 28 := by
  apply theorem_5_amplification (G := graph_p8) (N := 28) (by decide) ?_ ?_ lb_cov_p8 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_p8.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_p8.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_p8.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_p8.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_p8.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_p8.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_p8.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_p8.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_p8.deg 8) = true)
  | 9 => exact le_of_ble (rfl : Nat.ble 2 (graph_p8.deg 9) = true)
  | _ + 10 => exact absurd hv (by simp [graph_p8, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p13) (G2 := graph_p8.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p13
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p14) (G2 := graph_p8.deleteEdge 1) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p14
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p15) (G2 := graph_p8.deleteEdge 2) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) (fcLB_mono lb_p15 (by decide))
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p16) (G2 := graph_p8.deleteEdge 3) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p16
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p17) (G2 := graph_p8.deleteEdge 4) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p17
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p17) (G2 := graph_p8.deleteEdge 5) (vfwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (vbwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (efwd := [7, 10, 2, 9, 4, 5, 8, 0, 6, 3, 1]) (ebwd := [7, 10, 2, 9, 4, 5, 8, 0, 6, 3, 1]) rfl) lb_p17
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p18) (G2 := graph_p8.deleteEdge 6) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p18
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p19) (G2 := graph_p8.deleteEdge 7) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p19
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p13) (G2 := graph_p8.deleteEdge 8) (vfwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (vbwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (efwd := [10, 2, 9, 5, 4, 6, 8, 0, 7, 3, 1]) (ebwd := [7, 10, 1, 9, 4, 3, 5, 8, 6, 2, 0]) rfl) lb_p13
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p19) (G2 := graph_p8.deleteEdge 9) (vfwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (vbwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (efwd := [8, 10, 2, 9, 5, 4, 6, 0, 7, 3, 1]) (ebwd := [7, 10, 2, 9, 5, 4, 6, 8, 0, 3, 1]) rfl) lb_p19
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p16) (G2 := graph_p8.deleteEdge 10) (vfwd := [1, 0, 5, 7, 2, 6, 4, 8, 9, 3]) (vbwd := [1, 0, 4, 9, 6, 2, 5, 3, 7, 8]) (efwd := [2, 0, 9, 8, 7, 4, 5, 10, 1, 3, 6]) (ebwd := [1, 8, 0, 9, 5, 6, 10, 4, 3, 2, 7]) rfl) lb_p16
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p14) (G2 := graph_p8.deleteEdge 11) (vfwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (vbwd := [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]) (efwd := [8, 2, 10, 5, 4, 6, 9, 0, 7, 3, 1]) (ebwd := [7, 10, 1, 9, 4, 3, 5, 8, 0, 6, 2]) rfl) lb_p14
  | _ + 12 => exact absurd hj (by simp [graph_p8, mkFinGraph])

theorem lb_p7 : FcLB (protectedFn graph_p7) 28 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n7_direct

theorem lb_p6 : FcLB (protectedFn graph_p6) 28 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n6_direct

theorem lb_p5 : FcLB (protectedFn graph_p5) 28 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n5_direct

theorem lb_cov_p4 : FcLB (coverFn graph_p4) 19 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_Petersen_n4_cov

theorem lb_p4 : FcLB (protectedFn graph_p4) 30 := by
  apply theorem_5_amplification (G := graph_p4) (N := 30) (by decide) ?_ ?_ lb_cov_p4 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_p4.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_p4.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_p4.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_p4.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_p4.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_p4.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_p4.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_p4.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_p4.deg 8) = true)
  | 9 => exact le_of_ble (rfl : Nat.ble 2 (graph_p4.deg 9) = true)
  | _ + 10 => exact absurd hv (by simp [graph_p4, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p7) (G2 := graph_p4.deleteEdge 0) (vfwd := [5, 0, 4, 3, 8, 7, 1, 9, 2, 6]) (vbwd := [1, 6, 8, 3, 2, 0, 9, 5, 4, 7]) (efwd := [0, 9, 1, 6, 10, 11, 7, 4, 5, 8, 3, 2]) (ebwd := [0, 2, 11, 10, 7, 8, 3, 6, 9, 1, 4, 5]) rfl) lb_p7
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p7) (G2 := graph_p4.deleteEdge 1) (vfwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (vbwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (efwd := [0, 5, 10, 4, 1, 2, 7, 6, 9, 8, 3, 11]) (ebwd := [0, 4, 5, 10, 3, 1, 7, 6, 9, 8, 2, 11]) rfl) lb_p7
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p7) (G2 := graph_p4.deleteEdge 2) (vfwd := [2, 1, 6, 8, 3, 7, 0, 9, 5, 4]) (vbwd := [6, 1, 0, 4, 9, 8, 2, 5, 3, 7]) (efwd := [5, 2, 0, 3, 11, 10, 7, 8, 1, 4, 6, 9]) (ebwd := [2, 8, 1, 3, 9, 0, 10, 6, 7, 11, 5, 4]) rfl) lb_p7
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p7) (G2 := graph_p4.deleteEdge 3) (vfwd := [6, 1, 2, 3, 8, 9, 0, 7, 4, 5]) (vbwd := [6, 1, 2, 3, 8, 9, 0, 7, 4, 5]) (efwd := [11, 2, 9, 4, 5, 1, 7, 6, 10, 3, 8, 0]) (ebwd := [11, 5, 1, 9, 3, 4, 7, 6, 10, 2, 8, 0]) rfl) lb_p7
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p9) (G2 := graph_p4.deleteEdge 4) (vfwd := [6, 8, 5, 7, 9, 1, 3, 0, 2, 4]) (vbwd := [7, 5, 8, 6, 9, 2, 0, 3, 1, 4]) (efwd := [3, 8, 7, 4, 1, 0, 9, 5, 2, 11, 10, 6]) (ebwd := [5, 4, 8, 0, 3, 7, 11, 2, 1, 6, 10, 9]) rfl) lb_p9
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p9) (G2 := graph_p4.deleteEdge 5) (vfwd := [2, 3, 4, 0, 1, 7, 8, 9, 5, 6]) (vbwd := [3, 4, 0, 1, 2, 8, 9, 5, 6, 7]) (efwd := [5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4]) (ebwd := [7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6]) rfl) lb_p9
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p7) (G2 := graph_p4.deleteEdge 6) (vfwd := [2, 7, 5, 8, 3, 1, 9, 0, 6, 4]) (vbwd := [7, 5, 0, 4, 9, 2, 8, 1, 3, 6]) (efwd := [2, 1, 11, 8, 0, 9, 7, 4, 3, 5, 6, 10]) (ebwd := [4, 1, 0, 8, 7, 9, 10, 6, 3, 5, 11, 2]) rfl) lb_p7
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p9) (G2 := graph_p4.deleteEdge 7) (vfwd := [4, 3, 2, 7, 9, 0, 8, 1, 5, 6]) (vbwd := [5, 7, 2, 1, 0, 8, 9, 3, 6, 4]) (efwd := [9, 5, 7, 8, 6, 2, 3, 1, 0, 10, 11, 4]) (ebwd := [8, 7, 5, 6, 11, 1, 4, 2, 3, 0, 9, 10]) rfl) lb_p9
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p12) (G2 := graph_p4.deleteEdge 8) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) (fcLB_mono lb_p12 (by decide))
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p9) (G2 := graph_p4.deleteEdge 9) (vfwd := [5, 8, 6, 1, 0, 7, 3, 9, 2, 4]) (vbwd := [4, 3, 8, 6, 9, 0, 2, 5, 1, 7]) (efwd := [1, 4, 8, 5, 3, 11, 10, 2, 6, 0, 9, 7]) (ebwd := [9, 0, 7, 4, 1, 3, 8, 11, 2, 10, 6, 5]) rfl) lb_p9
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p7) (G2 := graph_p4.deleteEdge 10) (vfwd := [4, 0, 5, 8, 3, 9, 1, 7, 6, 2]) (vbwd := [1, 6, 9, 4, 0, 2, 8, 7, 3, 5]) (efwd := [10, 0, 3, 9, 1, 6, 8, 4, 11, 7, 5, 2]) (ebwd := [1, 4, 11, 2, 7, 10, 5, 9, 6, 3, 0, 8]) rfl) lb_p7
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p7) (G2 := graph_p4.deleteEdge 11) (vfwd := [4, 9, 6, 8, 3, 0, 7, 1, 5, 2]) (vbwd := [5, 7, 9, 4, 0, 8, 2, 6, 3, 1]) (efwd := [10, 11, 1, 4, 3, 2, 8, 9, 0, 7, 5, 6]) (ebwd := [8, 2, 5, 4, 3, 10, 11, 9, 6, 7, 0, 1]) rfl) lb_p7
  | 12 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p7) (G2 := graph_p4.deleteEdge 12) (vfwd := [6, 9, 4, 3, 8, 1, 7, 0, 2, 5]) (vbwd := [7, 5, 8, 3, 2, 9, 0, 6, 4, 1]) (efwd := [3, 11, 6, 7, 10, 0, 8, 5, 2, 4, 9, 1]) (ebwd := [5, 11, 8, 0, 9, 7, 2, 3, 6, 10, 4, 1]) rfl) lb_p7
  | _ + 13 => exact absurd hj (by simp [graph_p4, mkFinGraph])

theorem lb_cov_p3 : FcLB (coverFn graph_p3) 19 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_Petersen_n3_cov

theorem lb_p3 : FcLB (protectedFn graph_p3) 30 := by
  apply theorem_5_amplification (G := graph_p3) (N := 30) (by decide) ?_ ?_ lb_cov_p3 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_p3.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_p3.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_p3.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_p3.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_p3.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_p3.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_p3.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_p3.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_p3.deg 8) = true)
  | 9 => exact le_of_ble (rfl : Nat.ble 2 (graph_p3.deg 9) = true)
  | _ + 10 => exact absurd hv (by simp [graph_p3, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p5) (G2 := graph_p3.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_p5
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p6) (G2 := graph_p3.deleteEdge 1) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_p6
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p7) (G2 := graph_p3.deleteEdge 2) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_p7
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p8) (G2 := graph_p3.deleteEdge 3) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_p8
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p8) (G2 := graph_p3.deleteEdge 4) (vfwd := [1, 0, 4, 9, 6, 2, 5, 3, 7, 8]) (vbwd := [1, 0, 5, 7, 2, 6, 4, 8, 9, 3]) (efwd := [1, 9, 0, 10, 6, 7, 11, 5, 4, 2, 3, 8]) (ebwd := [2, 0, 9, 10, 8, 7, 4, 5, 11, 1, 3, 6]) rfl) lb_p8
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p6) (G2 := graph_p3.deleteEdge 5) (vfwd := [2, 7, 5, 8, 3, 1, 9, 0, 6, 4]) (vbwd := [7, 5, 0, 4, 9, 2, 8, 1, 3, 6]) (efwd := [1, 5, 11, 8, 0, 9, 7, 3, 2, 4, 6, 10]) (ebwd := [4, 0, 8, 7, 9, 1, 10, 6, 3, 5, 11, 2]) rfl) lb_p6
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p7) (G2 := graph_p3.deleteEdge 6) (vfwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (vbwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (efwd := [0, 5, 10, 4, 1, 2, 7, 6, 9, 8, 3, 11]) (ebwd := [0, 4, 5, 10, 3, 1, 7, 6, 9, 8, 2, 11]) rfl) lb_p7
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p9) (G2 := graph_p3.deleteEdge 7) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_p9
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p9) (G2 := graph_p3.deleteEdge 8) (vfwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (vbwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (efwd := [0, 5, 6, 10, 4, 1, 2, 7, 9, 8, 3, 11]) (ebwd := [0, 5, 6, 10, 4, 1, 2, 7, 9, 8, 3, 11]) rfl) lb_p9
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p10) (G2 := graph_p3.deleteEdge 9) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_p10
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p10) (G2 := graph_p3.deleteEdge 10) (vfwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (vbwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (efwd := [0, 5, 6, 10, 4, 1, 2, 8, 7, 9, 3, 11]) (ebwd := [0, 5, 6, 10, 4, 1, 2, 8, 7, 9, 3, 11]) rfl) lb_p10
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p8) (G2 := graph_p3.deleteEdge 11) (vfwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (vbwd := [5, 7, 2, 3, 8, 0, 9, 1, 4, 6]) (efwd := [0, 5, 6, 4, 1, 2, 8, 7, 10, 9, 3, 11]) (ebwd := [0, 4, 5, 10, 3, 1, 2, 7, 6, 9, 8, 11]) rfl) lb_p8
  | 12 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p11) (G2 := graph_p3.deleteEdge 12) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_p11
  | _ + 13 => exact absurd hj (by simp [graph_p3, mkFinGraph])

theorem lb_p2 : FcLB (protectedFn graph_p2) 30 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_Petersen_n2_direct

theorem lb_cov_p1 : FcLB (coverFn graph_p1) 21 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_Petersen_n1_cov

theorem lb_p1 : FcLB (protectedFn graph_p1) 32 := by
  apply theorem_5_amplification (G := graph_p1) (N := 32) (by decide) ?_ ?_ lb_cov_p1 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_p1.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_p1.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_p1.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_p1.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_p1.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_p1.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_p1.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_p1.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_p1.deg 8) = true)
  | 9 => exact le_of_ble (rfl : Nat.ble 2 (graph_p1.deg 9) = true)
  | _ + 10 => exact absurd hv (by simp [graph_p1, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p2) (G2 := graph_p1.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) rfl) lb_p2
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p3) (G2 := graph_p1.deleteEdge 1) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) rfl) lb_p3
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p2) (G2 := graph_p1.deleteEdge 2) (vfwd := [1, 0, 4, 9, 6, 2, 5, 3, 7, 8]) (vbwd := [1, 0, 5, 7, 2, 6, 4, 8, 9, 3]) (efwd := [4, 10, 0, 1, 11, 7, 8, 12, 6, 5, 2, 3, 9]) (ebwd := [2, 3, 10, 11, 0, 9, 8, 5, 6, 12, 1, 4, 7]) rfl) lb_p2
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p2) (G2 := graph_p1.deleteEdge 3) (vfwd := [1, 0, 4, 3, 2, 6, 5, 9, 8, 7]) (vbwd := [1, 0, 4, 3, 2, 6, 5, 9, 8, 7]) (efwd := [12, 10, 0, 9, 7, 11, 6, 4, 8, 3, 2, 5, 1]) (ebwd := [2, 12, 10, 9, 7, 11, 6, 4, 8, 3, 1, 5, 0]) rfl) lb_p2
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p3) (G2 := graph_p1.deleteEdge 4) (vfwd := [1, 0, 5, 7, 2, 6, 4, 8, 9, 3]) (vbwd := [1, 0, 4, 9, 6, 2, 5, 3, 7, 8]) (efwd := [3, 0, 10, 11, 1, 9, 8, 5, 6, 12, 2, 4, 7]) (ebwd := [1, 4, 10, 0, 11, 7, 8, 12, 6, 5, 2, 3, 9]) rfl) lb_p3
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p3) (G2 := graph_p1.deleteEdge 5) (vfwd := [1, 0, 4, 9, 6, 2, 5, 3, 7, 8]) (vbwd := [1, 0, 5, 7, 2, 6, 4, 8, 9, 3]) (efwd := [2, 10, 0, 1, 11, 7, 8, 12, 6, 5, 3, 4, 9]) (ebwd := [2, 3, 0, 10, 11, 9, 8, 5, 6, 12, 1, 4, 7]) rfl) lb_p3
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p3) (G2 := graph_p1.deleteEdge 6) (vfwd := [1, 0, 5, 8, 6, 2, 4, 7, 3, 9]) (vbwd := [1, 0, 5, 8, 6, 2, 4, 7, 3, 9]) (efwd := [2, 0, 10, 7, 9, 1, 6, 4, 8, 5, 3, 12, 11]) (ebwd := [1, 5, 0, 10, 7, 9, 6, 3, 8, 4, 2, 12, 11]) rfl) lb_p3
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p4) (G2 := graph_p1.deleteEdge 7) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) rfl) lb_p4
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p3) (G2 := graph_p1.deleteEdge 8) (vfwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (vbwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (efwd := [10, 2, 3, 12, 6, 5, 8, 1, 7, 11, 0, 9, 4]) (ebwd := [10, 7, 1, 2, 12, 5, 4, 8, 6, 11, 0, 9, 3]) rfl) lb_p3
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p4) (G2 := graph_p1.deleteEdge 9) (vfwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (vbwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (efwd := [10, 8, 2, 3, 12, 6, 5, 1, 7, 11, 0, 9, 4]) (ebwd := [10, 7, 2, 3, 12, 6, 5, 8, 1, 11, 0, 9, 4]) rfl) lb_p4
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p3) (G2 := graph_p1.deleteEdge 10) (vfwd := [0, 1, 6, 9, 4, 5, 2, 8, 7, 3]) (vbwd := [0, 1, 6, 9, 4, 5, 2, 8, 7, 3]) (efwd := [0, 3, 2, 6, 12, 4, 9, 11, 7, 1, 10, 8, 5]) (ebwd := [0, 9, 2, 1, 5, 12, 3, 8, 11, 6, 10, 7, 4]) rfl) lb_p3
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p2) (G2 := graph_p1.deleteEdge 11) (vfwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (vbwd := [0, 1, 2, 7, 5, 4, 6, 3, 9, 8]) (efwd := [8, 2, 3, 12, 6, 5, 9, 1, 7, 11, 0, 10, 4]) (ebwd := [10, 7, 1, 2, 12, 5, 4, 8, 0, 6, 11, 9, 3]) rfl) lb_p2
  | 12 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p3) (G2 := graph_p1.deleteEdge 12) (vfwd := [0, 1, 6, 8, 5, 4, 2, 9, 3, 7]) (vbwd := [0, 1, 6, 8, 5, 4, 2, 9, 3, 7]) (efwd := [11, 3, 2, 5, 4, 12, 7, 10, 9, 8, 0, 1, 6]) (ebwd := [10, 11, 2, 1, 4, 3, 12, 6, 9, 8, 7, 0, 5]) rfl) lb_p3
  | 13 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p3) (G2 := graph_p1.deleteEdge 13) (vfwd := [1, 0, 4, 3, 2, 6, 5, 9, 8, 7]) (vbwd := [1, 0, 4, 3, 2, 6, 5, 9, 8, 7]) (efwd := [3, 11, 0, 10, 8, 12, 7, 5, 9, 4, 2, 6, 1]) (ebwd := [2, 12, 10, 0, 9, 7, 11, 6, 4, 8, 3, 1, 5]) rfl) lb_p3
  | _ + 14 => exact absurd hj (by simp [graph_p1, mkFinGraph])

theorem lb_cov_p0 : FcLB (coverFn graph_p0) 23 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_Petersen_n0_cov

theorem lb_p0 : FcLB (protectedFn graph_p0) 34 := by
  apply theorem_5_amplification (G := graph_p0) (N := 34) (by decide) ?_ ?_ lb_cov_p0 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_p0.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_p0.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_p0.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_p0.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_p0.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_p0.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_p0.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_p0.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_p0.deg 8) = true)
  | 9 => exact le_of_ble (rfl : Nat.ble 2 (graph_p0.deg 9) = true)
  | _ + 10 => exact absurd hv (by simp [graph_p0, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]) rfl) lb_p1
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 1) (vfwd := [0, 5, 7, 2, 1, 4, 8, 9, 3, 6]) (vbwd := [0, 4, 3, 8, 5, 1, 9, 2, 6, 7]) (efwd := [11, 12, 1, 10, 9, 6, 7, 13, 2, 5, 8, 0, 3, 4]) (ebwd := [11, 2, 8, 12, 13, 9, 5, 6, 10, 4, 3, 0, 1, 7]) rfl) lb_p1
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 2) (vfwd := [5, 7, 2, 1, 0, 8, 9, 3, 6, 4]) (vbwd := [4, 3, 2, 7, 9, 0, 8, 1, 5, 6]) (efwd := [10, 9, 6, 7, 13, 2, 5, 8, 0, 3, 4, 1, 11, 12]) (ebwd := [8, 11, 5, 9, 10, 6, 2, 3, 7, 1, 0, 12, 13, 4]) rfl) lb_p1
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 3) (vfwd := [1, 2, 3, 4, 0, 6, 7, 8, 9, 5]) (vbwd := [4, 0, 1, 2, 3, 9, 5, 6, 7, 8]) (efwd := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2]) (ebwd := [11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_p1
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 4) (vfwd := [1, 6, 8, 3, 2, 0, 9, 5, 4, 7]) (vbwd := [5, 0, 4, 3, 8, 7, 1, 9, 2, 6]) (efwd := [0, 1, 4, 13, 12, 9, 10, 2, 5, 8, 11, 3, 6, 7]) (ebwd := [0, 1, 7, 11, 2, 8, 12, 13, 9, 5, 6, 10, 4, 3]) rfl) lb_p1
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 5) (vfwd := [6, 8, 3, 2, 1, 9, 5, 4, 7, 0]) (vbwd := [9, 4, 3, 2, 7, 6, 0, 8, 1, 5]) (efwd := [13, 12, 9, 10, 2, 5, 8, 11, 3, 6, 7, 4, 0, 1]) (ebwd := [12, 13, 4, 8, 11, 5, 9, 10, 6, 2, 3, 7, 1, 0]) rfl) lb_p1
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 6) (vfwd := [2, 3, 4, 0, 1, 7, 8, 9, 5, 6]) (vbwd := [3, 4, 0, 1, 2, 8, 9, 5, 6, 7]) (efwd := [6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5]) (ebwd := [8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_p1
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 7) (vfwd := [2, 7, 5, 0, 1, 3, 9, 8, 4, 6]) (vbwd := [3, 4, 0, 5, 8, 2, 9, 1, 7, 6]) (efwd := [6, 9, 2, 7, 12, 1, 10, 5, 0, 11, 8, 3, 4, 13]) (ebwd := [8, 5, 2, 11, 12, 7, 0, 3, 10, 1, 6, 9, 4, 13]) rfl) lb_p1
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 8) (vfwd := [7, 9, 4, 0, 5, 2, 6, 3, 1, 8]) (vbwd := [3, 8, 5, 7, 2, 4, 6, 0, 9, 1]) (efwd := [7, 6, 12, 13, 4, 11, 8, 9, 1, 0, 3, 2, 10, 5]) (ebwd := [9, 8, 11, 10, 4, 13, 1, 0, 6, 7, 12, 5, 2, 3]) rfl) lb_p1
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 9) (vfwd := [3, 4, 0, 1, 2, 8, 9, 5, 6, 7]) (vbwd := [2, 3, 4, 0, 1, 7, 8, 9, 5, 6]) (efwd := [9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4]) rfl) lb_p1
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 10) (vfwd := [3, 8, 5, 0, 4, 2, 6, 7, 1, 9]) (vbwd := [3, 8, 5, 0, 4, 2, 6, 7, 1, 9]) (efwd := [6, 7, 10, 5, 4, 1, 2, 8, 11, 0, 3, 9, 12, 13]) (ebwd := [9, 5, 6, 10, 4, 3, 0, 1, 7, 11, 2, 8, 12, 13]) rfl) lb_p1
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 11) (vfwd := [5, 8, 3, 2, 7, 0, 6, 4, 1, 9]) (vbwd := [5, 8, 3, 2, 7, 0, 6, 4, 1, 9]) (efwd := [1, 11, 10, 5, 4, 6, 9, 12, 7, 3, 0, 2, 8, 13]) (ebwd := [10, 0, 11, 9, 4, 3, 5, 8, 12, 6, 2, 1, 7, 13]) rfl) lb_p1
  | 12 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 12) (vfwd := [0, 4, 3, 2, 1, 5, 9, 8, 7, 6]) (vbwd := [0, 4, 3, 2, 1, 5, 9, 8, 7, 6]) (efwd := [1, 11, 9, 12, 8, 6, 10, 5, 3, 7, 2, 0, 4, 13]) (ebwd := [11, 0, 10, 8, 12, 7, 5, 9, 4, 2, 6, 1, 3, 13]) rfl) lb_p1
  | 13 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 13) (vfwd := [4, 9, 6, 1, 0, 3, 7, 8, 2, 5]) (vbwd := [4, 3, 8, 5, 0, 9, 2, 6, 7, 1]) (efwd := [9, 10, 13, 8, 7, 4, 5, 11, 0, 3, 6, 12, 1, 2]) (ebwd := [8, 12, 13, 9, 5, 6, 10, 4, 3, 0, 1, 7, 11, 2]) rfl) lb_p1
  | 14 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_p1) (G2 := graph_p0.deleteEdge 14) (vfwd := [6, 9, 4, 0, 1, 8, 7, 3, 5, 2]) (vbwd := [3, 4, 9, 7, 2, 8, 0, 6, 5, 1]) (efwd := [5, 10, 13, 8, 2, 12, 9, 6, 0, 1, 11, 4, 3, 7]) (ebwd := [8, 9, 4, 12, 11, 0, 7, 13, 3, 6, 1, 10, 5, 2]) rfl) lb_p1
  | _ + 15 => exact absurd hj (by simp [graph_p0, mkFinGraph])

theorem B_Petersen_plus_eq_34 : ExactComplexity (protectedFn graph_Petersen) 34 :=
  exactComplexity_of_bounds lb_p0
    (protectedFn_monUB_of_matching (G := graph_Petersen) (M := [0, 2, 5, 6, 13]) (by decide) (isMatching_of_check rfl))

end FcKernel.P4_Petersen
