/-
  Sunshot 1 — Frankl Union-Closed Conjecture:
  Proven-Sound Rational k-Way & Mixture Coupling Certificate Verifier (`checkFranklBound`)
  and Pure-Kernel (`rfl`) Positive/Negative Self-Tests in 100% Pure Init/Std Lean 4.36.0.
-/

import UnionEntropy

namespace SunshotFrankl

/-! ## Section 1: Coupling Specifications (`CouplingKind`) -/

/-- Coupling probability map specification:
    - `pureK k`: symmetric `k`-way independent union `p ↦ 1 - (1 - p)^k`;
    - `mixture terms`: convex mixture `p ↦ ∑ (w_j, k_j), w_j · (1 - (1 - p)^{k_j})`. -/
inductive CouplingKind where
  | pureK (k : Nat)
  | mixture (terms : List (RatQ × Nat))
  deriving Repr

/-- Evaluate a weighted mixture `∑ w_j · (1 - (1 - p)^{k_j})`. -/
def evalMix : List (RatQ × Nat) → RatQ → RatQ
  | [], _ => RatQ.zero
  | (w, k) :: rest, p => w * unionProbK k p + evalMix rest p

/-- Sum of weights in a mixture specification. -/
def sumWeights : List (RatQ × Nat) → RatQ
  | [] => RatQ.zero
  | (w, _) :: rest => w + sumWeights rest

/-- Evaluate a coupling probability map at `p : RatQ`. -/
def CouplingKind.eval : CouplingKind → RatQ → RatQ
  | .pureK k, p => unionProbK k p
  | .mixture terms, p => evalMix terms p

/-- Computable validity check for a coupling map:
    - `pureK k`: `2 ≤ k`;
    - `mixture terms`: non-empty, every term has weight `w > 0` and arity `k ≥ 2`, and `∑ w_j = 1`. -/
def CouplingKind.isValid : CouplingKind → Bool
  | .pureK k => decide (2 ≤ k)
  | .mixture terms =>
      !terms.isEmpty &&
      terms.all (fun wk => RatQ.zero.ltB wk.1 && decide (2 ≤ wk.2)) &&
      (sumWeights terms).eqvB RatQ.one

/-! ### Algebraic & Monotonicity Lemmas for `CouplingKind.eval` -/

private theorem ratQ_add_mul_eqv (a b c : RatQ) :
    RatQ.eqv ((a + b) * c) (a * c + b * c) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * c.num) *
       (((a.den * c.den) * (b.den * c.den) : Nat) : Int) =
       ((a.num * c.num) * ((b.den * c.den : Nat) : Int) +
        (b.num * c.num) * ((a.den * c.den : Nat) : Int)) *
       (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

private theorem ratQ_add_zero_eqv (a : RatQ) : RatQ.eqv (a + 0) a :=
  RatQ.eqv_trans (RatQ.add_comm_eqv a 0) (RatQ.zero_add_eqv a)

private theorem evalMix_mono :
    ∀ (terms : List (RatQ × Nat)),
      terms.all (fun wk => RatQ.zero.ltB wk.1 && decide (2 ≤ wk.2)) = true →
      ∀ {a b : RatQ}, a ≤ b → b ≤ 1 → evalMix terms a ≤ evalMix terms b
  | [], _, _, _, _, _ => RatQ.le_refl _
  | (w, k) :: rest, hall, a, b, hab, hb => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hw0 : (0 : RatQ) ≤ w := RatQ.le_of_lt ((RatQ.lt_iff_ltB _ _).mpr hall.1.1)
      have hu : unionProbK k a ≤ unionProbK k b := unionProbK_mono hab hb
      have hterm : w * unionProbK k a ≤ w * unionProbK k b :=
        RatQ.mul_le_mul_of_nonneg_left hw0 hu
      have hrest : evalMix rest a ≤ evalMix rest b :=
        evalMix_mono rest hall.2 hab hb
      exact RatQ.add_le_add hterm hrest

private theorem evalMix_nonneg :
    ∀ (terms : List (RatQ × Nat)),
      terms.all (fun wk => RatQ.zero.ltB wk.1 && decide (2 ≤ wk.2)) = true →
      ∀ {p : RatQ}, (0 : RatQ) ≤ p → p ≤ 1 → (0 : RatQ) ≤ evalMix terms p
  | [], _, _, _, _ => RatQ.le_refl _
  | (w, k) :: rest, hall, p, hp0, hp1 => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hw0 : (0 : RatQ) ≤ w := RatQ.le_of_lt ((RatQ.lt_iff_ltB _ _).mpr hall.1.1)
      have hu0 : (0 : RatQ) ≤ unionProbK k p := (unionProbK_in_unit hp0 hp1).1
      have hterm : (0 : RatQ) ≤ w * unionProbK k p := RatQ.mul_nonneg hw0 hu0
      have hrest : (0 : RatQ) ≤ evalMix rest p := evalMix_nonneg rest hall.2 hp0 hp1
      have hsum : (0 : RatQ) + 0 ≤ w * unionProbK k p + evalMix rest p :=
        RatQ.add_le_add hterm hrest
      have hz : RatQ.eqv ((0 : RatQ) + 0) 0 := by decide
      exact RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp hz).2 hsum

private theorem evalMix_le_sumWeights :
    ∀ (terms : List (RatQ × Nat)),
      terms.all (fun wk => RatQ.zero.ltB wk.1 && decide (2 ≤ wk.2)) = true →
      ∀ {p : RatQ}, (0 : RatQ) ≤ p → p ≤ 1 → evalMix terms p ≤ sumWeights terms
  | [], _, _, _, _ => RatQ.le_refl _
  | (w, k) :: rest, hall, p, hp0, hp1 => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hw0 : (0 : RatQ) ≤ w := RatQ.le_of_lt ((RatQ.lt_iff_ltB _ _).mpr hall.1.1)
      have hu1 : unionProbK k p ≤ 1 := (unionProbK_in_unit hp0 hp1).2
      have hterm : w * unionProbK k p ≤ w :=
        RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hw0 hu1)
          ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.mul_one_eqv w)).1
      have hrest : evalMix rest p ≤ sumWeights rest :=
        evalMix_le_sumWeights rest hall.2 hp0 hp1
      exact RatQ.add_le_add hterm hrest

private theorem evalMix_gt_mul_sumWeights :
    ∀ (terms : List (RatQ × Nat)),
      terms ≠ [] →
      terms.all (fun wk => RatQ.zero.ltB wk.1 && decide (2 ≤ wk.2)) = true →
      ∀ {p : RatQ}, (0 : RatQ) < p → p < 1 →
        sumWeights terms * p < evalMix terms p
  | [], hne, _, _, _, _ => absurd rfl hne
  | [(w, k)], _, hall, p, hp0, hp1 => by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                 decide_eq_true_eq] at hall
      have hw : (0 : RatQ) < w := (RatQ.lt_iff_ltB _ _).mpr hall.1
      have hgt : p < unionProbK k p := unionProbK_gt_self hall.2 hp0 hp1
      have hmul : w * p < w * unionProbK k p := RatQ.mul_lt_mul_of_pos_left hw hgt
      have hL : RatQ.eqv ((w + 0) * p) (w * p) := by
        have h0 := (RatQ.eqv_iff_le_and_le _ _).mp (ratQ_add_zero_eqv w)
        rw [RatQ.eqv_iff_le_and_le]
        exact ⟨RatQ.mul_le_mul_of_nonneg_right (RatQ.le_of_lt hp0) h0.1,
               RatQ.mul_le_mul_of_nonneg_right (RatQ.le_of_lt hp0) h0.2⟩
      have hR : RatQ.eqv (w * unionProbK k p + 0) (w * unionProbK k p) :=
        ratQ_add_zero_eqv _
      show (w + 0) * p < w * unionProbK k p + 0
      exact RatQ.lt_of_le_of_lt ((RatQ.eqv_iff_le_and_le _ _).mp hL).1
        (RatQ.lt_of_lt_of_le hmul ((RatQ.eqv_iff_le_and_le _ _).mp hR).2)
  | (w, k) :: t :: rest, _, hall, p, hp0, hp1 => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hw : (0 : RatQ) < w := (RatQ.lt_iff_ltB _ _).mpr hall.1.1
      have hgt : p < unionProbK k p := unionProbK_gt_self hall.1.2 hp0 hp1
      have hmul : w * p < w * unionProbK k p := RatQ.mul_lt_mul_of_pos_left hw hgt
      have hall_tail : (t :: rest).all (fun wk => RatQ.zero.ltB wk.1 && decide (2 ≤ wk.2)) = true := by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
        exact hall.2
      have ih : sumWeights (t :: rest) * p < evalMix (t :: rest) p :=
        evalMix_gt_mul_sumWeights (t :: rest) (by simp) hall_tail hp0 hp1
      have hsum : w * p + sumWeights (t :: rest) * p <
                  w * unionProbK k p + evalMix (t :: rest) p :=
        RatQ.add_lt_add_of_le_of_lt (RatQ.le_of_lt hmul) ih
      have hdist := (RatQ.eqv_iff_le_and_le _ _).mp
        (ratQ_add_mul_eqv w (sumWeights (t :: rest)) p)
      exact RatQ.lt_of_le_of_lt hdist.1 hsum

theorem CouplingKind.eval_mono {kind : CouplingKind} (hv : kind.isValid = true)
    {a b : RatQ} (hab : a ≤ b) (hb : b ≤ 1) :
    kind.eval a ≤ kind.eval b := by
  cases kind with
  | pureK k => exact unionProbK_mono hab hb
  | mixture terms =>
      simp only [CouplingKind.isValid, Bool.and_eq_true] at hv
      exact evalMix_mono terms hv.1.2 hab hb

theorem CouplingKind.eval_in_unit {kind : CouplingKind} (hv : kind.isValid = true)
    {p : RatQ} (hp0 : (0 : RatQ) ≤ p) (hp1 : p ≤ 1) :
    (0 : RatQ) ≤ kind.eval p ∧ kind.eval p ≤ 1 := by
  cases kind with
  | pureK k => exact unionProbK_in_unit hp0 hp1
  | mixture terms =>
      simp only [CouplingKind.isValid, Bool.and_eq_true] at hv
      have hsum1 : RatQ.eqv (sumWeights terms) RatQ.one :=
        (RatQ.eqv_iff_eqvB _ _).mpr hv.2
      exact ⟨evalMix_nonneg terms hv.1.2 hp0 hp1,
             RatQ.le_trans (evalMix_le_sumWeights terms hv.1.2 hp0 hp1)
               ((RatQ.eqv_iff_le_and_le _ _).mp hsum1).1⟩

theorem CouplingKind.eval_gt_self {kind : CouplingKind} (hv : kind.isValid = true)
    {p : RatQ} (hp0 : (0 : RatQ) < p) (hp1 : p < 1) :
    p < kind.eval p := by
  cases kind with
  | pureK k =>
      simp only [CouplingKind.isValid, decide_eq_true_eq] at hv
      exact unionProbK_gt_self hv hp0 hp1
  | mixture terms =>
      simp only [CouplingKind.isValid, Bool.and_eq_true] at hv
      have hne : terms ≠ [] := by
        cases terms with
        | nil => simp at hv
        | cons _ _ => simp
      have hsum1 : RatQ.eqv (sumWeights terms) RatQ.one :=
        (RatQ.eqv_iff_eqvB _ _).mpr hv.2
      have hlt := evalMix_gt_mul_sumWeights terms hne hv.1.2 hp0 hp1
      have hp_eqv : RatQ.eqv p (sumWeights terms * p) := by
        have h1 := (RatQ.eqv_iff_le_and_le _ _).mp hsum1
        have h1p := (RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_mul_eqv p)
        rw [RatQ.eqv_iff_le_and_le]
        exact ⟨RatQ.le_trans h1p.2 (RatQ.mul_le_mul_of_nonneg_right (RatQ.le_of_lt hp0) h1.2),
               RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right (RatQ.le_of_lt hp0) h1.1) h1p.1⟩
      exact RatQ.lt_of_le_of_lt ((RatQ.eqv_iff_le_and_le _ _).mp hp_eqv).1 hlt

/-! ## Section 2: `CouplingCertificate`, `checkFranklBound`, & Soundness Proof -/

/-- A rational coupling certificate proposing a union-closed frequency threshold `theta`. -/
structure CouplingCertificate where
  /-- Candidate frequency threshold `θ`. -/
  theta : RatQ
  /-- Coupling specification (`pureK k` for `k ≥ 2`, or valid convex `mixture`). -/
  kind : CouplingKind
  /-- Entropy comparison factor (`factor = 1` for standard symmetric `k`-way bounds). -/
  factor : RatQ
  /-- Boundary `ε > 0` separating the analytic near-0 regime `(0, ε]` from `[ε, θ]`. -/
  eps : RatQ
  /-- Strictly increasing rational knots `[t₀, ..., tₘ]` with `t₀ = ε` and `tₘ = θ`. -/
  knots : List RatQ
  deriving Repr

/-- Per-interval exact rational strict entropy gap check for `cert` on `[a, b]`. -/
def stepCert (cert : CouplingCertificate) (a b : RatQ) : Bool :=
  (cert.factor * hHiMaxOn a b).ltB
    (hLo (RatQ.min (cert.kind.eval a) (1 - cert.kind.eval b)))

/-- Computable rational coupling certificate verifier.
    Note that there is NO artificial `theta < 1/2` cutoff: for `factor = 1`, any `theta ≥ 1/2`
    is rejected mathematically by the interval entropy comparison `hHi(1/2) > 1 ≥ hLo(u(p))`
    and/or the near-0 dominance check `u(eps) ≤ 1/2`. -/
def checkFranklBound (cert : CouplingCertificate) : Bool :=
  cert.kind.isValid &&
  RatQ.zero.ltB cert.factor &&
  cert.factor.leB RatQ.one &&
  RatQ.zero.ltB cert.eps &&
  cert.eps.ltB cert.theta &&
  cert.theta.ltB RatQ.one &&
  (cert.kind.eval cert.eps).leB RatQ.half &&
  match cert.knots with
  | a :: b :: rest =>
      a.eqvB cert.eps &&
      (lastKnot (a :: b :: rest)).eqvB cert.theta &&
      checkKnotChain (stepCert cert) (a :: b :: rest)
  | _ => false

/-- Semantic validity of a coupling certificate: holds continuously for ALL rationals in `(0, θ]`. -/
structure ValidCouplingBound (cert : CouplingCertificate) : Prop where
  kind_valid : cert.kind.isValid = true
  factor_pos : (0 : RatQ) < cert.factor
  factor_le_one : cert.factor ≤ 1
  eps_pos : (0 : RatQ) < cert.eps
  eps_lt_theta : cert.eps < cert.theta
  theta_lt_one : cert.theta < 1
  near_zero_dom : ∀ p : RatQ, (0 : RatQ) < p → p ≤ cert.eps →
    p < cert.kind.eval p ∧ cert.kind.eval p ≤ RatQ.half
  grid_dom : ∀ p : RatQ, cert.eps ≤ p → p ≤ cert.theta →
    cert.factor * hHi p < hLo (cert.kind.eval p)

/-- **Theorem `checkFranklBound_sound`**: Any certificate accepted by `checkFranklBound`
    provably satisfies `ValidCouplingBound` across all rationals `p ∈ (0, θ]`. -/
theorem checkFranklBound_sound (cert : CouplingCertificate)
    (h : checkFranklBound cert = true) :
    ValidCouplingBound cert := by
  unfold checkFranklBound at h
  cases hknots : cert.knots with
  | nil => simp [hknots] at h
  | cons a tail =>
      cases tail with
      | nil => simp [hknots] at h
      | cons b rest =>
          simp only [hknots, Bool.and_eq_true] at h
          rcases h with ⟨⟨⟨⟨⟨⟨⟨hkind, hfposB⟩, hfle1B⟩, heps0B⟩, hepsthB⟩, hth1B⟩, huepsB⟩,
                         ⟨⟨haeqB, hlastB⟩, hchain⟩⟩
          have hfpos : (0 : RatQ) < cert.factor := (RatQ.lt_iff_ltB _ _).mpr hfposB
          have hfle1 : cert.factor ≤ 1 := (RatQ.le_iff_leB _ _).mpr hfle1B
          have heps0 : (0 : RatQ) < cert.eps := (RatQ.lt_iff_ltB _ _).mpr heps0B
          have hepsth : cert.eps < cert.theta := (RatQ.lt_iff_ltB _ _).mpr hepsthB
          have hth1 : cert.theta < 1 := (RatQ.lt_iff_ltB _ _).mpr hth1B
          have hueps : cert.kind.eval cert.eps ≤ RatQ.half := (RatQ.le_iff_leB _ _).mpr huepsB
          have haeq : RatQ.eqv a cert.eps := (RatQ.eqv_iff_eqvB _ _).mpr haeqB
          have hlast : RatQ.eqv (lastKnot (a :: b :: rest)) cert.theta :=
            (RatQ.eqv_iff_eqvB _ _).mpr hlastB
          refine ⟨hkind, hfpos, hfle1, heps0, hepsth, hth1, ?_, ?_⟩
          · intro p hp0 hpeps
            have hp_lt1 : p < 1 := RatQ.lt_of_le_of_lt hpeps (RatQ.lt_trans hepsth hth1)
            have heps_le1 : cert.eps ≤ 1 := RatQ.le_of_lt (RatQ.lt_trans hepsth hth1)
            exact ⟨CouplingKind.eval_gt_self hkind hp0 hp_lt1,
                   RatQ.le_trans (CouplingKind.eval_mono hkind hpeps heps_le1) hueps⟩
          · intro p hepsp hpth
            have hap : a ≤ p := RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp haeq).1 hepsp
            have hplast : p ≤ lastKnot (a :: b :: rest) :=
              RatQ.le_trans hpth ((RatQ.eqv_iff_le_and_le _ _).mp hlast).2
            obtain ⟨u, v, _, hup, hpv, hvlast, hstep⟩ :=
              checkKnotChain_covers_bounded (stepCert cert) a b rest hchain p hap hplast
            have hv_le_th : v ≤ cert.theta :=
              RatQ.le_trans hvlast ((RatQ.eqv_iff_le_and_le _ _).mp hlast).1
            have hv_le1 : v ≤ 1 := RatQ.le_trans hv_le_th (RatQ.le_of_lt hth1)
            have hp_le1 : p ≤ 1 := RatQ.le_trans hpv hv_le1
            have hua : cert.kind.eval u ≤ cert.kind.eval p :=
              CouplingKind.eval_mono hkind hup hp_le1
            have hub : cert.kind.eval p ≤ cert.kind.eval v :=
              CouplingKind.eval_mono hkind hpv hv_le1
            have h1 : cert.factor * hHi p ≤ cert.factor * hHiMaxOn u v :=
              RatQ.mul_le_mul_of_nonneg_left (RatQ.le_of_lt hfpos) (hHi_le_hHiMaxOn hup hpv)
            have h2 : cert.factor * hHiMaxOn u v <
                      hLo (RatQ.min (cert.kind.eval u) (1 - cert.kind.eval v)) :=
              (RatQ.lt_iff_ltB _ _).mpr hstep
            have h3 : hLo (RatQ.min (cert.kind.eval u) (1 - cert.kind.eval v)) ≤
                      hLo (cert.kind.eval p) :=
              hLo_ge_of_bounds hua hub
            exact RatQ.lt_of_le_of_lt h1 (RatQ.lt_of_lt_of_le h2 h3)

/-- Any valid coupling bound with `1 ≤ factor` mathematically forces `θ < 1/2`
    (since `hHi(1/2) > 1 ≥ hLo(u(1/2))`). -/
theorem validCouplingBound_theta_lt_half {cert : CouplingCertificate}
    (hv : ValidCouplingBound cert) (hf : (1 : RatQ) ≤ cert.factor) :
    cert.theta < RatQ.half := by
  rcases RatQ.lt_or_ge cert.theta RatQ.half with hlt | hge
  · exact hlt
  · exfalso
    have heps_lt_half : cert.eps < RatQ.half := by
      have hdom := hv.near_zero_dom cert.eps hv.eps_pos (RatQ.le_refl cert.eps)
      exact RatQ.lt_of_lt_of_le hdom.1 hdom.2
    have hgrid := hv.grid_dom RatQ.half (RatQ.le_of_lt heps_lt_half) hge
    have h1 : hHi RatQ.half ≤ cert.factor * hHi RatQ.half := by
      have hm := RatQ.mul_le_mul_of_nonneg_right (hHi_nonneg RatQ.half) hf
      exact RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_mul_eqv _)).2 hm
    have hlt_both : hHi RatQ.half < hLo (cert.kind.eval RatQ.half) :=
      RatQ.lt_of_le_of_lt h1 hgrid
    have hcontra : hLo (cert.kind.eval RatQ.half) < hHi RatQ.half :=
      hLo_lt_hHi_half (cert.kind.eval RatQ.half)
    exact RatQ.not_lt_of_le (RatQ.le_of_lt hcontra) hlt_both

/-- Lift a valid coupling bound (with `1 ≤ factor`) to the true entropy inequality
    `∀ p ∈ (0, θ], h(p) < h(u(p))` under `EntropyAxioms`. -/
theorem validCouplingBound_implies_h_gt (E : EntropyAxioms) {cert : CouplingCertificate}
    (hv : ValidCouplingBound cert) (hf : (1 : RatQ) ≤ cert.factor) :
    ∀ p : RatQ, (0 : RatQ) < p → p ≤ cert.theta → E.lt (E.h p) (E.h (cert.kind.eval p)) := by
  intro p hp0 hpth
  rcases RatQ.le_total p cert.eps with hsmall | hbig
  · obtain ⟨hgt, hhalf⟩ := hv.near_zero_dom p hp0 hsmall
    exact E.h_strictMono_half (RatQ.le_of_lt hp0) hgt hhalf
  · have hp_le1 : p ≤ 1 := RatQ.le_trans hpth (RatQ.le_of_lt hv.theta_lt_one)
    have hu_unit := CouplingKind.eval_in_unit hv.kind_valid (RatQ.le_of_lt hp0) hp_le1
    have hgrid := hv.grid_dom p hbig hpth
    have h1 : hHi p ≤ cert.factor * hHi p := by
      have hm := RatQ.mul_le_mul_of_nonneg_right (hHi_nonneg p) hf
      exact RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_mul_eqv _)).2 hm
    have hgap : hHi p < hLo (cert.kind.eval p) := RatQ.lt_of_le_of_lt h1 hgrid
    exact frankl_h_gt_of_envelopes E (RatQ.le_of_lt hp0) hp_le1 hu_unit.1 hu_unit.2 hgap

/-- **End-to-End Certified Frankl Theorem (`frankl_bound_of_cert`)**:
    Any pure `k`-way `CouplingCertificate` with `factor ≥ 1` accepted by `checkFranklBound`
    combines with `EntropyAxioms` to prove that EVERY finite union-closed family `F` has an
    element of frequency strictly greater than `cert.theta`. -/
theorem frankl_bound_of_cert (E : EntropyAxioms) (cert : CouplingCertificate) (k : Nat)
    (hkind : cert.kind = .pureK k) (hf : (1 : RatQ) ≤ cert.factor)
    (hchk : checkFranklBound cert = true) {n : Nat} (F : UnionClosedFamily n) :
    ∃ i : Fin n, cert.theta < elemFreq F i := by
  have hv := checkFranklBound_sound cert hchk
  have hk : 2 ≤ k := by
    have hv_k := hv.kind_valid
    rw [hkind] at hv_k
    exact of_decide_eq_true hv_k
  have hth0 : (0 : RatQ) < cert.theta := RatQ.lt_trans hv.eps_pos hv.eps_lt_theta
  have hth_half : cert.theta < RatQ.half := validCouplingBound_theta_lt_half hv hf
  have hexp : ∀ p : RatQ, (0 : RatQ) < p → p ≤ cert.theta →
      E.lt (E.h p) (E.h (unionProbK k p)) := by
    intro p hp0 hpth
    have h := validCouplingBound_implies_h_gt E hv hf p hp0 hpth
    simpa [hkind, CouplingKind.eval] using h
  exact frankl_chain_rule_reduction E k cert.theta hk hth0 hth_half hexp F

/-! ## Section 3: Universal Barrier Theorems (No Forged Certificate Can Pass) -/

/-- **Universal `θ ≥ 1/2` Rejection**: No certificate whatsoever (for any `eps` or `knots`)
    with `factor ≥ 1` and `θ ≥ 1/2` can be accepted by `checkFranklBound`. -/
theorem no_valid_cert_ge_half (cert : CouplingCertificate)
    (hf : (1 : RatQ) ≤ cert.factor) (hge : RatQ.half ≤ cert.theta) :
    checkFranklBound cert = false := by
  cases h : checkFranklBound cert with
  | false => rfl
  | true =>
      exfalso
      have hlt := validCouplingBound_theta_lt_half (checkFranklBound_sound cert h) hf
      exact RatQ.not_lt_of_le hge hlt

/-- **Universal 2-Way `θ ≥ 382/1000` Rejection**: No 2-way certificate whatsoever (for any
    `eps` or `knots`) with `factor ≥ 1` and `θ ≥ 382/1000` can be accepted by `checkFranklBound`. -/
theorem no_valid_2way_cert_ge_0382 (cert : CouplingCertificate)
    (hkind : cert.kind = .pureK 2) (hf : (1 : RatQ) ≤ cert.factor)
    (hge : q 382 1000 ≤ cert.theta) :
    checkFranklBound cert = false := by
  cases h : checkFranklBound cert with
  | false => rfl
  | true =>
      exfalso
      have hv := checkFranklBound_sound cert h
      let p0 : RatQ := q 382 1000
      have heps_lt_p0 : cert.eps < p0 := by
        rcases RatQ.lt_or_ge cert.eps p0 with hlt | hge_eps
        · exact hlt
        · exfalso
          have hdom := hv.near_zero_dom cert.eps hv.eps_pos (RatQ.le_refl cert.eps)
          have hu_p0 : unionProbK 2 p0 ≤ cert.kind.eval cert.eps := by
            rw [hkind]; exact unionProbK_mono hge_eps (RatQ.le_of_lt (RatQ.lt_trans hv.eps_lt_theta hv.theta_lt_one))
          have hhalf_lt : RatQ.half < unionProbK 2 p0 := by decide
          exact RatQ.not_lt_of_le (RatQ.le_trans hu_p0 hdom.2) hhalf_lt
      have hgrid := hv.grid_dom p0 (RatQ.le_of_lt heps_lt_p0) hge
      have h1 : hHi p0 ≤ cert.factor * hHi p0 := by
        have hm := RatQ.mul_le_mul_of_nonneg_right (hHi_nonneg p0) hf
        exact RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_mul_eqv _)).2 hm
      have hlt : hHi p0 < hLo (unionProbK 2 p0) := by
        have h' := RatQ.lt_of_le_of_lt h1 hgrid
        simpa [hkind, CouplingKind.eval] using h'
      have hrev : hLo (unionProbK 2 p0) ≤ hHi p0 := by decide
      exact RatQ.not_lt_of_le hrev hlt

/-! ## Section 4: Pure-Kernel (`rfl`) Positive & Negative Self-Tests -/

/-- Positive 2-way certificate for `θ = 381/1000 = 0.381`. -/
def cert2Way381 : CouplingCertificate where
  theta := q 381 1000
  kind := .pureK 2
  factor := RatQ.one
  eps := q 1 1000
  knots :=
    [q 1 1000, q 19 10000, q 37 10000, q 73 10000, q 29 2000,
     q 287 10000, q 113 2000, q 549 5000, q 83 400, q 3719 10000, q 381 1000]

/-- Tighter positive 2-way certificate for `θ = 3819/10000 = 0.3819`
    (within `6.6 × 10⁻⁵` of `(3 - √5)/2 ≈ 0.381966`). -/
def cert2Way3819 : CouplingCertificate where
  theta := q 3819 10000
  kind := .pureK 2
  factor := RatQ.one
  eps := q 1 1000
  knots :=
    [q 1 1000, q 19 10000, q 37 10000, q 73 10000, q 29 2000,
     q 287 10000, q 113 2000, q 549 5000, q 83 400, q 3719 10000, q 3819 10000]

/-- Positive 3-way certificate for `θ = 317/1000 = 0.317` (root of `(1 - p)³ = p` is `0.317672`). -/
def cert3Way317 : CouplingCertificate where
  theta := q 317 1000
  kind := .pureK 3
  factor := RatQ.one
  eps := q 1 1000
  knots :=
    [q 1 1000, q 29 10000, q 43 5000, q 51 2000, q 149 2000, q 259 1250, q 317 1000]

/-- Positive 4-way certificate for `θ = 275/1000 = 0.275` (root of `(1 - p)⁴ = p` is `0.275508`). -/
def cert4Way275 : CouplingCertificate where
  theta := q 11 40
  kind := .pureK 4
  factor := RatQ.one
  eps := q 1 1000
  knots :=
    [q 1 1000, q 39 10000, q 31 2000, q 121 2000, q 2209 10000, q 11 40]

/-- Positive weighted mixture certificate `1/2 · u₂ + 1/2 · u₃` for `θ = 345/1000 = 0.345`. -/
def certMix23 : CouplingCertificate where
  theta := q 69 200
  kind := .mixture [(q 1 2, 2), (q 1 2, 3)]
  factor := RatQ.one
  eps := q 1 1000
  knots :=
    [q 1 1000, q 3 1250, q 59 10000, q 73 5000, q 9 250, q 437 5000, q 407 2000, q 69 200]

/-- Invalid forged certificate proposing `θ = 51/100 > 1/2`. -/
def certInvalid051 : CouplingCertificate where
  theta := q 51 100
  kind := .pureK 2
  factor := RatQ.one
  eps := q 1 1000
  knots :=
    [q 1 1000, q 19 10000, q 37 10000, q 73 10000, q 29 2000,
     q 287 10000, q 113 2000, q 549 5000, q 83 400, q 3719 10000, q 45 100, q 51 100]

/-- Invalid forged 2-way certificate proposing `θ = 40/100 > 0.381966`. -/
def certInvalid2Way040 : CouplingCertificate where
  theta := q 40 100
  kind := .pureK 2
  factor := RatQ.one
  eps := q 1 1000
  knots :=
    [q 1 1000, q 19 10000, q 37 10000, q 73 10000, q 29 2000,
     q 287 10000, q 113 2000, q 549 5000, q 83 400, q 3719 10000, q 40 100]

/-- Invalid forged 2-way certificate proposing `θ = 382/1000` (just above `(3 - √5)/2`). -/
def certInvalid2Way0382 : CouplingCertificate where
  theta := q 382 1000
  kind := .pureK 2
  factor := RatQ.one
  eps := q 1 1000
  knots :=
    [q 1 1000, q 19 10000, q 37 10000, q 73 10000, q 29 2000,
     q 287 10000, q 113 2000, q 549 5000, q 83 400, q 3719 10000, q 382 1000]

/-- Invalid forged 3-way certificate proposing `θ = 32/100 > 0.317672`. -/
def certInvalid3Way032 : CouplingCertificate where
  theta := q 32 100
  kind := .pureK 3
  factor := RatQ.one
  eps := q 1 1000
  knots :=
    [q 1 1000, q 29 10000, q 43 5000, q 51 2000, q 149 2000, q 259 1250, q 32 100]

/-! ### Pure-Kernel (`rfl`) Verification Theorems -/

theorem frankl_2way_381_cert_valid : checkFranklBound cert2Way381 = true := rfl
theorem frankl_2way_3819_cert_valid : checkFranklBound cert2Way3819 = true := rfl
theorem frankl_3way_317_cert_valid : checkFranklBound cert3Way317 = true := rfl
theorem frankl_4way_275_cert_valid : checkFranklBound cert4Way275 = true := rfl
theorem frankl_mix23_cert_valid : checkFranklBound certMix23 = true := rfl

theorem invalid_frankl_bound_gt_half_rejected : checkFranklBound certInvalid051 = false := rfl
theorem invalid_frankl_2way_040_rejected : checkFranklBound certInvalid2Way040 = false := rfl
theorem invalid_frankl_2way_0382_rejected : checkFranklBound certInvalid2Way0382 = false := rfl
theorem invalid_frankl_3way_032_rejected : checkFranklBound certInvalid3Way032 = false := rfl

/-! ### End-to-End Certified Union-Closed Frequency Lower Bounds -/

theorem frankl_2way_381_from_cert (E : EntropyAxioms) {n : Nat} (F : UnionClosedFamily n) :
    ∃ i : Fin n, cert2Way381.theta < elemFreq F i :=
  frankl_bound_of_cert E cert2Way381 2 rfl (RatQ.le_refl 1) frankl_2way_381_cert_valid F

theorem frankl_2way_3819_from_cert (E : EntropyAxioms) {n : Nat} (F : UnionClosedFamily n) :
    ∃ i : Fin n, cert2Way3819.theta < elemFreq F i :=
  frankl_bound_of_cert E cert2Way3819 2 rfl (RatQ.le_refl 1) frankl_2way_3819_cert_valid F

theorem frankl_3way_317_from_cert (E : EntropyAxioms) {n : Nat} (F : UnionClosedFamily n) :
    ∃ i : Fin n, cert3Way317.theta < elemFreq F i :=
  frankl_bound_of_cert E cert3Way317 3 rfl (RatQ.le_refl 1) frankl_3way_317_cert_valid F

theorem frankl_4way_275_from_cert (E : EntropyAxioms) {n : Nat} (F : UnionClosedFamily n) :
    ∃ i : Fin n, cert4Way275.theta < elemFreq F i :=
  frankl_bound_of_cert E cert4Way275 4 rfl (RatQ.le_refl 1) frankl_4way_275_cert_valid F

theorem frankl_mix23_valid_bound : ValidCouplingBound certMix23 :=
  checkFranklBound_sound certMix23 frankl_mix23_cert_valid

end SunshotFrankl
