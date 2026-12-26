/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Filtered
public import TauCeti.RepresentationTheory.KLR.Polynomial.Grading
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.LinearAlgebra.Submodule.Pi.Coordinate

/-!
# The shifted filtration of coloured polynomial summands

Give each monomial its polynomial weight plus the shift of its colour sequence.
These integer sublevels give an increasing, exhaustive filtration, with zero steps below
the shift. For filtered parameters every adjacent polynomial crossing has filtered degree
`-dᵢ aᵢⱼ`, including the equal-colour crossing, whose degree is negative. Dots have
filtered degree `2dᵢ`. The family filtration bounds all colour summands by the same integer.

This is the filtered polynomial module used when comparing a quiver Hecke algebra with
its homogeneous degeneration. The statements hold over any commutative ring.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial

variable {I σ k : Type*} [LinearOrder I] [LinearOrder σ] [Fintype σ]
  (A : SymmetrizableDatum I)

omit [LinearOrder I] [LinearOrder σ] [Fintype σ] in
private theorem weight_two_mul_symmetrizer_eq_natCast (c : σ → I) (u : σ →₀ ℕ) :
    Finsupp.weight (fun t ↦ (2 * A.symmetrizer (c t) : ℤ)) u =
      (Finsupp.weight (fun t ↦ 2 * A.symmetrizer (c t)) u : ℤ) := by
  simpa [Function.comp_def] using
    Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) (fun t ↦ 2 * A.symmetrizer (c t)) u

section Polynomial

variable [CommSemiring k]

/-- Polynomials whose shifted monomial degrees are at most `d`. -/
def polynomialFiltration (c : σ → I) (d : ℤ) : Submodule k (MvPolynomial σ k) :=
  restrictSupport k {u | Finsupp.weight (fun t ↦ (2 * A.symmetrizer (c t) : ℤ)) u +
    polynomialShift A c ≤ d}

/-- Membership is the degree bound on every monomial in the support. -/
theorem mem_polynomialFiltration (c : σ → I) (d : ℤ) (f : MvPolynomial σ k) :
    f ∈ polynomialFiltration A c d ↔
      ∀ u ∈ f.support, Finsupp.weight (fun t ↦ (2 * A.symmetrizer (c t) : ℤ)) u +
        polynomialShift A c ≤ d :=
  mem_restrictSupport_iff k

/-- A monomial belongs to the filtration exactly when its coefficient vanishes or its
shifted degree is at most the bound. -/
@[simp]
theorem monomial_mem_polynomialFiltration_iff (c : σ → I) (d : ℤ) (u : σ →₀ ℕ) (r : k) :
    monomial u r ∈ polynomialFiltration A c d ↔
      r = 0 ∨ Finsupp.weight (fun t ↦ (2 * A.symmetrizer (c t) : ℤ)) u +
        polynomialShift A c ≤ d := by
  rw [polynomialFiltration, monomial_mem_restrictSupport, Set.mem_ofPred_eq, or_comm]

/-- Raising the integer degree enlarges the polynomial filtration. -/
theorem polynomialFiltration_mono (c : σ → I) : Monotone (polynomialFiltration (k := k) A c) :=
  fun _ _ h ↦ restrictSupport_mono k (fun _ hu ↦ hu.trans h)

/-- At a nonnegative weight above the shift, the filtration is the ordinary weight filtration. -/
@[simp]
theorem polynomialFiltration_shift_natCast (c : σ → I) (d : ℕ) :
    polynomialFiltration (k := k) A c (d + polynomialShift A c) =
      MvPolynomial.weightFiltration k (fun t ↦ 2 * A.symmetrizer (c t)) d := by
  ext f
  rw [mem_polynomialFiltration, MvPolynomial.mem_weightFiltration_iff]
  simp only [weight_two_mul_symmetrizer_eq_natCast, add_le_add_iff_right, Nat.cast_le]

/-- No polynomial monomial has shifted degree below the shift. -/
theorem polynomialFiltration_eq_bot_of_lt_shift (c : σ → I) {d : ℤ}
    (hd : d < polynomialShift A c) : polynomialFiltration (k := k) A c d = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  have h := (mem_polynomialFiltration A c d f).mp hf u hu
  have hn : 0 ≤ Finsupp.weight (fun t ↦ (2 * A.symmetrizer (c t) : ℤ)) u :=
    Finsupp.weight_nonneg (fun t ↦ by positivity) u
  omega

/-- Every polynomial belongs to some step of its shifted filtration. -/
theorem iSup_polynomialFiltration (c : σ → I) :
    ⨆ d, polynomialFiltration (k := k) A c d = ⊤ := by
  apply top_unique
  rw [← MvPolynomial.iSup_weightFiltration (R := k) (w := fun t ↦ 2 * A.symmetrizer (c t))]
  exact iSup_le fun d ↦ by
    rw [← polynomialFiltration_shift_natCast A c d]
    exact le_iSup _ _

/-- A homogeneous piece lies in the filtration step of the same degree. -/
theorem polynomialGrade_le_polynomialFiltration (c : σ → I) (d : ℤ) :
    polynomialGrade (k := k) A c d ≤ polynomialFiltration A c d := by
  intro f hf
  rw [mem_polynomialGrade] at hf
  rw [mem_polynomialFiltration]
  intro u hu
  have h := hf (mem_support_iff.mp hu)
  omega

/-- The filtration is obtained by summing the homogeneous pieces of degree at most `d`. -/
theorem polynomialFiltration_eq_iSup_polynomialGrade (c : σ → I) (d : ℤ) :
    polynomialFiltration (k := k) A c d = ⨆ e : {e : ℤ // e ≤ d}, polynomialGrade A c e := by
  classical
  apply le_antisymm
  · rw [polynomialFiltration, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    apply Submodule.mem_iSup_of_mem ⟨_, hu⟩
    rw [mem_polynomialGrade, add_sub_cancel_right]
    exact isWeightedHomogeneous_monomial _ _ _ rfl
  · exact iSup_le fun e ↦ (polynomialGrade_le_polynomialFiltration A c e).trans
      (polynomialFiltration_mono A c e.property)

/-- A polynomial of filtered degree at most `d` has no homogeneous component above `d`. -/
theorem coe_decompose_polynomialGrade_eq_zero_of_mem_polynomialFiltration
    (c : σ → I) {d e : ℤ} {f : MvPolynomial σ k}
    (hf : f ∈ polynomialFiltration A c d) (hde : d < e) :
    (DirectSum.decompose (polynomialGrade A c) f e : MvPolynomial σ k) = 0 := by
  rw [coe_decompose_polynomialGrade]
  apply weightedHomogeneousComponent_eq_zero'
  intro u hu
  have := (mem_polynomialFiltration A c d f).mp hf u hu
  omega

/-- A dot raises the filtered degree by twice the symmetrizer of its colour. -/
theorem X_mul_mem_polynomialFiltration (c : σ → I) (a : σ) {d : ℤ}
    {f : MvPolynomial σ k} (hf : f ∈ polynomialFiltration A c d) :
    X a * f ∈ polynomialFiltration A c (d + 2 * A.symmetrizer (c a)) := by
  rw [polynomialFiltration_eq_iSup_polynomialGrade] at hf
  have hle : (⨆ e : {e : ℤ // e ≤ d}, polynomialGrade (k := k) A c e) ≤
      (polynomialFiltration A c (d + 2 * A.symmetrizer (c a))).comap
        (LinearMap.mulLeft k (X a)) := by
    refine iSup_le fun e f hf ↦ ?_
    have he : (e : ℤ) + 2 * A.symmetrizer (c a) ≤ d + 2 * A.symmetrizer (c a) := by
      omega
    exact polynomialFiltration_mono A c he
      (polynomialGrade_le_polynomialFiltration A c _ (X_mul_mem_polynomialGrade A c a hf))
  exact hle hf

/-- Polynomial families bounded by the same shifted degree in every colour summand. -/
def polynomialFamilyFiltration (d : ℤ) :
    Submodule k ((σ → I) → MvPolynomial σ k) :=
  Submodule.pi Set.univ fun c ↦ polynomialFiltration A c d

/-- The family filtration is the product of the shifted summand filtrations. -/
theorem polynomialFamilyFiltration_def (d : ℤ) :
    polynomialFamilyFiltration (σ := σ) (k := k) A d =
      Submodule.pi Set.univ (fun c ↦ polynomialFiltration A c d) := (rfl)

/-- A polynomial family is filtered precisely when every summand is filtered. -/
@[simp]
theorem mem_polynomialFamilyFiltration {d : ℤ}
    {f : (σ → I) → MvPolynomial σ k} :
    f ∈ polynomialFamilyFiltration A d ↔ ∀ c, f c ∈ polynomialFiltration A c d := by
  simp [polynomialFamilyFiltration, Submodule.mem_pi]

/-- A family supported in one colour sequence is filtered exactly when its polynomial is. -/
@[simp high]
theorem single_mem_polynomialFamilyFiltration_iff (c : σ → I) (p : MvPolynomial σ k) (d : ℤ) :
    Pi.single c p ∈ polynomialFamilyFiltration A d ↔ p ∈ polynomialFiltration A c d := by
  classical
  rw [polynomialFamilyFiltration_def]
  exact SetLike.ext_iff.mp (Submodule.comap_single_pi
    (fun j ↦ polynomialFiltration (k := k) A j d) (Set.mem_univ c)) p

/-- The filtration of polynomial families is increasing. -/
theorem polynomialFamilyFiltration_mono :
    Monotone (polynomialFamilyFiltration (σ := σ) (k := k) A) := by
  intro d e h
  rw [polynomialFamilyFiltration_def, polynomialFamilyFiltration_def]
  exact Submodule.pi_mono fun c _ ↦ polynomialFiltration_mono A c h

end Polynomial

section Remainder

variable [CommRing k]

/-- Subtracting the degree-`d` component from a polynomial of filtered degree at most `d`
leaves a polynomial of filtered degree at most `d - 1`. -/
theorem sub_decompose_mem_polynomialFiltration (c : σ → I) {d : ℤ}
    {f : MvPolynomial σ k} (hf : f ∈ polynomialFiltration A c d) :
    f - (DirectSum.decompose (polynomialGrade A c) f d : MvPolynomial σ k) ∈
      polynomialFiltration A c (d - 1) := by
  rw [coe_decompose_polynomialGrade, mem_polynomialFiltration]
  intro u hu
  have h := weight_sub_weightedHomogeneousComponent_lt
    (fun t ↦ (2 * A.symmetrizer (c t) : ℤ))
    (fun v hv ↦ by
      have := (mem_polynomialFiltration A c d f).mp hf v hv
      omega) hu
  omega

end Remainder

namespace Parameters

variable [CommRing k] {A} {P : Parameters A k}

private theorem polynomialCrossing_monomial_mem (hP : P.IsFiltered)
    (c : σ → I) {a b : σ} (hab : a ⋖ b) (u : σ →₀ ℕ) :
    polynomialCrossing P.crossingFactor (c a) (c b) hab.ne (monomial u 1) ∈
      polynomialFiltration A (c ∘ Equiv.swap a b)
        ((Finsupp.weight (fun t ↦ 2 * A.symmetrizer (c t)) u : ℤ) +
          polynomialShift A c - (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b)) := by
  let m := Finsupp.weight (fun t ↦ 2 * A.symmetrizer (c t)) u
  have hf : monomial u (1 : k) ∈ polynomialGrade A c (m + polynomialShift A c) := by
    rw [mem_polynomialGrade]
    apply isWeightedHomogeneous_monomial
    simpa only [add_sub_cancel_right] using weight_two_mul_symmetrizer_eq_natCast A c u
  by_cases hc : c a = c b
  · have h := P.isHomogeneous_homogeneousPart.polynomialCrossing_mem_polynomialGrade c hab hf
    rw [hc, polynomialCrossing_self] at h ⊢
    exact polynomialGrade_le_polynomialFiltration A _ _ h
  · have hf' : monomial u (1 : k) ∈ polynomialFiltration A c (m + polynomialShift A c) := by
      simp only [monomial_mem_polynomialFiltration_iff, weight_two_mul_symmetrizer_eq_natCast,
        m, le_refl, or_true]
    rw [polynomialFiltration_shift_natCast] at hf'
    have h := hP.polynomialCrossing_mem_weightFiltration_of_ne c hab.ne hc hf'
    rw [← polynomialFiltration_shift_natCast A] at h
    have hs := polynomialShift_comp_swap A c hab
    convert h using 1
    congr 1
    dsimp only [m]
    rcases lt_or_gt_of_ne hc with hij | hji
    · simp only [ite_eq_left hij, ite_eq_right (not_lt_of_gt hij)] at hs ⊢
      rw [hs]
      push_cast
      rw [natCast_edgeDegree A hc]
      ring
    · simp only [ite_eq_left hji, ite_eq_right (not_lt_of_gt hji)] at hs ⊢
      rw [hs]
      simp only [Nat.zero_add, neg_mul]
      rw [← A.symmetrizes (c a) (c b)]
      ring

/-- For filtered parameters, every adjacent crossing has the prescribed integer filtered
degree, including minus a divided difference when the colours coincide. -/
theorem IsFiltered.polynomialCrossing_mem_polynomialFiltration (hP : P.IsFiltered)
    (c : σ → I) {a b : σ} (hab : a ⋖ b) {d : ℤ} {f : MvPolynomial σ k}
    (hf : f ∈ polynomialFiltration A c d) :
    polynomialCrossing P.crossingFactor (c a) (c b) hab.ne f ∈
      polynomialFiltration A (c ∘ Equiv.swap a b)
        (d - (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b)) := by
  classical
  rw [polynomialFiltration, restrictSupport_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, hu, rfl⟩ := hf
    apply polynomialFiltration_mono A _ _ (polynomialCrossing_monomial_mem hP c hab u)
    simp only [Set.mem_ofPred_eq, weight_two_mul_symmetrizer_eq_natCast] at hu
    omega
  | zero => simp
  | add f g _ _ hf hg => simpa only [map_add] using add_mem hf hg
  | smul r f _ hf => simpa only [map_smul] using Submodule.smul_mem _ r hf

end Parameters

end TauCeti.KLR
