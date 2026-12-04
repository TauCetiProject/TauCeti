/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Distinguished
public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.Perfectoid.Integral.PowerTorsion
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
public import TauCeti.RingTheory.Prismatic.Prism
public import TauCeti.RingTheory.WittVector.Primitive.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.WittVector.Complete

/-!
# The perfect prism `(A_inf(A), ker θ)` of an integral perfectoid ring

For a perfect ring `k` of characteristic `p`, the `δ`-structure on `W(k)` whose Frobenius lift is
the Witt vector Frobenius (`TauCeti.instDeltaRingWittVector`) has `(δ x)₀ = x₁`
(`TauCeti.coeff_zero_delta_wittVector`), so an element of `W(k)` is distinguished as an element of
a `δ`-ring (`δ x` a unit) exactly when its first Witt coordinate is a unit
(`TauCeti.DeltaRing.isDistinguished_iff_isDistinguished_wittVector`), the notion
`WittVector.IsDistinguished` used for Fontaine's map.

For an integral perfectoid ring `A` in which `p` is not a unit, with tilt `A♭`, the pair
`(A_inf(A), ker θ) = (W(A♭), ker θ)` is a prism (Bhatt and Scholze, Theorem 3.10 and
Lemma 4.8; `TauCeti.Prism.ainf`), perfect since `W(A♭)` is a perfect `δ`-ring
(`TauCeti.isPerfect_wittVector`). The prism conditions come from a distinguished generator `ξ` of
`ker θ`
(`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span`):

* `ξ` is a nonzerodivisor, so `ker θ = (ξ)` is invertible;
* `ξ` is distinguished, so `p ∈ (ξ, φ ξ)`;
* `A♭` is `ξ₀`-adically complete, so `W(A♭)` is `(p, [ξ₀])`-adically complete, and both `p` and
  `ξ` lie in `(p, [ξ₀])`: `W(A♭)` is derived `(p, ξ)`-complete.

The prism is orientable, and bounded: `W(A♭) ⧸ ker θ ≃ A` and the `p`-power torsion of `A` is
killed by `p`
(`TauCeti.Perfectoid.IsIntegralPerfectoid.natCast_mul_eq_zero_of_natCast_pow_mul_eq_zero`).

## Main definitions

* `TauCeti.Prism.ainf`: the prism `(A_inf(A), ker θ)`.

## Main results

* `TauCeti.coeff_zero_delta_wittVector`: `(δ x)₀ = x₁` in `W(k)` (in
  `TauCeti.RingTheory.DeltaRing.WittVector`).
* `TauCeti.DeltaRing.isDistinguished_iff_isDistinguished_wittVector`: the two notions of
  distinguished Witt vectors agree.
* `TauCeti.Prism.ainf_ideal`, `TauCeti.Prism.isOrientable_ainf`, `TauCeti.Prism.isBounded_ainf`:
  the ideal is `ker θ`, and the prism is orientable and bounded.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Theorem 3.10 and Lemma 4.8.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Remark 3.11.
-/

public section

noncomputable section

namespace TauCeti

open DeltaRing

section WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- **The two notions of distinguished Witt vectors agree.** For a perfect ring `k` of
characteristic `p`, `x ∈ W(k)` has `δ x` a unit exactly when its first Witt coordinate is a unit,
since `(δ x)₀ = x₁` and a Witt vector is a unit exactly when its zeroth coordinate is. -/
theorem DeltaRing.isDistinguished_iff_isDistinguished_wittVector (x : WittVector p k) :
    IsDistinguished p x ↔ x.IsDistinguished := by
  rw [isDistinguished_iff, WittVector.isUnit_iff_isUnit_coeff_zero, coeff_zero_delta_wittVector,
    WittVector.isDistinguished_iff]

end WittVector

namespace Prism

open Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Perfectoid.IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

variable (p A) in
/-- **The perfect prism `(A_inf(A), ker θ)`** of an integral perfectoid ring `A` in which `p` is
not a unit: `A_inf(A) = W(A♭)` with Fontaine's map `θ : W(A♭) → A` (Bhatt and Scholze,
Theorem 3.10 and Lemma 4.8). -/
def ainf : Prism p (WittVector p (PreTilt A p)) where
  ideal := RingHom.ker (WittVector.fontaineTheta A p)
  invertible := by
    obtain ⟨g, -, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
    rw [hg]
    exact Module.Invertible.congr (LinearEquiv.toSpanSingletonOfInjective g
      (isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span
        hg)).right)
  isDerivedComplete := by
    obtain ⟨g, -, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
    have := isAdicComplete_span_coeff_zero hg
    refine (IsDerivedComplete.of_isAdicComplete (I := Ideal.span
      {(p : WittVector p (PreTilt A p)), WittVector.teichmuller p (g.coeff 0)})).of_le ?_
    rw [hg, sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    exact ⟨Ideal.subset_span (Set.mem_insert _ _),
      WittVector.mem_span_p_teichmuller_iff.mpr dvd_rfl⟩
  natCast_mem_sup := by
    obtain ⟨g, hd, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
    rw [hg, Ideal.map_span, Set.image_singleton, ← Ideal.span_insert]
    exact ((isDistinguished_iff_isDistinguished_wittVector g).mpr hd).natCast_mem_span_frobenius

/-- The ideal of the prism `(A_inf(A), ker θ)` is `ker θ`. -/
@[simp]
theorem ainf_ideal : (ainf p A).ideal = RingHom.ker (WittVector.fontaineTheta A p) :=
  (rfl)

/-- The prism `(A_inf(A), ker θ)` is orientable: `ker θ` is principal. -/
theorem isOrientable_ainf : (ainf p A).IsOrientable := by
  rw [isOrientable_iff, ainf_ideal]
  exact isPrincipal_ker_fontaineTheta

/-- **The prism `(A_inf(A), ker θ)` is bounded**: `W(A♭) ⧸ ker θ ≃ A`, whose `p`-power torsion
is killed by `p`. -/
theorem isBounded_ainf : (ainf p A).IsBounded := by
  refine (isBounded_iff _).2 ⟨1, fun x ⟨m, hm⟩ ↦ ?_⟩
  let e : WittVector p (PreTilt A p) ⧸ (ainf p A).ideal ≃+* A :=
    RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta (p := p) (A := A))
  apply e.injective
  have h := congrArg e hm
  rw [map_mul, map_pow, map_natCast, map_zero] at h
  rw [map_mul, pow_one, map_natCast, map_zero]
  exact natCast_mul_eq_zero_of_natCast_pow_mul_eq_zero h

end Prism

end TauCeti
