/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Trace.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.RingTheory.Trace.Idempotent

/-!
# The signature of the trace form of a finite-dimensional real algebra

Let `A` be a finite-dimensional commutative `ℝ`-algebra. Its residue fields `A ⧸ 𝔪` at the maximal
ideals are finite extensions of `ℝ`, so each is `ℝ` or `ℂ`; write `r₁` and `r₂` for the numbers of
maximal ideals of each kind. This file proves that the trace form `(α, β) ↦ Tr_{A/ℝ} (α β)` has
positive index of inertia `r₁ + r₂` and negative index `r₂`.

For the polynomial algebra `A = ℝ[x] ⧸ I` of a zero-dimensional ideal this computes the signature
of the trace form from the points of `I`: the real points are the maximal ideals with residue field
`ℝ`, and the pairs of complex-conjugate non-real points are those with residue field `ℂ`.

## Main results

* `TauCeti.sigPos_sigNeg_traceForm`: the trace form has positive index `r₁ + r₂` and negative
  index `r₂`.

## Implementation notes

The proof avoids the structure of the local factors of `A`. The trace of a nilpotent element
vanishes, so the kernel of the surjection `A → ∏ 𝔪, A ⧸ 𝔪`, the nilradical, lies in the radical
of the trace form; this bounds the sum of the two indices by `∑ 𝔪, dim (A ⧸ 𝔪) = r₁ + 2 r₂`.
Lifting the idempotents `e_𝔪` of the product to `A` gives `r₁ + r₂` pairwise orthogonal vectors of
positive trace (an idempotent `e ≠ 0` has trace `dim (e A) > 0`). Lifting, for each residue field
`ℂ`, an element `i` with `i² = -1` placed in that factor gives `r₂` pairwise orthogonal vectors
`w` with `Tr (w²) = -Tr (e_𝔪) < 0`.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 5.1, after
  Scheja and Storch.
-/

public section

open Module QuadraticMap

namespace TauCeti

variable (A : Type*) [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A]

/-- The map from `A` to the product of its residue fields at the maximal ideals. -/
private noncomputable abbrev residueMap :
    A →ₐ[ℝ] ∀ 𝔪 : MaximalSpectrum A, A ⧸ 𝔪.asIdeal :=
  AlgHom.pi fun 𝔪 ↦ Ideal.Quotient.mkₐ ℝ 𝔪.asIdeal

variable {A}

omit [Module.Finite ℝ A] in
/-- The map to the residue fields factors through Mathlib's isomorphism
`IsArtinianRing.quotNilradicalEquivPi` between `A ⧸ nilradical A` and the product of the residue
fields. -/
private theorem residueMap_eq_quotNilradicalEquivPi [IsArtinianRing A] (x : A) :
    residueMap A x = IsArtinianRing.quotNilradicalEquivPi A (Ideal.Quotient.mk _ x) := by
  ext 𝔪
  rw [IsArtinianRing.quotNilradicalEquivPi_apply, AlgHom.pi_apply, Ideal.Quotient.mkₐ_eq_mk]
  simp only [Ideal.quotientEquivAlgOfEq_mk]
  exact (Ideal.quotientInfRingEquivPiQuotient_mk_apply _ x 𝔪).symm

private theorem residueMap_surjective : Function.Surjective (residueMap A) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  intro y
  obtain ⟨x, rfl⟩ := ((IsArtinianRing.quotNilradicalEquivPi A).surjective.comp
    Ideal.Quotient.mk_surjective) y
  exact ⟨x, residueMap_eq_quotNilradicalEquivPi x⟩

/-- An element of `A` vanishing in every residue field is nilpotent. -/
private theorem isNilpotent_of_residueMap_eq_zero {x : A} (hx : residueMap A x = 0) :
    IsNilpotent x := by
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem]
  refine (IsArtinianRing.quotNilradicalEquivPi A).injective ?_
  rw [← residueMap_eq_quotNilradicalEquivPi, hx, map_zero]

/-- The trace of an element of `A` vanishing in every residue field is zero. -/
private theorem trace_eq_zero_of_residueMap_eq_zero {x : A} (hx : residueMap A x = 0) :
    Algebra.trace ℝ A x = 0 :=
  (Algebra.isNilpotent_trace_of_isNilpotent (isNilpotent_of_residueMap_eq_zero hx)).eq_zero

private theorem polar_traceForm_eq_zero {x y : A} (h : residueMap A (x * y) = 0) :
    polar (Algebra.traceForm ℝ A).toQuadraticMap x y = 0 := by
  rw [LinearMap.BilinMap.polar_toQuadraticMap, Algebra.traceForm_apply, Algebra.traceForm_apply,
    mul_comm y x, trace_eq_zero_of_residueMap_eq_zero h, add_zero]

/-- A residue field of `A` is `ℝ` or `ℂ`: it has dimension `1` or `2`, and in dimension `2` it
contains a square root of `-1`. -/
private theorem finrank_residueField (𝔪 : MaximalSpectrum A) :
    finrank ℝ (A ⧸ 𝔪.asIdeal) = 1 ∨
      finrank ℝ (A ⧸ 𝔪.asIdeal) = 2 ∧ ∃ u : A ⧸ 𝔪.asIdeal, u * u = -1 := by
  let : Field (A ⧸ 𝔪.asIdeal) := Ideal.Quotient.field 𝔪.asIdeal
  rcases Real.nonempty_algEquiv_or (A ⧸ 𝔪.asIdeal) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Or.inl (e.toLinearEquiv.finrank_eq.trans (finrank_self ℝ))
  · refine Or.inr ⟨e.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex,
      e.symm Complex.I, ?_⟩
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

/-- The kernel of the map to the residue fields lies in the radical of the trace form, so the sum
of the two indices of the trace form is at most the sum of the dimensions of the residue fields. -/
private theorem sigPos_add_sigNeg_traceForm_le [Fintype (MaximalSpectrum A)] :
    sigPos (Algebra.traceForm ℝ A).toQuadraticMap + sigNeg (Algebra.traceForm ℝ A).toQuadraticMap ≤
      ∑ 𝔪 : MaximalSpectrum A, finrank ℝ (A ⧸ 𝔪.asIdeal) := by
  set Q := (Algebra.traceForm ℝ A).toQuadraticMap
  set f := (residueMap A).toLinearMap
  have hker : LinearMap.ker f ≤ Q.radical := fun x hx ↦ by
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hx
    refine ⟨?_, LinearMap.ext fun y ↦ ?_⟩
    · rw [LinearMap.BilinMap.toQuadraticMap_apply, Algebra.traceForm_apply]
      exact trace_eq_zero_of_residueMap_eq_zero (by simp [hx])
    · rw [polarBilin_apply_apply, LinearMap.zero_apply]
      exact polar_traceForm_eq_zero (by simp [hx])
  have hrange : finrank ℝ (LinearMap.range f) = ∑ 𝔪 : MaximalSpectrum A,
      finrank ℝ (A ⧸ 𝔪.asIdeal) := by
    rw [LinearMap.range_eq_top.mpr residueMap_surjective, finrank_top, finrank_pi_fintype]
  have := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have := LinearMap.finrank_range_add_finrank_ker f
  have := Submodule.finrank_mono hker
  omega

/-- The idempotents `Pi.single 𝔪 1` of the product of the residue fields lift to orthogonal
idempotents of `A`, since the kernel of the map to the product consists of nilpotent elements. -/
private theorem exists_idempotents [DecidableEq (MaximalSpectrum A)] :
    ∃ e : MaximalSpectrum A → A, OrthogonalIdempotents e ∧
      ∀ 𝔪, residueMap A (e 𝔪) = Pi.single 𝔪 1 := by
  have : Finite (MaximalSpectrum A) := by
    have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
    infer_instance
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  obtain ⟨e, he, hf⟩ := OrthogonalIdempotents.lift_of_isNilpotent_ker
    (residueMap A : A →+* ∀ 𝔪 : MaximalSpectrum A, A ⧸ 𝔪.asIdeal)
    (fun _ hx ↦ isNilpotent_of_residueMap_eq_zero hx)
    (CompleteOrthogonalIdempotents.single _).toOrthogonalIdempotents
    (fun _ ↦ residueMap_surjective _)
  exact ⟨e, he, fun 𝔪 ↦ congr_fun hf 𝔪⟩

omit [Algebra ℝ A] [Module.Finite ℝ A] in
private theorem pi_single_one_ne_zero [DecidableEq (MaximalSpectrum A)] (𝔪 : MaximalSpectrum A) :
    (Pi.single 𝔪 1 : ∀ 𝔫 : MaximalSpectrum A, A ⧸ 𝔫.asIdeal) ≠ 0 := by
  have : Nontrivial (A ⧸ 𝔪.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr 𝔪.isMaximal.ne_top
  simp

/-- There are at least as many positive squares in the trace form as maximal ideals. -/
private theorem card_le_sigPos_traceForm [Fintype (MaximalSpectrum A)] :
    Fintype.card (MaximalSpectrum A) ≤ sigPos (Algebra.traceForm ℝ A).toQuadraticMap := by
  classical
  obtain ⟨e, he, hres⟩ := exists_idempotents (A := A)
  refine QuadraticForm.card_le_sigPos_of_isOrthoᵢ (v := e) (fun 𝔪 𝔫 h ↦ ?_) fun 𝔪 ↦ ?_
  · rw [Function.onFun_apply, polarBilin_apply_apply]
    exact polar_traceForm_eq_zero (by simp [he.ortho h])
  · rw [LinearMap.BilinMap.toQuadraticMap_apply, Algebra.traceForm_apply, (he.idem 𝔪).eq]
    refine (he.idem 𝔪).trace_pos fun h0 ↦ pi_single_one_ne_zero 𝔪 ?_
    rw [← hres, h0, map_zero]

/-- There are at least as many negative squares in the trace form as maximal ideals with residue
field of dimension `2`. -/
private theorem card_le_sigNeg_traceForm [Fintype (MaximalSpectrum A)] :
    Fintype.card {𝔪 : MaximalSpectrum A // finrank ℝ (A ⧸ 𝔪.asIdeal) = 2} ≤
      sigNeg (Algebra.traceForm ℝ A).toQuadraticMap := by
  classical
  obtain ⟨e, he, hres⟩ := exists_idempotents (A := A)
  -- In a residue field of dimension `2`, choose `u` with `u² = -1`, and lift it to `A`.
  have hu (𝔪 : {𝔪 : MaximalSpectrum A // finrank ℝ (A ⧸ 𝔪.asIdeal) = 2}) :
      ∃ u : A ⧸ 𝔪.val.asIdeal, u * u = -1 := by
    rcases finrank_residueField 𝔪.val with h | h
    · cases 𝔪.property.symm.trans h
    · exact h.2
  choose u hu using hu
  choose w hw using fun 𝔪 ↦ residueMap_surjective (Pi.single 𝔪.val (u 𝔪))
  refine QuadraticForm.card_le_sigNeg_of_isOrthoᵢ (v := w) (fun 𝔪 𝔫 h ↦ ?_) fun 𝔪 ↦ ?_
  · rw [Function.onFun_apply, polarBilin_apply_apply]
    refine polar_traceForm_eq_zero ?_
    rw [map_mul, hw, hw, ← Pi.single_mul_left, Pi.single_eq_of_ne (Subtype.coe_ne_coe.mpr h),
      mul_zero, Pi.single_zero]
  · -- `w² + e` vanishes in every residue field, so the trace of `w²` is minus that of `e`.
    have hsq : residueMap A (w 𝔪 * w 𝔪 + e 𝔪) = 0 := by
      rw [map_add, map_mul, hw, hres, ← Pi.single_mul, hu, ← Pi.single_add, neg_add_cancel,
        Pi.single_zero]
    have htr := trace_eq_zero_of_residueMap_eq_zero hsq
    rw [map_add] at htr
    rw [LinearMap.BilinMap.toQuadraticMap_apply, Algebra.traceForm_apply, eq_neg_of_add_eq_zero_left
      htr, neg_neg_iff_pos]
    refine (he.idem 𝔪).trace_pos fun h0 ↦ pi_single_one_ne_zero 𝔪.val ?_
    rw [← hres, h0, map_zero]

variable (A)

/-- The positive and negative indices of the trace form of a finite-dimensional commutative real
algebra `A`: the trace form has `r₁ + r₂` positive and `r₂` negative squares, where `r₁` and `r₂`
are the numbers of maximal ideals `𝔪` of `A` whose residue field `A ⧸ 𝔪` has dimension `1` and `2`
over `ℝ` (the residue field is `ℝ` or `ℂ`). -/
theorem sigPos_sigNeg_traceForm :
    sigPos (Algebra.traceForm ℝ A).toQuadraticMap =
        Nat.card {𝔪 : MaximalSpectrum A // finrank ℝ (A ⧸ 𝔪.asIdeal) = 1} +
          Nat.card {𝔪 : MaximalSpectrum A // finrank ℝ (A ⧸ 𝔪.asIdeal) = 2} ∧
      sigNeg (Algebra.traceForm ℝ A).toQuadraticMap =
        Nat.card {𝔪 : MaximalSpectrum A // finrank ℝ (A ⧸ 𝔪.asIdeal) = 2} := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  have hd (𝔪 : MaximalSpectrum A) :
      finrank ℝ (A ⧸ 𝔪.asIdeal) = 1 ∨ finrank ℝ (A ⧸ 𝔪.asIdeal) = 2 :=
    (finrank_residueField 𝔪).imp_right And.left
  -- Count the maximal ideals, and the total dimension of the residue fields, by `r₁` and `r₂`.
  have hfilter : Finset.univ.filter (fun 𝔪 : MaximalSpectrum A ↦ ¬finrank ℝ (A ⧸ 𝔪.asIdeal) = 1) =
      Finset.univ.filter (fun 𝔪 : MaximalSpectrum A ↦ finrank ℝ (A ⧸ 𝔪.asIdeal) = 2) :=
    Finset.filter_congr fun 𝔪 _ ↦ by have := hd 𝔪; omega
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun 𝔪 : MaximalSpectrum A ↦ finrank ℝ (A ⧸ 𝔪.asIdeal) = 1)
  have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun 𝔪 : MaximalSpectrum A ↦ finrank ℝ (A ⧸ 𝔪.asIdeal) = 1)
    (fun 𝔪 ↦ finrank ℝ (A ⧸ 𝔪.asIdeal))
  rw [Finset.sum_congr rfl fun 𝔪 h𝔪 ↦ (Finset.mem_filter.mp h𝔪).2,
    Finset.sum_congr rfl fun 𝔪 h𝔪 ↦ (hd 𝔪).resolve_left (Finset.mem_filter.mp h𝔪).2,
    hfilter] at hsum
  rw [hfilter] at hcard
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum hcard
  have hle := sigPos_add_sigNeg_traceForm_le (A := A)
  have hpos := card_le_sigPos_traceForm (A := A)
  have hneg := card_le_sigNeg_traceForm (A := A)
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hneg ⊢
  omega

end TauCeti
