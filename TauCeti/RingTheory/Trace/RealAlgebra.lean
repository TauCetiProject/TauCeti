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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Trace.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Twisted trace forms of finite-dimensional real algebras

Let `A` be a finite-dimensional commutative `ℝ`-algebra and `h ∈ A`. The trace form of `A`
twisted by `h` is the symmetric bilinear form `(x, y) ↦ Tr_{A/ℝ} (x h y)`, whose quadratic form
is `x ↦ Tr_{A/ℝ} (x² h)`. This file computes its indices of inertia from the residues of `h` at
the maximal ideals of `A`, and its signature from the values of `h` under the `ℝ`-algebra maps
`A → ℝ`. For the quotient `A = ℝ[x] ⧸ I` by a zero-dimensional ideal, these maps are the real
points of `I`, so the signature counts the real points at which `h` is positive minus those at
which it is negative.

## Main results

* `TauCeti.sigPos_sigNeg_traceForm_compl₂_lmul`: the positive index of the trace form twisted by
  `h` is the number of maximal ideals `𝔪` at which the residue of `h` is a nonzero square in
  `A ⧸ 𝔪`, and its negative index the number at which the residue of `-h` is.
* `TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul`: its signature is the number of `ℝ`-algebra
  maps `φ : A → ℝ` with `φ h > 0` minus the number with `φ h < 0`.

## Implementation notes

The residue fields `A ⧸ 𝔪` are finite extensions of `ℝ`, so each is `ℝ` or `ℂ`. Where `h ∉ 𝔪`,
the residue `c` of `h` is a nonzero square exactly when `c > 0` in the first case and always in
the second, so the dimension of `A ⧸ 𝔪` is the number of the signs `±1` for which `±c` is a
square.

The proof squeezes the two indices between two bounds. Every element `x` lying in each maximal
ideal not containing `h` lies in the radical of the form, since `x h y` then lies in every maximal
ideal of the Artinian ring `A`, hence is nilpotent and has trace zero. The map from `A` to the
product of the residue fields at the maximal ideals not containing `h` is onto by the Chinese
remainder theorem, so the sum of the two indices is at most the sum of the dimensions of those
residue fields. Conversely, if `h` is congruent to `r²` modulo `𝔪` with `r ∉ 𝔪`, an element `u`
of `A` that is an inverse of `r` modulo `𝔪` and lies in every other maximal ideal has `u² h`
congruent to the lift `e` of the idempotent of `𝔪` in the product of the residue fields, so
`Tr (u² h) = Tr e > 0`; these elements, one for each such `𝔪`, are pairwise orthogonal. The
negative index is the positive index of the form twisted by `-h`.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 5.3.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Theorem 2.8.
-/

public section

open Module QuadraticMap

namespace TauCeti

variable {A : Type*} [CommRing A] [Algebra ℝ A]

omit [Algebra ℝ A] in
/-- Elements prescribed modulo finitely many distinct maximal ideals have a common lift: the
Chinese remainder theorem for maximal ideals. -/
private theorem exists_forall_mk_eq {ι : Type*} [Finite ι] {𝔪 : ι → MaximalSpectrum A}
    (h𝔪 : Function.Injective 𝔪) (y : ∀ i, A ⧸ (𝔪 i).asIdeal) :
    ∃ x : A, ∀ i, Ideal.Quotient.mk (𝔪 i).asIdeal x = y i := by
  obtain ⟨x, hx⟩ := Ideal.quotientInfToPiQuotient_surj
    (I := fun i ↦ (𝔪 i).asIdeal) (fun i j hij ↦ MaximalSpectrum.isCoprime_of_ne (h𝔪.ne hij)) y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨x, fun i ↦ congr_fun hx i⟩

/-- The quadratic form of the trace form twisted by `h` is `x ↦ Tr (x h x)`. -/
private theorem traceForm_compl₂_lmul_toQuadraticMap_apply (h x : A) :
    LinearMap.BilinMap.toQuadraticMap ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h)) x =
      Algebra.trace ℝ A (x * (h * x)) := by
  simp [Algebra.traceForm_apply]

/-- The polar form of the quadratic form of the trace form twisted by `h`. -/
private theorem polar_traceForm_compl₂_lmul_toQuadraticMap (h x y : A) :
    polar (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h))) x y =
      Algebra.trace ℝ A (x * (h * y)) + Algebra.trace ℝ A (y * (h * x)) := by
  simp [LinearMap.BilinMap.polar_toQuadraticMap, Algebra.traceForm_apply]

variable [Module.Finite ℝ A]

/-- An element of `A` lying in every maximal ideal is nilpotent, so its trace vanishes. -/
private theorem trace_eq_zero_of_forall_mem {x : A}
    (hx : ∀ 𝔪 : MaximalSpectrum A, x ∈ 𝔪.asIdeal) : Algebra.trace ℝ A x = 0 := by
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  have hx' : x ∈ nilradical A := by
    rw [IsArtinianRing.nilradical_eq_iInf]
    exact Ideal.mem_iInf.2 hx
  exact (Algebra.isNilpotent_trace_of_isNilpotent hx').eq_zero

/-- An element of `A` that is `1` modulo the maximal ideal `𝔪` and lies in every other maximal
ideal has positive trace: it differs by a nilpotent element from a nonzero idempotent, whose trace
is the dimension of its image. -/
private theorem trace_pos_of_mk_eq_one {𝔪 : MaximalSpectrum A} {y : A}
    (hy : Ideal.Quotient.mk 𝔪.asIdeal y = 1) (hy' : ∀ 𝔫, 𝔫 ≠ 𝔪 → y ∈ 𝔫.asIdeal) :
    0 < Algebra.trace ℝ A y := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  let f : A →+* ∀ 𝔫 : MaximalSpectrum A, A ⧸ 𝔫.asIdeal := RingHom.pi fun 𝔫 ↦ Ideal.Quotient.mk _
  have hfy : f y = Pi.single 𝔪 1 := by
    ext 𝔫
    rcases eq_or_ne 𝔫 𝔪 with rfl | h𝔫
    · simpa [f] using hy
    · simp only [f, RingHom.pi_apply, Pi.single_eq_of_ne h𝔫]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hy' 𝔫 h𝔫)
  have hker (x : A) (hx : x ∈ RingHom.ker f) (𝔫 : MaximalSpectrum A) : x ∈ 𝔫.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.1 (congr_fun hx 𝔫)
  obtain ⟨e, he, hfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f
    (fun x hx ↦ by
      rw [← mem_nilradical, IsArtinianRing.nilradical_eq_iInf]
      exact Ideal.mem_iInf.2 (hker x hx))
    (f y) ⟨y, rfl⟩ (by rw [hfy, IsIdempotentElem, ← Pi.single_mul, one_mul])
  -- `y - e` lies in every maximal ideal, so `y` and `e` have the same trace.
  have hye : Algebra.trace ℝ A y = Algebra.trace ℝ A e := by
    rw [← sub_eq_zero, ← map_sub]
    exact trace_eq_zero_of_forall_mem (hker _ (by rw [RingHom.mem_ker, map_sub, hfe, sub_self]))
  have he0 : e ≠ 0 := by
    have : Nontrivial (A ⧸ 𝔪.asIdeal) := Ideal.Quotient.nontrivial_iff.2 𝔪.isMaximal.ne_top
    rintro rfl
    simpa [hfy] using congr_fun hfe 𝔪
  -- The trace of the idempotent `e` is the dimension of the image of multiplication by `e`.
  have hlmul : IsIdempotentElem (Algebra.lmul ℝ A e) := he.map _
  have hnonneg : 0 ≤ Algebra.trace ℝ A e := by
    rw [Algebra.trace_apply, (LinearMap.IsIdempotentElem.isProj_range _ hlmul).trace]
    exact Nat.cast_nonneg _
  refine hye ▸ hnonneg.lt_of_ne fun h0 ↦ he0 ?_
  have h0' := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hlmul).1
    (by rw [← Algebra.trace_apply, h0])
  simpa using congr($h0' 1)

/-- The positive index of the trace form twisted by `h` is at least the number of maximal ideals
at which the residue of `h` is a nonzero square. -/
private theorem card_le_sigPos_traceForm_compl₂_lmul (h : A) :
    Nat.card {𝔪 : MaximalSpectrum A //
        h ∉ 𝔪.asIdeal ∧ IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h)} ≤
      sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h))) := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  let P := {𝔪 : MaximalSpectrum A // h ∉ 𝔪.asIdeal ∧ IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h)}
  have : Fintype P := Fintype.ofFinite P
  -- At each such `𝔪` the residue of `h` is `s²` with `s ≠ 0`, and `r = s⁻¹` has `r h r = 1`.
  have hr (𝔪 : P) : ∃ r : A ⧸ 𝔪.val.asIdeal, r * (Ideal.Quotient.mk _ h * r) = 1 := by
    let := Ideal.Quotient.field 𝔪.val.asIdeal
    obtain ⟨s, hs⟩ := 𝔪.property.2
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact 𝔪.property.1 (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [hs, mul_zero]))
    exact ⟨s⁻¹, by rw [hs]; field_simp⟩
  choose r hr using hr
  -- Lift `r` to an element `u 𝔪` of `A` lying in every other maximal ideal.
  choose u hu using fun 𝔪 : P ↦ exists_forall_mk_eq Function.injective_id (Pi.single 𝔪.val (r 𝔪))
  have hu' (𝔪 : P) (𝔫 : MaximalSpectrum A) (h𝔫 : 𝔫 ≠ 𝔪.val) : u 𝔪 ∈ 𝔫.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (hu 𝔪 𝔫).trans (Pi.single_eq_of_ne h𝔫 _)
  rw [Nat.card_eq_fintype_card]
  refine QuadraticForm.card_le_sigPos_of_isOrthoᵢ (v := u) (fun 𝔪 𝔫 hne ↦ ?_) fun 𝔪 ↦ ?_
  · -- `u 𝔪 h u 𝔫` lies in every maximal ideal, since `u 𝔪` or `u 𝔫` does.
    have hne' : 𝔪.val ≠ 𝔫.val := fun h' ↦ hne (Subtype.ext h')
    have hmem (𝔞 𝔟 : P) (hab : 𝔞.val ≠ 𝔟.val) (𝔭 : MaximalSpectrum A) :
        u 𝔞 * (h * u 𝔟) ∈ 𝔭.asIdeal := by
      rcases eq_or_ne 𝔭 𝔞.val with rfl | h𝔭
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hu' 𝔟 _ hab))
      · exact Ideal.mul_mem_right _ _ (hu' 𝔞 𝔭 h𝔭)
    rw [Function.onFun_apply, polarBilin_apply_apply, polar_traceForm_compl₂_lmul_toQuadraticMap,
      trace_eq_zero_of_forall_mem (hmem 𝔪 𝔫 hne'),
      trace_eq_zero_of_forall_mem (hmem 𝔫 𝔪 hne'.symm), add_zero]
  · rw [traceForm_compl₂_lmul_toQuadraticMap_apply]
    refine trace_pos_of_mk_eq_one (𝔪 := 𝔪.val) ?_ fun 𝔫 h𝔫 ↦ Ideal.mul_mem_right _ _ (hu' 𝔪 𝔫 h𝔫)
    have hu₀ : Ideal.Quotient.mk 𝔪.val.asIdeal (u 𝔪) = r 𝔪 :=
      (hu 𝔪 𝔪.val).trans (Pi.single_eq_same _ _)
    rw [map_mul, map_mul, hu₀]
    exact hr 𝔪

/-- The sum of the two indices of the trace form twisted by `h` is at most the sum of the
dimensions of the residue fields at the maximal ideals not containing `h`: the kernel of the map to
the product of these residue fields lies in the radical of the form. -/
private theorem sigPos_add_sigNeg_traceForm_compl₂_lmul_le (h : A) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
          ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h))) +
        sigNeg (LinearMap.BilinMap.toQuadraticMap
          ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h))) ≤
      finrank ℝ (∀ 𝔪 : {𝔪 : MaximalSpectrum A // h ∉ 𝔪.asIdeal}, A ⧸ 𝔪.val.asIdeal) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  set Q := LinearMap.BilinMap.toQuadraticMap
    ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h))
  let f : A →ₗ[ℝ] ∀ 𝔪 : {𝔪 : MaximalSpectrum A // h ∉ 𝔪.asIdeal}, A ⧸ 𝔪.val.asIdeal :=
    LinearMap.pi fun 𝔪 ↦ (Ideal.Quotient.mkₐ ℝ 𝔪.val.asIdeal).toLinearMap
  have hf : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ := exists_forall_mk_eq Subtype.val_injective y
    exact ⟨x, funext hx⟩
  -- For `x` in the kernel, `x h y` lies in every maximal ideal: in those containing `h` because
  -- `h` does, and in the others because `x` does.
  have hmem {x : A} (hx : x ∈ LinearMap.ker f) (y : A) (𝔭 : MaximalSpectrum A) :
      x * (h * y) ∈ 𝔭.asIdeal ∧ y * (h * x) ∈ 𝔭.asIdeal := by
    by_cases h𝔭 : h ∈ 𝔭.asIdeal
    · exact ⟨Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h𝔭),
        Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h𝔭)⟩
    · have hx𝔭 : x ∈ 𝔭.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 (congr_fun hx ⟨𝔭, h𝔭⟩)
      exact ⟨Ideal.mul_mem_right _ _ hx𝔭, Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hx𝔭)⟩
  have hker : LinearMap.ker f ≤ Q.radical := fun x hx ↦ by
    refine ⟨?_, LinearMap.ext fun y ↦ ?_⟩
    · rw [traceForm_compl₂_lmul_toQuadraticMap_apply]
      exact trace_eq_zero_of_forall_mem fun 𝔭 ↦ (hmem hx x 𝔭).1
    · rw [polarBilin_apply_apply, LinearMap.zero_apply, polar_traceForm_compl₂_lmul_toQuadraticMap,
        trace_eq_zero_of_forall_mem fun 𝔭 ↦ (hmem hx y 𝔭).1,
        trace_eq_zero_of_forall_mem fun 𝔭 ↦ (hmem hx y 𝔭).2, add_zero]
  have := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have := LinearMap.finrank_range_add_finrank_ker f
  have := Submodule.finrank_mono hker
  rw [LinearMap.range_eq_top.2 hf, finrank_top] at *
  omega

open scoped Classical in
omit [Module.Finite ℝ A] in
/-- At a maximal ideal `𝔪` not containing `h`, the dimension of the residue field `A ⧸ 𝔪` is the
number of signs `ε = ±1` for which the residue of `ε h` is a square: the residue field is `ℝ`,
where exactly one of the residues of `h` and `-h` is a square, or `ℂ`, where both are. -/
private theorem finrank_quotient_eq_ite_add_ite {h : A} {𝔪 : MaximalSpectrum A}
    [Algebra.IsAlgebraic ℝ (A ⧸ 𝔪.asIdeal)] (hh : h ∉ 𝔪.asIdeal) :
    finrank ℝ (A ⧸ 𝔪.asIdeal) =
      (if IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h) then 1 else 0) +
        if IsSquare (-Ideal.Quotient.mk 𝔪.asIdeal h) then 1 else 0 := by
  let := Ideal.Quotient.field 𝔪.asIdeal
  have hne : Ideal.Quotient.mk 𝔪.asIdeal h ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  rcases Real.nonempty_algEquiv_or (A ⧸ 𝔪.asIdeal) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have he : e (Ideal.Quotient.mk 𝔪.asIdeal h) ≠ 0 := by simpa using hne
    rw [e.toLinearEquiv.finrank_eq, finrank_self, ← IsSquare.map_iff e, ← IsSquare.map_iff e,
      map_neg, Real.isSquare_iff, Real.isSquare_iff, neg_nonneg]
    rcases he.lt_or_gt with h' | h' <;> simp [h'.le, not_le.2 h']
  · rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex, ← IsSquare.map_iff e,
      ← IsSquare.map_iff e]
    simp [IsAlgClosed.isSquare]

/-- **The type of the trace form twisted by `h`.** For a finite-dimensional commutative
`ℝ`-algebra `A` and `h ∈ A`, the quadratic form `x ↦ Tr_{A/ℝ} (x h x)` has positive index the
number of maximal ideals `𝔪` at which the residue of `h` is a nonzero square in `A ⧸ 𝔪`, and
negative index the number at which the residue of `-h` is a nonzero square. The residue field is
`ℝ` or `ℂ`; a maximal ideal with residue field `ℝ` is counted once, in the positive or the negative
index according to the sign of `h` there, and one with residue field `ℂ` is counted in both. -/
theorem sigPos_sigNeg_traceForm_compl₂_lmul (h : A) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h))) =
        Nat.card {𝔪 : MaximalSpectrum A //
          h ∉ 𝔪.asIdeal ∧ IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h)} ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap
          ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h))) =
        Nat.card {𝔪 : MaximalSpectrum A //
          h ∉ 𝔪.asIdeal ∧ IsSquare (-Ideal.Quotient.mk 𝔪.asIdeal h)} := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  -- The negative index is the positive index of the form twisted by `-h`.
  have hneg : sigNeg (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h))) =
      sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A (-h)))) := by
    rw [← sigPos_neg]
    congr 1
    ext x
    simp
  have hcard : Nat.card {𝔪 : MaximalSpectrum A //
        -h ∉ 𝔪.asIdeal ∧ IsSquare (Ideal.Quotient.mk 𝔪.asIdeal (-h))} =
      Nat.card {𝔪 : MaximalSpectrum A //
        h ∉ 𝔪.asIdeal ∧ IsSquare (-Ideal.Quotient.mk 𝔪.asIdeal h)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun 𝔪 ↦ by rw [Ideal.neg_mem_iff, map_neg])
  -- The sum of the dimensions of the residue fields at the maximal ideals not containing `h`.
  have hsum : finrank ℝ (∀ 𝔪 : {𝔪 : MaximalSpectrum A // h ∉ 𝔪.asIdeal}, A ⧸ 𝔪.val.asIdeal) =
      Nat.card {𝔪 : MaximalSpectrum A //
          h ∉ 𝔪.asIdeal ∧ IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h)} +
        Nat.card {𝔪 : MaximalSpectrum A //
          h ∉ 𝔪.asIdeal ∧ IsSquare (-Ideal.Quotient.mk 𝔪.asIdeal h)} := by
    rw [finrank_pi_fintype,
      Finset.sum_congr rfl fun 𝔪 _ ↦ finrank_quotient_eq_ite_add_ite 𝔪.property,
      Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
      ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _),
      ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
    simp
  have h1 := card_le_sigPos_traceForm_compl₂_lmul h
  have h2 := card_le_sigPos_traceForm_compl₂_lmul (-h)
  have h3 := sigPos_add_sigNeg_traceForm_compl₂_lmul_le h
  rw [hcard, ← hneg] at h2
  omega

omit [Module.Finite ℝ A] in
/-- The `ℝ`-algebra maps `φ : A → ℝ` with `φ h > 0` correspond, through their kernels, to the
maximal ideals at which the residue of `h` is a nonzero square and that of `-h` is not: these are
the maximal ideals with residue field `ℝ` at which `h` is positive. -/
private theorem natCard_algHom_pos (h : A) [∀ 𝔪 : MaximalSpectrum A,
      Algebra.IsAlgebraic ℝ (A ⧸ 𝔪.asIdeal)] :
    Nat.card {φ : A →ₐ[ℝ] ℝ // 0 < φ h} =
      Nat.card {𝔪 : MaximalSpectrum A // h ∉ 𝔪.asIdeal ∧
        IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h) ∧ ¬IsSquare (-Ideal.Quotient.mk 𝔪.asIdeal h)} := by
  have hsurj (φ : A →ₐ[ℝ] ℝ) : Function.Surjective φ := fun r ↦ ⟨algebraMap ℝ A r, by simp⟩
  -- The residue of `x` at the kernel of `φ` is a square exactly when `φ x ≥ 0`.
  have hsq (φ : A →ₐ[ℝ] ℝ) (x : A) :
      IsSquare (Ideal.Quotient.mk (RingHom.ker φ) x) ↔ 0 ≤ φ x := by
    rw [← IsSquare.map_iff (Ideal.quotientKerAlgEquivOfSurjective (hsurj φ)),
      Ideal.quotientKerAlgEquivOfSurjective_mk, Real.isSquare_iff]
  refine Nat.card_eq_of_bijective (fun φ ↦ ⟨⟨RingHom.ker φ.val,
      RingHom.ker_isMaximal_of_surjective _ (hsurj φ.val)⟩, ?_, ?_, ?_⟩) ⟨?_, ?_⟩
  · exact fun hφ ↦ φ.property.ne' (RingHom.mem_ker.1 hφ)
  · exact (hsq φ.val h).2 φ.property.le
  · rw [← map_neg, hsq, map_neg, neg_nonneg]
    exact φ.property.not_ge
  · -- Two maps with the same kernel agree, since `x - φ x` lies in the kernel of `φ`.
    intro φ ψ hφψ
    have hker : RingHom.ker φ.val = RingHom.ker ψ.val := congr_arg MaximalSpectrum.asIdeal
      (congr_arg Subtype.val hφψ)
    refine Subtype.ext (AlgHom.ext fun x ↦ ?_)
    have hx : x - algebraMap ℝ A (φ.val x) ∈ RingHom.ker ψ.val := by
      rw [← hker, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, sub_self]
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_eq_zero] at hx
    exact hx.symm
  · -- A maximal ideal at which the residue of `-h` is not a square has residue field `ℝ`, not `ℂ`.
    rintro ⟨𝔪, hh, hsq𝔪, hnsq⟩
    let := Ideal.Quotient.field 𝔪.asIdeal
    rcases Real.nonempty_algEquiv_or (A ⧸ 𝔪.asIdeal) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · have hker : RingHom.ker ((e : A ⧸ 𝔪.asIdeal →ₐ[ℝ] ℝ).comp (Ideal.Quotient.mkₐ ℝ 𝔪.asIdeal)) =
          𝔪.asIdeal := by
        ext x
        simp [Ideal.Quotient.eq_zero_iff_mem]
      have hne : e (Ideal.Quotient.mk 𝔪.asIdeal h) ≠ 0 := by
        simpa [Ideal.Quotient.eq_zero_iff_mem] using hh
      refine ⟨⟨(e : A ⧸ 𝔪.asIdeal →ₐ[ℝ] ℝ).comp (Ideal.Quotient.mkₐ ℝ 𝔪.asIdeal),
        lt_of_le_of_ne ?_ hne.symm⟩, Subtype.ext (MaximalSpectrum.ext hker)⟩
      exact Real.isSquare_iff.1 ((IsSquare.map_iff e).2 hsq𝔪)
    · exact absurd ((IsSquare.map_iff e).1 (IsAlgClosed.isSquare _)) hnsq

/-- Splitting a finite subtype according to a second predicate. -/
private theorem natCard_subtype_eq_add {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {x // p x} = Nat.card {x // p x ∧ q x} + Nat.card {x // p x ∧ ¬q x} := by
  classical
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p fun x ↦ ¬q x),
    ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl fun x : {x // p x} ↦ q x.val).symm

/-- **The signature of the trace form twisted by `h`.** For a finite-dimensional commutative
`ℝ`-algebra `A` and `h ∈ A`, the signature of the quadratic form `x ↦ Tr_{A/ℝ} (x h x)` is the
number of `ℝ`-algebra maps `φ : A → ℝ` with `φ h > 0` minus the number with `φ h < 0`. -/
theorem sigPos_sub_sigNeg_traceForm_compl₂_lmul (h : A) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap
          ((Algebra.traceForm ℝ A).compl₂ (Algebra.lmul ℝ A h))) =
      Nat.card {φ : A →ₐ[ℝ] ℝ // 0 < φ h} - Nat.card {φ : A →ₐ[ℝ] ℝ // φ h < 0} := by
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  obtain ⟨hpos, hneg⟩ := sigPos_sigNeg_traceForm_compl₂_lmul h
  have hneg' : Nat.card {φ : A →ₐ[ℝ] ℝ // φ h < 0} =
      Nat.card {𝔪 : MaximalSpectrum A // h ∉ 𝔪.asIdeal ∧
        IsSquare (-Ideal.Quotient.mk 𝔪.asIdeal h) ∧ ¬IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h)} := by
    rw [show Nat.card {φ : A →ₐ[ℝ] ℝ // φ h < 0} = Nat.card {φ : A →ₐ[ℝ] ℝ // 0 < φ (-h)} from
      Nat.card_congr (Equiv.subtypeEquivRight fun φ ↦ by rw [map_neg, neg_pos]),
      natCard_algHom_pos]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun 𝔪 ↦ by
      rw [Ideal.neg_mem_iff, map_neg, neg_neg])
  -- Split each count according to whether the residue of the opposite sign is a square too.
  have hP := natCard_subtype_eq_add
    (fun 𝔪 : MaximalSpectrum A ↦ h ∉ 𝔪.asIdeal ∧ IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h))
    fun 𝔪 ↦ IsSquare (-Ideal.Quotient.mk 𝔪.asIdeal h)
  have hN := natCard_subtype_eq_add
    (fun 𝔪 : MaximalSpectrum A ↦ h ∉ 𝔪.asIdeal ∧ IsSquare (-Ideal.Quotient.mk 𝔪.asIdeal h))
    fun 𝔪 ↦ IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h)
  have hboth : Nat.card {𝔪 : MaximalSpectrum A // (h ∉ 𝔪.asIdeal ∧
        IsSquare (-Ideal.Quotient.mk 𝔪.asIdeal h)) ∧ IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h)} =
      Nat.card {𝔪 : MaximalSpectrum A // (h ∉ 𝔪.asIdeal ∧
        IsSquare (Ideal.Quotient.mk 𝔪.asIdeal h)) ∧ IsSquare (-Ideal.Quotient.mk 𝔪.asIdeal h)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by tauto)
  simp only [and_assoc] at hP hN hboth hneg'
  rw [hpos, hneg, hP, hN, hboth, natCard_algHom_pos, hneg']
  push_cast
  ring

end TauCeti
