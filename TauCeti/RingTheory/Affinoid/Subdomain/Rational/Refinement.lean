/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basis

import TauCeti.RingTheory.Valuation.Spectral
import TauCeti.RingTheory.Valuation.ValuativeRel.RefinementProducts

/-!
# Standard rational refinements of finite rational covers

Let `A` be an affinoid algebra over a complete nonarchimedean field `K`. A finite set `T ⊆ A`
generating the unit ideal gives the *standard rational cover* of `Sp A` by the domains

`R(T/t) = {x ∈ Sp A : |t(x)| ≠ 0, |t'(x)| ≤ |t(x)| for all t' ∈ T}`,    `t ∈ T`,

(`TauCeti.IsAffinoidAlgebra.iUnion_rationalDomain_self_eq_univ_iff`). This file shows that every
finite cover of `Sp A` by rational domains is refined by a standard rational cover: there is such a
`T` with every `R(T/t)` inside a member of the cover ([Bosch, §4.3, Lemma 4]; [BGR, §8.2.2]).
Tate's acyclicity theorem is known for standard rational covers, and a refinement of this kind is
how it passes to arbitrary finite rational covers.

The refinement is explicit. Write the `i`-th member as `R(fᵢ/gᵢ)` and let `Tᵢ` be the set of
its numerators `fᵢⱼ`. Then `T` is the set `TauCeti.refinementProducts` of Huber's products
`∏ᵢ σᵢ` with `σᵢ ∈ Tᵢ ∪ {gᵢ}` for every `i` and `σₖ = gₖ` for at least one `k`; such a product
`t` has `R(T/t) ⊆ R(fₖ/gₖ)`. Indeed, a point `x` of `R(T/t)` lies in some member `R(fₗ/gₗ)`. If
`l ≠ k`, putting the denominator `gₗ` in the `l`-th slot does not lower `|t(x)|`, and once `gₗ`
occupies that slot the `k`-th slot may hold any `fₖⱼ`, so comparing with `t` bounds `|fₖⱼ(x)|` by
`|gₖ(x)|`. No point is a common zero of `T`, so `T` generates the unit ideal. This is the product
construction of Huber's Lemma 2.6, carried out at classical points.

The construction and the slot comparison are shared with the adic version,
`TauCeti.ValuationSpectrum.exists_span_eq_top_forall_rationalSubset_subset`: both use
`TauCeti.refinementProducts` and
`TauCeti.ValuativeRel.zero_vlt_and_forall_vle_of_refinementProducts_vle`. Here the comparison is
applied at a classical point `x` through the valuative relation of the spectral valuation of the
residue field at `x`, which compares elements by their absolute values `pointNorm K x`. The products
generate the unit ideal by a direct maximal-ideal argument instead of the adic criterion through
supports.

## Main results

* `TauCeti.IsAffinoidAlgebra.exists_span_eq_top_forall_subset_of_isRationalDomain`: a finite
  cover of `Sp A` by rational domains is refined by the standard rational cover attached to a
  finite set generating the unit ideal.

## References

* S. Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105, §4.3,
  Lemma 4.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §8.2.2.
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217 (1994),
  Lemma 2.6.
-/

public section

namespace TauCeti

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A]

section Products

variable [DecidableEq A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/- If every `insert (s i) (T i)` generates the unit ideal and every point of `Sp A` has
`|sᵢ(x)| ≠ 0` for some `i`, then Huber's products generate the unit ideal: at a point with
`|sₗ(x)| ≠ 0`, take `sₗ` in slot `l` and in every other slot an element not vanishing there. -/
private theorem span_refinementProducts_eq_top (hA : IsAffinoidAlgebra K A) {T : ι → Finset A}
    {s : ι → A} (hspan : ∀ i, Ideal.span (insert (s i) (T i : Set A)) = ⊤)
    (hcov : ∀ x : MaximalSpectrum A, ∃ i, pointNorm K x (s i) ≠ 0) :
    Ideal.span (refinementProducts T s : Set A) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have hne (i : ι) : ∃ a ∈ insert (s i) (T i), a ∉ M := by
    by_contra! h
    exact hM.ne_top (top_unique ((hspan i).symm.trans_le (Ideal.span_le.mpr
      fun a ha ↦ h a (by simpa using ha))))
  choose r hrT hr using hne
  obtain ⟨l, hl⟩ := hcov ⟨M, hM⟩
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hM.isPrime)).mp
    (hle (Ideal.subset_span (mem_refinementProducts.mpr
      ⟨Function.update r l (s l), fun i ↦ by grind, ⟨l, by simp⟩, rfl⟩)))
  rcases eq_or_ne i l with rfl | hil
  · exact hl (hA.pointNorm_eq_zero_iff.mpr (by simpa using hi))
  · exact hr i (by simpa [hil] using hi)

end Products

namespace IsAffinoidAlgebra

/-- **Standard rational refinement of a finite rational cover** (Bosch, §4.3, Lemma 4). Let `A`
be an affinoid algebra and `U` a finite family of rational domains covering `Sp A`. Then some
finite `T ⊆ A` generating the unit ideal has every standard rational domain
`R(T/t) = {x : |t(x)| ≠ 0, |t'(x)| ≤ |t(x)| for t' ∈ T}`, `t ∈ T`, inside a member of `U`. The
`R(T/t)` cover `Sp A` (`TauCeti.IsAffinoidAlgebra.iUnion_rationalDomain_self_eq_univ_iff`), so
they form a standard rational cover refining `U`.

The cover must be finite. On the closed unit disc with coordinate `ζ`, the rational domains
`{x : |ζ(x)|ⁿ ≤ |ϖ|}`, `n ≥ 1`, and `{x : |ζ(x)| = 1}` cover, but no finitely many of them do,
so this cover has no finite refinement. -/
theorem exists_span_eq_top_forall_subset_of_isRationalDomain (hA : IsAffinoidAlgebra K A)
    {ι : Type*} [Finite ι] {U : ι → Set (MaximalSpectrum A)}
    (hU : ∀ i, IsRationalDomain K (U i)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ T : Finset A, Ideal.span (T : Set A) = ⊤ ∧ ∀ t ∈ T, ∃ i,
      {x | pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t} ⊆ U i := by
  classical
  cases nonempty_fintype ι
  choose m g f hspan hUeq using fun i ↦ isRationalDomain_iff.mp (hU i)
  let T (i : ι) : Finset A := Finset.univ.image (f i)
  have hmem (i : ι) (x : MaximalSpectrum A) : x ∈ U i ↔
      pointNorm K x (g i) ≠ 0 ∧ ∀ t ∈ T i, pointNorm K x t ≤ pointNorm K x (g i) := by
    simp [hUeq i, T]
  have hcov' (x : MaximalSpectrum A) : ∃ i, x ∈ U i := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
  refine ⟨refinementProducts T g, span_refinementProducts_eq_top hA
    (fun i ↦ by simpa [T] using hspan i)
    (fun x ↦ (hcov' x).imp fun i hi ↦ ((hmem i x).mp hi).1), fun t ht ↦ ?_⟩
  obtain ⟨σ, hσ, ⟨k, hk⟩, rfl⟩ := mem_refinementProducts.mp ht
  refine ⟨k, fun x ⟨hx0, hxT⟩ ↦ ?_⟩
  obtain ⟨l, hl⟩ := hcov' x
  -- compare elements through their absolute values at `x`, as a valuative relation
  let _ := Ideal.Quotient.field x.asIdeal
  have := hA.finite_quotient_of_isMaximal x.asIdeal
  let _ := ValuativeRel.ofValuation
    ((spectralValuation K (A ⧸ x.asIdeal)).comap (Ideal.Quotient.mk x.asIdeal))
  have hv (a b : A) : a ≤ᵥ b ↔ pointNorm K x a ≤ pointNorm K x b := by
    have hψ : x.asIdeal ≤ RingHom.ker (Ideal.Quotient.mkₐ K x.asIdeal : A →+* A ⧸ x.asIdeal) := by
      simp
    rw [pointNorm_eq_spectralNorm hψ, pointNorm_eq_spectralNorm hψ, ← coe_spectralValuation,
      ← coe_spectralValuation, NNReal.coe_le_coe]
    exact Iff.rfl
  have hv0 (a : A) : 0 <ᵥ a ↔ pointNorm K x a ≠ 0 := by
    rw [← ValuativeRel.not_vle, hv, pointNorm_zero, not_le, (pointNorm_nonneg a).lt_iff_ne']
  obtain ⟨hk0, hkT⟩ := ValuativeRel.zero_vlt_and_forall_vle_of_refinementProducts_vle hσ hk
    ((hv0 _).mpr hx0) (fun t ht ↦ (hv _ _).mpr (hxT t ht))
    fun t ht ↦ (hv _ _).mpr (((hmem l x).mp hl).2 t ht)
  exact (hmem k x).mpr ⟨(hv0 _).mp hk0, fun t ht ↦ (hv _ _).mp (hkT t ht)⟩

end IsAffinoidAlgebra

end TauCeti
