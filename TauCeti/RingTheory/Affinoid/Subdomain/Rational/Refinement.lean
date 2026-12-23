/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basis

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

The refinement is explicit. Write the `i`-th member as `R(fᵢ/gᵢ)` and put
`ĝᵢ = (gᵢ, fᵢ₁, …, fᵢₘᵢ)`, a tuple generating the unit ideal. Then `T` consists of the products
`∏ᵢ ĝᵢ(νᵢ)` that take at least one factor to be a denominator, `νₖ = 0` for some `k`; such a
product `t` has `R(T/t) ⊆ R(fₖ/gₖ)`. Indeed, a point `x` of `R(T/t)` lies in some member
`R(fₗ/gₗ)`. If `l ≠ k`, putting the denominator `gₗ` in the `l`-th slot does not lower `|t(x)|`,
and once `gₗ` occupies that slot the `k`-th slot may hold any `fₖⱼ`, so comparing with `t` bounds
`|fₖⱼ(x)|` by `|gₖ(x)|`. No point is a common zero of `T`, so `T` generates the unit ideal. This
is the product construction of Huber's Lemma 2.6, carried out at classical points.

The construction and its proof are adapted from the adic version,
`TauCeti.ValuationSpectrum.exists_span_eq_top_forall_rationalSubset_subset` and its private helpers
in `TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Refinement`: the same products, and the
same two slot replacements with the case `l = k` treated separately. What changed: the points are
the classical points `Sp A`, compared through `pointNorm` instead of valuations; the presentations
are tuples `Fin.cons gᵢ fᵢ` instead of sets `insert sᵢ Tᵢ`; and the products generate the unit
ideal by a direct maximal-ideal argument instead of the adic criterion through supports. The adic
theorem itself is stated for a cover of all of `Spa(A, A⁺)`, and is not applied here; this file
works over a plain ring `A` with no norm or topology.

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

variable {K : Type*} [NontriviallyNormedField K] {A : Type*} [CommRing A] [Algebra K A]

section Products

variable [DecidableEq A] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}

/- The products `∏ᵢ ĝᵢ(νᵢ)` with at least one denominator factor, `νₖ = 0` for some `k`. -/
private def refinementProducts (e : (i : ι) → Fin (m i + 1) → A) : Finset A :=
  ({ν : (i : ι) → Fin (m i + 1) | ∃ i, ν i = 0} : Finset _).image fun ν ↦ ∏ i, e i (ν i)

private theorem mem_refinementProducts {e : (i : ι) → Fin (m i + 1) → A} {t : A} :
    t ∈ refinementProducts e ↔
      ∃ ν : (i : ι) → Fin (m i + 1), (∃ i, ν i = 0) ∧ ∏ i, e i (ν i) = t := by
  simp [refinementProducts]

private theorem prod_mem_refinementProducts (e : (i : ι) → Fin (m i + 1) → A)
    {ν : (i : ι) → Fin (m i + 1)} (hν : ∃ i, ν i = 0) :
    ∏ i, e i (ν i) ∈ refinementProducts e :=
  mem_refinementProducts.mpr ⟨ν, hν, rfl⟩

/- Changing the `k`-th factor of the product `∏ᵢ ĝᵢ(νᵢ)` to `ĝₖ(a)` multiplies the product of the
other factors by `ĝₖ(a)`. -/
omit [DecidableEq A] in
private theorem prod_apply_update (e : (i : ι) → Fin (m i + 1) → A)
    (ν : (i : ι) → Fin (m i + 1)) (k : ι) (a : Fin (m k + 1)) :
    ∏ i, e i (Function.update ν k a i) = e k a * ∏ i ∈ Finset.univ.erase k, e i (ν i) := by
  simp_rw [Function.apply_update e ν k a]
  rw [Finset.prod_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]

variable [IsUltrametricDist K] [CompleteSpace K]

/- If the domains `R(ĝᵢ/ĝᵢ(0))` cover `Sp A` and every `ĝᵢ` generates the unit ideal, then the
products with a denominator factor generate the unit ideal: at a point of `R(ĝₗ/ĝₗ(0))`, take the
denominator in slot `l` and in every other slot an entry of `ĝᵢ` not vanishing at the point. -/
private theorem span_refinementProducts_eq_top (hA : IsAffinoidAlgebra K A)
    {e : (i : ι) → Fin (m i + 1) → A} (hspan : ∀ i, Ideal.span (Set.range (e i)) = ⊤)
    (hcov : ∀ x : MaximalSpectrum A, ∃ i, pointNorm K x (e i 0) ≠ 0) :
    Ideal.span (refinementProducts e : Set A) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have hne (i : ι) : ∃ j, e i j ∉ M := by
    by_contra! h
    exact hM.ne_top (top_unique ((hspan i).symm.trans_le (Ideal.span_le.mpr
      (Set.range_subset_iff.mpr h))))
  choose r hr using hne
  obtain ⟨l, hl⟩ := hcov ⟨M, hM⟩
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hM.isPrime)).mp
    (hle (Ideal.subset_span (prod_mem_refinementProducts e (ν := Function.update r l 0)
      ⟨l, by simp⟩)))
  rcases eq_or_ne i l with rfl | hil
  · exact hl (hA.pointNorm_eq_zero_iff.mpr (by simpa using hi))
  · exact hr i (by simpa [hil] using hi)

/- A point of `R(T/t)`, for the set `T` of products and `t = ∏ᵢ ĝᵢ(νᵢ)` with `νₖ = 0`, lies in
`R(ĝₖ/ĝₖ(0))`, provided it lies in some `R(ĝₗ/ĝₗ(0))`. Putting the denominator in slot `l` does
not lower the value of `t`, and once it is there the `k`-th slot may hold any entry of `ĝₖ`. -/
private theorem mem_of_mem_standard (hA : IsAffinoidAlgebra K A)
    {e : (i : ι) → Fin (m i + 1) → A} {ν : (i : ι) → Fin (m i + 1)} {k l : ι} (hk : ν k = 0)
    {x : MaximalSpectrum A} (hx0 : pointNorm K x (∏ i, e i (ν i)) ≠ 0)
    (hxT : ∀ t' ∈ refinementProducts e, pointNorm K x t' ≤ pointNorm K x (∏ i, e i (ν i)))
    (hl : ∀ j, pointNorm K x (e l j) ≤ pointNorm K x (e l 0)) :
    pointNorm K x (e k 0) ≠ 0 ∧ ∀ j, pointNorm K x (e k j) ≤ pointNorm K x (e k 0) := by
  -- `|∏ᵢ ĝᵢ(μᵢ)(x)|` splits as `|ĝₖ(μₖ)(x)|` times the value of the other factors
  have hsplit (μ : (i : ι) → Fin (m i + 1)) (i : ι) (a : Fin (m i + 1)) :
      pointNorm K x (∏ j, e j (Function.update μ i a j)) =
        pointNorm K x (e i a) * pointNorm K x (∏ j ∈ Finset.univ.erase i, e j (μ j)) := by
    rw [prod_apply_update, hA.pointNorm_mul]
  have hself (μ : (i : ι) → Fin (m i + 1)) (i : ι) :
      ∏ j, e j (μ j) = ∏ j, e j (Function.update μ i (μ i) j) := by
    simp
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [hself ν k, hk, hsplit] at hx0
    exact left_ne_zero_of_mul hx0
  rcases eq_or_ne l k with rfl | hlk
  · -- if `l = k`, the claim is the hypothesis on `x`
    exact hk ▸ hl j
  have hν₁k : Function.update ν l 0 k = 0 := by simp [hlk.symm, hk]
  have hle₁ : pointNorm K x (∏ i, e i (ν i)) ≤
      pointNorm K x (∏ i, e i (Function.update ν l 0 i)) := by
    rw [hself ν l, hsplit, hsplit]
    exact mul_le_mul_of_nonneg_right (hl (ν l)) (pointNorm_nonneg _)
  have hpos₁ : 0 < pointNorm K x (∏ i, e i (Function.update ν l 0 i)) :=
    ((pointNorm_nonneg _).lt_of_ne' hx0).trans_le hle₁
  rw [hself (Function.update ν l 0) k, hν₁k, hsplit] at hle₁ hpos₁
  have hj := (hxT _ (prod_mem_refinementProducts e
    (ν := Function.update (Function.update ν l 0) k j) ⟨l, by simp [hlk]⟩)).trans hle₁
  rw [hsplit] at hj
  exact le_of_mul_le_mul_right hj (pos_of_mul_pos_right hpos₁ (pointNorm_nonneg _))

end Products

namespace IsAffinoidAlgebra

variable [IsUltrametricDist K] [CompleteSpace K]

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
  -- `e i = (gᵢ, fᵢ₁, …, fᵢₘᵢ)`, with the denominator in slot `0`
  let e : (i : ι) → Fin (m i + 1) → A := fun i ↦ Fin.cons (g i) (f i)
  have hmem (i : ι) (x : MaximalSpectrum A) : x ∈ U i ↔
      pointNorm K x (e i 0) ≠ 0 ∧ ∀ j, pointNorm K x (e i j) ≤ pointNorm K x (e i 0) := by
    simp [hUeq i, e, Fin.forall_fin_succ]
  have hcov' (x : MaximalSpectrum A) : ∃ i, x ∈ U i := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
  refine ⟨refinementProducts e, span_refinementProducts_eq_top hA
    (fun i ↦ by rw [Fin.range_cons, hspan i])
    (fun x ↦ (hcov' x).imp fun i hi ↦ ((hmem i x).mp hi).1), fun t ht ↦ ?_⟩
  obtain ⟨ν, ⟨k, hk⟩, rfl⟩ := mem_refinementProducts.mp ht
  refine ⟨k, fun x ⟨hx0, hxT⟩ ↦ ?_⟩
  obtain ⟨l, hl⟩ := hcov' x
  exact (hmem k x).mpr (mem_of_mem_standard hA hk hx0 hxT ((hmem l x).mp hl).2)

end IsAffinoidAlgebra

end TauCeti
