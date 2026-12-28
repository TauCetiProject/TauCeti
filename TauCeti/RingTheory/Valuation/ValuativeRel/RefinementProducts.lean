/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

import TauCeti.RingTheory.Valuation.ValuativeRel.BigOperators

/-!
# Huber's products of rational presentations

Given finitely many presentations `(Tᵢ, sᵢ)`, numerator sets `Tᵢ` and denominators `sᵢ`, Huber's
construction (Math. Z. 217, Lemma 2.6) forms the set `refinementProducts T s` of products `∏ᵢ σᵢ`
with `σᵢ ∈ Tᵢ ∪ {sᵢ}` for every `i` and `σₖ = sₖ` for at least one `k`. When the rational
subsets `R(Tᵢ/sᵢ)` cover a space of valuations, the rational subsets `R(S/∏ᵢ σᵢ)` for this set `S`
refine the cover: `R(S/∏ᵢ σᵢ) ⊆ R(Tₖ/sₖ)`.

This file records the construction and the pointwise comparison behind that containment, for a
single valuative relation, with no topology. A point of `R(S/∏ᵢ σᵢ)` lies in some `R(Tₗ/sₗ)`, so
putting `sₗ` in the `l`-th slot does not lower the value of the product. Once `sₗ` is in the
`l`-th slot, the `k`-th slot may hold any `t ∈ Tₖ`, and comparing with `∏ᵢ σᵢ` bounds the value
of `t` by that of `sₖ`. The file also shows that Huber's products generate the unit ideal once
every `Tᵢ ∪ {sᵢ}` and the denominators `sᵢ` do. The construction, the comparison and the
unit-ideal step are extracted from the proof of
`TauCeti.ValuationSpectrum.exists_span_eq_top_forall_rationalSubset_subset`, and are shared with
the classical refinement
`TauCeti.IsAffinoidAlgebra.exists_span_eq_top_forall_subset_of_isRationalDomain`.

## Main results

* `TauCeti.refinementProducts`: Huber's products `∏ᵢ σᵢ` with at least one denominator factor.
* `TauCeti.span_refinementProducts_eq_top`: Huber's products generate the unit ideal when the
  presentations and the denominators do.
* `TauCeti.ValuativeRel.zero_vlt_and_forall_vle_of_refinementProducts_vle`: a point at which
  `∏ᵢ σᵢ` with `σₖ = sₖ` dominates the products, and which lies in some `R(Tₗ/sₗ)`, lies in
  `R(Tₖ/sₖ)`.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217 (1994),
  Lemma 2.6.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Lemma 7.54.
-/

public section

namespace TauCeti

variable {A ι : Type*} [DecidableEq A] [Fintype ι] [DecidableEq ι]

section CommMonoid

variable [CommMonoid A]

/-- **Huber's products** of finitely many presentations `(T i, s i)`: the products `∏ i, σ i` with
`σ i ∈ insert (s i) (T i)` for every `i` and `σ k = s k` for at least one `k`. -/
def refinementProducts (T : ι → Finset A) (s : ι → A) : Finset A :=
  {σ ∈ Fintype.piFinset fun i ↦ insert (s i) (T i) | ∃ i, σ i = s i}.image fun σ ↦ ∏ i, σ i

@[simp]
theorem mem_refinementProducts {T : ι → Finset A} {s : ι → A} {f : A} :
    f ∈ refinementProducts T s ↔ ∃ σ : ι → A, (∀ i, σ i ∈ insert (s i) (T i)) ∧ (∃ i, σ i = s i) ∧
      ∏ i, σ i = f := by
  simp [refinementProducts, and_assoc]

/-- Putting the denominator `s l` in slot `l` and a numerator `t ∈ T k` in another slot `k` of an
admissible tuple gives one of Huber's products. -/
theorem prod_update_update_mem_refinementProducts {T : ι → Finset A} {s : ι → A} {σ : ι → A}
    (hσ : ∀ i, σ i ∈ insert (s i) (T i)) {l k : ι} (hlk : l ≠ k) {t : A} (ht : t ∈ T k) :
    ∏ i, Function.update (Function.update σ l (s l)) k t i ∈ refinementProducts T s :=
  mem_refinementProducts.mpr ⟨_, fun i ↦ by grind, ⟨l, by simp [hlk]⟩, rfl⟩

end CommMonoid

section CommSemiring

variable [CommSemiring A]

/-- **Huber's products generate the unit ideal** when every `insert (s i) (T i)` and the
denominators `s i` do. Modulo a maximal ideal `M`, some denominator `s l` and, for every `i`,
some element of `insert (s i) (T i)` lie outside `M`. Putting `s l` in slot `l` and those elements
in the other slots gives one of Huber's products outside `M`. -/
theorem span_refinementProducts_eq_top {T : ι → Finset A} {s : ι → A}
    (hT : ∀ i, Ideal.span (insert (s i) (T i : Set A)) = ⊤) (hs : Ideal.span (Set.range s) = ⊤) :
    Ideal.span (refinementProducts T s : Set A) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have hne {S : Set A} (hS : Ideal.span S = ⊤) : ∃ a ∈ S, a ∉ M := by
    by_contra! h
    exact hM.ne_top (top_unique (hS.symm.trans_le (Ideal.span_le.mpr h)))
  choose r hrT hr using fun i ↦ hne (hT i)
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hne hs
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hM.isPrime)).mp
    (hle (Ideal.subset_span (mem_refinementProducts.mpr
      ⟨Function.update r l (s l), fun i ↦ by grind, ⟨l, by simp⟩, rfl⟩)))
  rcases eq_or_ne i l with rfl | hil
  · exact hl (by simpa using hi)
  · exact hr i (by simpa [hil] using hi)

end CommSemiring

namespace ValuativeRel

variable [CommSemiring A]

/-- **Huber's products refine the cover, pointwise.** Let `∏ i, σ i` be one of Huber's products
whose `k`-th factor is the denominator `s k`. For a valuative relation at which this product has
positive value and dominates every element of `refinementProducts T s`, and which lies in
`R(T l/s l)` for some `l`, the relation lies in `R(T k/s k)`: `s k` has positive value and
dominates every element of `T k`. -/
theorem zero_vlt_and_forall_vle_of_refinementProducts_vle [ValuativeRel A] {T : ι → Finset A}
    {s σ : ι → A} (hσ : ∀ i, σ i ∈ insert (s i) (T i)) {k l : ι} (hk : σ k = s k)
    (h0 : 0 <ᵥ ∏ i, σ i) (hle : ∀ t ∈ refinementProducts T s, t ≤ᵥ ∏ i, σ i)
    (hl : ∀ t ∈ T l, t ≤ᵥ s l) :
    0 <ᵥ s k ∧ ∀ t ∈ T k, t ≤ᵥ s k := by
  refine ⟨hk ▸ zero_vlt_prod_iff.mp h0 k (Finset.mem_univ k), ?_⟩
  rcases eq_or_ne l k with rfl | hlk
  · exact hl
  -- putting `s l` in the `l`-th slot does not lower the value of the product
  have hle' := prod_vle_prod_update (s := Finset.univ) <|
    (Finset.mem_insert.mp (hσ l)).elim (· ▸ .rfl) (hl _)
  -- with `s l` in the `l`-th slot, the `k`-th slot may hold any `t ∈ T k`
  intro t ht
  simpa [hk, hlk.symm] using (prod_update_vle_prod_iff (fun i hi _ ↦
    zero_vlt_prod_iff.mp (h0.trans_vle hle') i hi) (Finset.mem_univ k)).mp
    ((hle _ (prod_update_update_mem_refinementProducts hσ hlk ht)).trans hle')

end ValuativeRel

end TauCeti
