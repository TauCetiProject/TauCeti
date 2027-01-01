/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Jacobson.Artinian
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.LinearAlgebra.Span.Complement
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Functions with finite zero fibres on affine curves

In a Noetherian ring of dimension at most one, every maximal ideal contains an element
whose principal quotient has dimension zero. Choose the element by avoiding the finitely
many minimal primes which are not maximal. Every prime containing the element is then
maximal. This also handles isolated zero-dimensional components and nonreduced rings.

For a finite type algebra over a Noetherian Jacobson ring, the quotient is finite over the base.
Thus every closed point of an affine curve lies in the finite zero fibre of a regular function.
This construction works over finite fields as well as infinite fields.

In the other direction, an irreducible scheme `V(q)` of finite type over a field that a single
function `t` cuts in an isolated closed point has dimension at most one
(`Ideal.ringKrullDim_quotient_le_one_of_mem_minimalPrimes_sup`). Hence, if a family of equations
with at most as many members as the local dimension at a closed point `p` cuts out `p` as an
isolated point, leaving out one equation leaves only curves through `p`
(`Ideal.ringKrullDim_quotient_eq_one_of_mem_minimalPrimes_span_range`).

## References

* The Stacks Project, Lemma 55.8.2, https://stacks.math.columbia.edu/tag/0C2T,
  for finiteness of model normalization over a discrete valuation ring.
-/

public section

namespace Ideal

variable {A : Type*} [CommRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]

/-- Every maximal ideal of a Noetherian ring of dimension at most one contains an element
whose principal quotient has dimension zero. The ring need not be a domain or equidimensional. -/
theorem exists_mem_krullDimLE_zero_quotient_span_singleton (m : Ideal A) [m.IsMaximal] :
    ∃ x ∈ m, Ring.KrullDimLE 0 (A ⧸ span {x}) := by
  classical
  let S : Set (Ideal A) := {p ∈ minimalPrimes A | ¬p.IsMaximal}
  have hS : S.Finite := (minimalPrimes.finite_of_isNoetherianRing A).subset
    (fun _ hp ↦ hp.1)
  have hnot : ¬(m : Set A) ⊆ ⋃ p ∈ S, (p : Set A) := by
    intro h
    obtain ⟨p, hp, hmp⟩ := (subset_union_prime_finite hS (f := id) m m
      (fun p hp _ _ ↦ hp.1.isPrime)).mp h
    exact hp.2 ((‹m.IsMaximal›.eq_of_le hp.1.isPrime.ne_top hmp) ▸ ‹m.IsMaximal›)
  obtain ⟨x, hxm, hx⟩ := Set.not_subset.mp hnot
  have hxS (p : Ideal A) (hp : p ∈ S) : x ∉ p := fun hxp ↦
    hx (Set.mem_biUnion hp hxp)
  refine ⟨x, hxm, Ring.KrullDimLE.mk₀ fun q hq ↦ ?_⟩
  let p := q.under A
  have hp : p.IsPrime := Ideal.IsPrime.under A q
  have hxp : x ∈ p := by simp [p]
  have hpmax : p.IsMaximal := by
    rcases Ring.krullDimLE_one_iff.mp ‹Ring.KrullDimLE 1 A› p hp with hpmin | hpmax
    · by_contra hn
      exact hxS p ⟨hpmin, hn⟩ hxp
    · exact hpmax
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under _ hpmax

end Ideal

namespace Ideal

/-- On an affine scheme of dimension at most one and finite type over a Noetherian Jacobson ring,
every closed point lies on the finite zero fibre of a function. No reducedness,
equidimensionality, or infinitude of a residue field is required. -/
theorem exists_mem_finite_quotient_span_singleton {k A : Type*} [CommRing k] [IsNoetherianRing k]
    [IsJacobsonRing k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A]
    (m : Ideal A) [m.IsMaximal] :
    ∃ x ∈ m, Module.Finite k (A ⧸ Ideal.span {x}) := by
  have := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨x, hxm, hx⟩ := m.exists_mem_krullDimLE_zero_quotient_span_singleton
  have : IsArtinianRing (A ⧸ span {x}) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact ⟨x, hxm, Module.finite_of_isArtinianRing k _⟩

/-- If the irreducible scheme `V(q)`, possibly nonreduced, is of finite type over a field and the
zero set of `t` on it has an isolated closed point, then `V(q)` has dimension at most one. -/
theorem ringKrullDim_quotient_le_one_of_mem_minimalPrimes_sup (k : Type*) {A : Type*} [Field k]
    [CommRing A] [Algebra k A] {q p : Ideal A} [Algebra.FiniteType k (A ⧸ q)]
    [IrreducibleSpace (PrimeSpectrum (A ⧸ q))] [p.IsMaximal] {t : A}
    (h : p ∈ (q ⊔ span {t}).minimalPrimes) : ringKrullDim (A ⧸ q) ≤ 1 := by
  have : IsNoetherianRing (A ⧸ q) := Algebra.FiniteType.isNoetherianRing k _
  have hqp : q ≤ p := le_sup_left.trans h.1.2
  have : (p.map (Ideal.Quotient.mk q)).IsMaximal :=
    IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rwa [mk_ker])
  -- `p` is minimal over `t` in `A ⧸ q`, so it has height at most one there by Krull's principal
  -- ideal theorem, and this height is the dimension, as the spectrum of `A ⧸ q` is irreducible
  have hmin : p.map (Ideal.Quotient.mk q) ∈ (span {Ideal.Quotient.mk q t}).minimalPrimes := by
    have := map_quotientMk_mem_minimalPrimes_map (R := A) (I := span {t}) (K := q) (P := p)
      (by rwa [Algebra.algebraMap_self, map_id, sup_comm])
    rwa [map_span, Set.image_singleton, Quotient.algebraMap_eq] at this
  rw [← TauCeti.height_eq_ringKrullDim_of_isMaximal k (p.map (Ideal.Quotient.mk q))]
  exact_mod_cast height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin

/-- On an affine scheme of finite type over a field, let `f` be a family of at most `height p`
functions whose common zero set has the closed point `p` as an isolated point. Then every component
through `p` of the common zero set of the functions other than `f i` is a curve. -/
theorem ringKrullDim_quotient_eq_one_of_mem_minimalPrimes_span_range (k : Type*) {A ι : Type*}
    [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {p q : Ideal A} [p.IsMaximal]
    {f : ι → A} {i : ι} (hι : ENat.card ι ≤ p.height) (hp : p ∈ (span (Set.range f)).minimalPrimes)
    (hq : q ∈ (span (f '' {i}ᶜ)).minimalPrimes) (hqp : q ≤ p) : ringKrullDim (A ⧸ q) = 1 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have := hq.1.1
  refine le_antisymm
    (ringKrullDim_quotient_le_one_of_mem_minimalPrimes_sup k (p := p) (t := f i) ?_) ?_
  · -- `p` is an isolated point of the zero set of `f i` on `V(q)`
    have hspan : span (Set.range f) = span (f '' {i}ᶜ) ⊔ span {f i} := by
      rw [sup_comm, ← Set.image_singleton]
      exact (Submodule.span_image_sup_span_image_compl f {i}).symm
    rw [hspan] at hp
    exact ⟨⟨hp.1.1, sup_le hqp (le_sup_right.trans hp.1.2)⟩,
      fun r hr hrp ↦ hp.2 ⟨hr.1, (sup_le_sup_right hq.1.2 _).trans hr.2⟩ hrp⟩
  · -- `q` is minimal over fewer than `height p` elements, so it is not `p`
    have hlt : q < p := by
      refine lt_of_le_of_ne hqp fun h ↦ ?_
      have hle := (height_le_encard_of_mem_minimalPrimes_span hq).trans (Set.encard_image_le f _)
      rw [← Set.encard_add_encard_compl {i}, Set.encard_singleton, add_comm, ← h] at hι
      have hfin := ne_top_of_le_ne_top (height_ne_top hq.1.1.ne_top) (le_self_add.trans hι)
      exact ((ENat.add_one_le_iff hfin).1 hι).not_ge hle
    refine (WithBot.one_le_iff_pos _).2 (not_le.1 fun h0 ↦ hlt.ne ?_)
    have : Ring.KrullDimLE 0 (A ⧸ q) := Ring.krullDimLE_iff.2 h0
    have : q.IsMaximal := Quotient.maximal_of_isField q Ring.KrullDimLE.isField_of_isDomain
    exact this.eq_of_le ‹p.IsMaximal›.ne_top hqp

end Ideal
