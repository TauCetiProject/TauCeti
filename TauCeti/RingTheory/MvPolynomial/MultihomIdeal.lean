/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.MvPolynomial.Block.Homogenize
import Mathlib.RingTheory.Ideal.Span

/-!
# Multihomogeneous evaluation and principal-open ideals on products of projective lines

For a polynomial `Φ : MvPolynomial ι A` over a commutative semiring `A` in finitely many variables
`ι`, evaluating `MvPolynomial.blockHomogenize id (fun i ↦ Φ.degreeOf i) Φ` at homogeneous coordinate
pairs `r : ι → B × B` along `φ : A →+* B` gives `MvPolynomial.multihomEval φ r Φ : B`. Joining the
principal ideal of `multihomEval φ r Φ * ∏ i, (r i).snd` with `Ideal.map φ J` gives
`MvPolynomial.multihomIdeal Φ J φ r : Ideal B`, cutting out the complement of the affine principal
open `D(Φ) ⊆ 𝔸^ι ⊆ (ℙ¹)^ι` over `Spec (A ⧸ J)`.

## Main definitions and results

* `MvPolynomial.multihomEval`, `MvPolynomial.multihomEval_eq_sum`: multihomogeneous evaluation of
  `Φ` at coordinate pairs `r : ι → B × B` and its monomial expansion.
* `MvPolynomial.multihomEval_one_right`, `MvPolynomial.map_multihomEval_of_smul`,
  `MvPolynomial.multihomEval_smul`, `MvPolynomial.multihomEval_eq_mul_eval₂`: specialization to
  `(x i, 1)`, homogeneity under ring homomorphisms and coordinate rescaling, and factorization when
  each `(r i).snd` is a unit.
* `MvPolynomial.multihomIdeal`, `MvPolynomial.map_multihomIdeal`: the multihomogeneous ideal and
  its invariance under ring homomorphisms carrying coordinate pairs to unit multiples.
* `MvPolynomial.multihomIdeal_bot_eq_top_iff`,
  `MvPolynomial.multihomIdeal_bot_eq_top_iff_exists_units`: characterization of when
  `multihomIdeal Φ ⊥ φ r = ⊤`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique II*, Publ. Math. IHÉS 8 (1961), §2.5.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Duality/GoodPairs.lean` (`New.Variety.multihomogeneousIdeal`,
`New.Variety.map_multihomogeneousIdeal`, `New.Variety.multihomogeneousIdeal_eq_top_iff`).
-/

public section

open Finset

namespace MvPolynomial

variable {ι A B R : Type*} [Fintype ι] [CommSemiring A] [CommSemiring B] [CommSemiring R]

/-- Evaluation of the multihomogenization of `Φ : MvPolynomial ι A` (homogeneous of degree
`Φ.degreeOf i` in the `i`-th coordinate pair) at `r : ι → B × B` along `φ : A →+* B`. -/
noncomputable def multihomEval (φ : A →+* B) (r : ι → B × B) (Φ : MvPolynomial ι A) : B :=
  eval₂ φ (Sum.elim (fun i ↦ (r i).snd) (fun i ↦ (r i).fst))
    (blockHomogenize id (fun i ↦ Φ.degreeOf i) Φ)

/-- Explicit monomial expansion of `multihomEval`. -/
theorem multihomEval_eq_sum (φ : A →+* B) (r : ι → B × B) (Φ : MvPolynomial ι A) :
    multihomEval φ r Φ = ∑ m ∈ Φ.support,
      φ (Φ.coeff m) * ∏ i : ι, (r i).fst ^ m i * (r i).snd ^ (Φ.degreeOf i - m i) := by
  unfold multihomEval
  set d : ι → ℕ := fun i ↦ Φ.degreeOf i
  conv_lhs => rw [Φ.as_sum]
  rw [blockHomogenize_finsetSum, eval₂_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : ∀ i, m.mapDomain id i ≤ d i := fun i ↦ by
    simpa [Finsupp.mapDomain_id] using Φ.monomial_le_degreeOf i hm
  rw [blockHomogenize_monomial, ite_eq_left hle, eval₂_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, Finset.prod_mul_distrib, mul_comm]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · simp [blockHomogenizeExponent_inr]
  · simp [blockHomogenizeExponent_inl, Finsupp.mapDomain_id, d]

/-- Evaluating `multihomEval` on affine coordinates `(x i, 1)` recovers `MvPolynomial.eval₂`. -/
@[simp]
theorem multihomEval_one_right (φ : A →+* B) (x : ι → B) (Φ : MvPolynomial ι A) :
    multihomEval φ (fun i ↦ (x i, 1)) Φ = eval₂ φ x Φ :=
  (eval₂_blockHomogenize_of_eq_one id (fun i ↦ Φ.degreeOf i) φ _ (fun _ ↦ rfl) fun _ hm i ↦ by
    simpa [Finsupp.mapDomain_id] using Φ.monomial_le_degreeOf i hm).trans rfl

/-- Applying a ring homomorphism `f : B →+* R` carrying `r i` to `l i • r' i` multiplies
`multihomEval` by `∏ i, l i ^ Φ.degreeOf i`. -/
theorem map_multihomEval_of_smul (φ : A →+* B) (f : B →+* R) {r : ι → B × B} {r' : ι → R × R}
    {l : ι → R} (h_row : ∀ i : ι, (r i).map f f = l i • r' i) (Φ : MvPolynomial ι A) :
    f (multihomEval φ r Φ) =
      (∏ i : ι, l i ^ Φ.degreeOf i) * multihomEval (f.comp φ) r' Φ := by
  have h_fst (i : ι) : f (r i).fst = l i * (r' i).fst := congrArg Prod.fst (h_row i)
  have h_snd (i : ι) : f (r i).snd = l i * (r' i).snd := congrArg Prod.snd (h_row i)
  rw [multihomEval_eq_sum, multihomEval_eq_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [map_mul, map_prod, map_pow, RingHom.comp_apply, h_fst, h_snd, mul_pow]
  rw [← mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul_pow_sub (l i) (Φ.monomial_le_degreeOf i hm)]
  ac_rfl

/-- Rescaling each coordinate pair `r i` by `l i` multiplies `multihomEval` by
`∏ i, l i ^ Φ.degreeOf i`. -/
theorem multihomEval_smul (φ : A →+* B) (r : ι → B × B) (l : ι → B) (Φ : MvPolynomial ι A) :
    multihomEval φ (fun i ↦ l i • r i) Φ =
      (∏ i : ι, l i ^ Φ.degreeOf i) * multihomEval φ r Φ := by
  simpa using map_multihomEval_of_smul φ (RingHom.id B)
    (r := fun i ↦ l i • r i) (r' := r) (l := l) (fun _ ↦ rfl) Φ

/-- When every `(r i).snd` is a unit `u i`, `multihomEval` factors as
`(∏ i, (u i : B) ^ Φ.degreeOf i)` times `eval₂` at `(r i).fst * (u i)⁻¹`. -/
theorem multihomEval_eq_mul_eval₂ (φ : A →+* B) {r : ι → B × B} {u : ι → Bˣ}
    (hu : ∀ i : ι, (r i).snd = u i) (Φ : MvPolynomial ι A) :
    multihomEval φ r Φ =
      (∏ i : ι, (u i : B) ^ Φ.degreeOf i) * eval₂ φ (fun i ↦ (r i).fst * ↑(u i)⁻¹) Φ := by
  have hr : r = fun i ↦ (u i : B) • ((r i).fst * ↑(u i)⁻¹, 1) := by
    funext i
    exact Prod.ext (by simp [mul_comm, ← mul_assoc]) (by simp [hu i])
  conv_lhs => rw [hr]
  rw [multihomEval_smul, multihomEval_one_right]

/-- The ideal of `B` generated by `multihomEval φ r Φ * ∏ i, (r i).snd` and `Ideal.map φ J`. -/
noncomputable def multihomIdeal (Φ : MvPolynomial ι A) (J : Ideal A) (φ : A →+* B)
    (r : ι → B × B) : Ideal B :=
  Ideal.span {multihomEval φ r Φ * ∏ i : ι, (r i).snd} ⊔ Ideal.map φ J

/-- The ideals `multihomIdeal` are compatible with ring homomorphisms carrying coordinate pairs
`r i` to unit multiples `l i • r' i`. -/
theorem map_multihomIdeal (Φ : MvPolynomial ι A) {J : Ideal A} {φ : A →+* B} (f : B →+* R)
    {r : ι → B × B} {r' : ι → R × R} {l : ι → Rˣ}
    (h_row : ∀ i : ι, (r i).map f f = (l i : R) • r' i) :
    (multihomIdeal Φ J φ r).map f = multihomIdeal Φ J (f.comp φ) r' := by
  rw [multihomIdeal, multihomIdeal, Ideal.map_sup, Ideal.map_map, Ideal.map_span,
    Set.image_singleton]
  have h_snd (i : ι) : f (r i).snd = (l i : R) * (r' i).snd := congrArg Prod.snd (h_row i)
  have h_gen : f (multihomEval φ r Φ * ∏ i : ι, (r i).snd) =
      (multihomEval (f.comp φ) r' Φ * ∏ i : ι, (r' i).snd) *
        ↑(∏ i : ι, l i ^ Φ.degreeOf i * l i) := by
    rw [map_mul, map_multihomEval_of_smul φ f h_row, map_prod]
    simp only [h_snd, Finset.prod_mul_distrib, Units.coe_prod, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ac_rfl
  rw [h_gen, Ideal.span_singleton_mul_right_unit (Units.isUnit _)]

/-- For `J = ⊥`, `multihomIdeal Φ ⊥ φ r` is `⊤` iff every `(r i).snd` and `multihomEval φ r Φ`
are units. -/
theorem multihomIdeal_bot_eq_top_iff (Φ : MvPolynomial ι A) (φ : A →+* B) (r : ι → B × B) :
    multihomIdeal Φ ⊥ φ r = ⊤ ↔ (∀ i : ι, IsUnit (r i).snd) ∧ IsUnit (multihomEval φ r Φ) := by
  rw [multihomIdeal, Ideal.map_bot, sup_bot_eq, Ideal.span_singleton_eq_top, IsUnit.mul_iff,
    IsUnit.prod_univ_iff, and_comm]

/-- For `J = ⊥`, `multihomIdeal Φ ⊥ φ r` is `⊤` iff every `(r i).snd` is a unit `u i` and
`eval₂ φ (fun i ↦ (r i).fst * (u i)⁻¹) Φ` is a unit. -/
theorem multihomIdeal_bot_eq_top_iff_exists_units (Φ : MvPolynomial ι A) (φ : A →+* B)
    (r : ι → B × B) :
    multihomIdeal Φ ⊥ φ r = ⊤ ↔ ∃ u : ι → Bˣ, (∀ i : ι, (r i).snd = u i) ∧
      IsUnit (eval₂ φ (fun i ↦ (r i).fst * ↑(u i)⁻¹) Φ) := by
  rw [multihomIdeal_bot_eq_top_iff]
  constructor
  · rintro ⟨hsnd, heval⟩
    choose u hu using hsnd
    refine ⟨u, fun i ↦ (hu i).symm, ?_⟩
    rw [multihomEval_eq_mul_eval₂ φ (fun i ↦ (hu i).symm), IsUnit.mul_iff] at heval
    exact heval.right
  · rintro ⟨u, hu, heval⟩
    refine ⟨fun i ↦ (hu i).symm ▸ (u i).isUnit, ?_⟩
    rw [multihomEval_eq_mul_eval₂ φ hu]
    exact (IsUnit.prod_univ_iff.mpr fun i ↦ (u i).isUnit.pow _).mul heval

end MvPolynomial
