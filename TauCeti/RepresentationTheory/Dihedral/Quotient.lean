/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RepresentationTheory.Dihedral.Longest
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.LinearAlgebra.Basis.AdaptedSubmodule

/-!
# The monomial quotient of the dihedral word algebra

Killing the common alternating word of length `2q` gives the presentation
`x² = y² = (xy)^q = (yx)^q = 0`. The equivalence `quotientEquiv` identifies the
generators on both sides. For positive `q`, the shorter normal words form the basis
`quotientWordBasis` over any commutative ring. At `q = 0` the ideal contains the unit.

The basis is obtained by deleting the longest coordinate of `wordBasis` with
`Module.Basis.adaptedQuotient`. For the application to dihedral 2-groups, see
C. M. Ringel, *The indecomposable representations of the dihedral 2-groups* (1975).
-/

public section

open Module

noncomputable section

namespace TauCeti.Dihedral.WordAlgebra

section Monomial

variable (R : Type*) [CommSemiring R] (q : ℕ)

/-- The two squares and both alternating words of length twice `q` vanish. -/
inductive MonomialRel : FreeAlgebra R Bool → FreeAlgebra R Bool → Prop
  | square (i : Bool) : MonomialRel (FreeAlgebra.ι R i * FreeAlgebra.ι R i) 0
  | alternating (i : Bool) :
      MonomialRel ((FreeAlgebra.ι R i * FreeAlgebra.ι R (!i)) ^ q) 0

local notation "μ" => RingQuot.mkAlgHom R (MonomialRel R q)

@[simp]
theorem MonomialRel.mkAlgHom_ι_mul_self (i : Bool) :
    μ (FreeAlgebra.ι R i) * μ (FreeAlgebra.ι R i) = 0 := by
  simpa only [map_mul, map_zero] using
    RingQuot.mkAlgHom_rel R (MonomialRel.square (R := R) (q := q) i)

/-- The power relation holds for either ordering of the generators and also
for a repeated generator. -/
@[simp]
theorem MonomialRel.mkAlgHom_ι_mul_pow_eq_zero (i j : Bool) :
    (μ (FreeAlgebra.ι R i) * μ (FreeAlgebra.ι R j)) ^ q = 0 := by
  have h := RingQuot.mkAlgHom_rel R (MonomialRel.alternating (R := R) (q := q) i)
  simp only [map_pow, map_mul, map_zero] at h
  rcases eq_or_ne j i with rfl | hji
  · rw [MonomialRel.mkAlgHom_ι_mul_self]
    rcases eq_or_ne q 0 with rfl | hq
    · simpa only [pow_zero] using h
    exact zero_pow hq
  rw [Bool.eq_not_of_ne hji]
  exact h

end Monomial

variable (R : Type*) [CommRing R] (q : ℕ)

local notation "μ" => RingQuot.mkAlgHom R (MonomialRel R q)
local notation "π" => Ideal.Quotient.mk (longestIdeal R q)

@[simp]
theorem mk_longest : π (longest R q) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, longestIdeal_def]
  exact Ideal.mem_span_singleton_self _

private def toMonomial :
    (WordAlgebra R q ⧸ longestIdeal R q) →ₐ[R] RingQuot (MonomialRel R q) :=
  Ideal.Quotient.liftₐ _ (lift (fun i ↦ μ (FreeAlgebra.ι R i))
    (MonomialRel.mkAlgHom_ι_mul_self R q) (by simp)) (by
    intro x hx
    rw [longestIdeal_def, Ideal.mem_span_singleton'] at hx
    obtain ⟨a, rfl⟩ := hx
    simp [longest_def])

private theorem toMonomial_mk_letter (i : Bool) :
    toMonomial R q (π (letter R q i)) = μ (FreeAlgebra.ι R i) := by
  rw [toMonomial, ← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp, lift_letter]

private def fromMonomial :
    RingQuot (MonomialRel R q) →ₐ[R] WordAlgebra R q ⧸ longestIdeal R q :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (fun i ↦ π (letter R q i)), by
    intro x y h
    cases h with
    | square i =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, map_zero]
      rw [← map_mul, letter_mul_self, map_zero]
    | alternating i =>
      simp only [map_pow, map_mul, FreeAlgebra.lift_ι_apply, map_zero]
      rw [← map_mul, ← map_pow, letter_mul_pow_eq_longest, mk_longest]⟩

private theorem fromMonomial_mkAlgHom_ι (i : Bool) :
    fromMonomial R q (μ (FreeAlgebra.ι R i)) = π (letter R q i) := by
  rw [fromMonomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Killing the longest word imposes the two monomial power relations. -/
def quotientEquiv :
    (WordAlgebra R q ⧸ longestIdeal R q) ≃ₐ[R] RingQuot (MonomialRel R q) :=
  AlgEquiv.ofAlgHom (toMonomial R q) (fromMonomial R q) (by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext <| funext fun i ↦ ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
      fromMonomial_mkAlgHom_ι, toMonomial_mk_letter]) (by
    refine Ideal.Quotient.algHom_ext _ (hom_ext fun i ↦ ?_)
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk,
      toMonomial_mk_letter, fromMonomial_mkAlgHom_ι])

@[simp]
theorem quotientEquiv_mk_letter (i : Bool) :
    quotientEquiv R q (π (letter R q i)) = μ (FreeAlgebra.ι R i) := by
  rw [quotientEquiv, AlgEquiv.ofAlgHom_apply, toMonomial_mk_letter]

@[simp]
theorem quotientEquiv_symm_mkAlgHom_ι (i : Bool) :
    (quotientEquiv R q).symm (μ (FreeAlgebra.ι R i)) = π (letter R q i) :=
  (quotientEquiv R q).symm_apply_eq.mpr (quotientEquiv_mk_letter R q i).symm

section Basis

variable [NeZero q]

/-- The alternating words of length strictly less than `2q`, including the empty word,
form a basis of the quotient by the common word of length `2q`. -/
def quotientWordBasis :
    Basis {j // j ≠ longestIndex q} R (WordAlgebra R q ⧸ longestIdeal R q) :=
  (wordBasis R q).adaptedQuotient (s := {longestIndex q}) (N := longestIdeal R q)
    (by rw [Set.image_singleton, wordBasis_apply, word_longestIndex, restrictScalars_longestIdeal])

@[simp]
theorem quotientWordBasis_apply (j : {j // j ≠ longestIndex q}) :
    quotientWordBasis R q j = π (word R q j.val) := by
  rw [quotientWordBasis, ← Ideal.Quotient.mk_eq_mk, ← wordBasis_apply]
  exact Basis.adaptedQuotient_apply _ _ _

/-- Taking the quotient discards precisely the coordinate of the longest word. -/
@[simp]
theorem quotientWordBasis_repr_mk (x : WordAlgebra R q) (j : {j // j ≠ longestIndex q}) :
    (quotientWordBasis R q).repr (π x) j = (wordBasis R q).repr x j.val := by
  rw [quotientWordBasis, ← Ideal.Quotient.mk_eq_mk]
  exact Basis.adaptedQuotient_repr_mk _ _ _ _

/-- The coordinate vector of a surviving normal word is the corresponding unit vector. -/
@[simp]
theorem quotientWordBasis_repr_mk_word (j : {j // j ≠ longestIndex q}) :
    (quotientWordBasis R q).repr (π (word R q j.val)) = Finsupp.single j 1 := by
  rw [← quotientWordBasis_apply R q j, Basis.repr_self]

end Basis

/-- At exponent zero the longest word is the unit. -/
instance : Subsingleton (WordAlgebra R 0 ⧸ longestIdeal R 0) := by
  rw [Ideal.Quotient.subsingleton_iff, longestIdeal_def, longest_def, pow_zero,
    Ideal.span_singleton_one]

/-- The monomial quotient is free over its coefficient ring. -/
instance : Module.Free R (WordAlgebra R q ⧸ longestIdeal R q) := by
  cases q with
  | zero => infer_instance
  | succ n => exact Module.Free.of_basis (quotientWordBasis R (n + 1))

/-- The monomial quotient is finite over its coefficient ring even at exponent zero. -/
instance : Module.Finite R (WordAlgebra R q ⧸ longestIdeal R q) := by
  cases q <;> infer_instance

/-- The quotient by the longest word has rank `4q - 1` for positive `q` and rank zero
at exponent zero. -/
@[simp]
theorem finrank_quotient_longestIdeal [Nontrivial R] :
    finrank R (WordAlgebra R q ⧸ longestIdeal R q) = 4 * q - 1 := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact finrank_eq_zero_of_subsingleton R _
  let : NeZero q := ⟨hq⟩
  rw [finrank_eq_card_basis (quotientWordBasis R q), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  simp [Fintype.card_prod, Nat.mul_comm]
  omega

end TauCeti.Dihedral.WordAlgebra

end
