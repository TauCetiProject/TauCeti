/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Krull dimension and fields of definition of geometric points

Let `B` be an algebra over a field `K`. A geometric point of `B` is a `K`-algebra homomorphism from
`B` to an algebraically closed extension `E` of `K`. This file bounds the Krull dimension of `B` by
the transcendence degrees of fields of definition of the geometric points.

If each geometric point of `B` has values in a subextension of transcendence degree at most `d`,
then the Krull dimension of `B` is at most `d`. No finiteness condition on `B` is necessary. If
`B` is of finite type, then the converse holds.

This criterion bounds the dimension of a moduli scheme from a parametrization of its geometric
points. For example, it applies to the scheme of Langlands parameters: after a stratification, the
parameters in one stratum are given by a conjugating element and an element of a centralizer.

## Main results

* `TauCeti.ringKrullDim_le_of_forall_exists_intermediateField`: the bound by fields of definition.
* `TauCeti.ringKrullDim_le_iff_forall_exists_intermediateField`: the equivalence in finite type.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Lemma VIII.1.4.
* [Stacks Project, Tag 00P0](https://stacks.math.columbia.edu/tag/00P0)
-/

public section

namespace TauCeti

universe u v

variable {K : Type u} [Field K] {B : Type v} [CommRing B] [Algebra K B] {d : ℕ}

/-- **Krull dimension from fields of definition.** If each point of `B` in an algebraically closed
extension of `K` has values in a subextension of transcendence degree at most `d`, then the Krull
dimension of `B` is at most `d`. -/
theorem ringKrullDim_le_of_forall_exists_intermediateField
    (h : ∀ (E : Type v) [Field E] [IsAlgClosed E] [Algebra K E] (f : B →ₐ[K] E),
      ∃ T : IntermediateField K E, Algebra.trdeg K T ≤ d ∧ ∀ b, f b ∈ T) :
    ringKrullDim B ≤ d := by
  refine ringKrullDim_le_of_forall_ringKrullDim_quotient_le fun p hp ↦ ?_
  let E := AlgebraicClosure (FractionRing (B ⧸ p))
  let j : B ⧸ p →ₐ[K] E := IsScalarTower.toAlgHom K (B ⧸ p) E
  have hj : Function.Injective j := by
    simp only [j, IsScalarTower.coe_toAlgHom']
    exact algebraMap_injective_of_field_isFractionRing (B ⧸ p) E (FractionRing (B ⧸ p)) E
  obtain ⟨T, hT, hf⟩ := h E (j.comp (Ideal.Quotient.mkₐ K p))
  have hmem (x : B ⧸ p) : j x ∈ T := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hf b
  have hle : Algebra.trdeg K (B ⧸ p) ≤ d :=
    (trdeg_le_of_injective (j.codRestrict T.toSubalgebra hmem)
      ((j.injective_codRestrict _ hmem).mpr hj)).trans hT
  refine (ringKrullDim_le_toENat_trdeg K (B ⧸ p)).trans ?_
  refine WithBot.coe_le_coe.mpr ((Cardinal.toENat.monotone' hle).trans_eq ?_)
  simp

/-- A point of an algebra of finite type and of Krull dimension at most `d` has values in a
subextension of transcendence degree at most `d`. -/
theorem exists_intermediateField_of_ringKrullDim_le [Algebra.FiniteType K B]
    (hB : ringKrullDim B ≤ d) {E : Type*} [Field E] [Algebra K E] (f : B →ₐ[K] E) :
    ∃ T : IntermediateField K E, Algebra.trdeg K T ≤ d ∧ ∀ b, f b ∈ T := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let R := Algebra.adjoin K (Set.range f)
  have hR : f.range = R := (Algebra.adjoin_eq f.range).symm
  have : Algebra.FiniteType K R :=
    hR ▸ Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hdim : ringKrullDim R ≤ d :=
    hR ▸ (ringKrullDim_le_of_surjective f.rangeRestrict.toRingHom
      f.rangeRestrict_surjective).trans hB
  refine ⟨IntermediateField.adjoin K (Set.range f), ?_,
    fun b ↦ IntermediateField.subset_adjoin K _ ⟨b, rfl⟩⟩
  have hfin : Algebra.trdeg K (IntermediateField.adjoin K (Set.range f)) < Cardinal.aleph0 := by
    have := IsLocalization.isAlgebraic (IntermediateField.adjoin K (Set.range f))
      (nonZeroDivisors R)
    rw [← trdeg_add_eq K R, trdeg_eq_zero (R := R), add_zero]
    exact trdeg_lt_aleph0_of_finiteType
  rw [ringKrullDim_eq_toNat_trdeg_of_isFractionRing K R
    (IntermediateField.adjoin K (Set.range f))] at hdim
  rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin]
  exact_mod_cast hdim

/-- An algebra of finite type over a field has Krull dimension at most `d` exactly when each point
in an algebraically closed extension has values in a subextension of transcendence degree at most
`d`. -/
theorem ringKrullDim_le_iff_forall_exists_intermediateField [Algebra.FiniteType K B] :
    ringKrullDim B ≤ d ↔ ∀ (E : Type v) [Field E] [IsAlgClosed E] [Algebra K E] (f : B →ₐ[K] E),
      ∃ T : IntermediateField K E, Algebra.trdeg K T ≤ d ∧ ∀ b, f b ∈ T :=
  ⟨fun hB _ _ _ _ f ↦ exists_intermediateField_of_ringKrullDim_le hB f,
    ringKrullDim_le_of_forall_exists_intermediateField⟩

end TauCeti
