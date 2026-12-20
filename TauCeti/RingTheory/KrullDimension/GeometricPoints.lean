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
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Krull dimension and fields of definition of geometric points

Let `B` be an algebra over a field `K`. A geometric point of `B` is a `K`-algebra homomorphism from
`B` to an algebraically closed extension `E` of `K`. This file bounds the Krull dimension of `B` by
the transcendence degrees of fields of definition of the geometric points.

* If each geometric point of `B` has values in a subextension of transcendence degree at most `d`,
  then the Krull dimension of `B` is at most `d`. No finiteness condition on `B` is necessary. If
  `B` is of finite type, then the converse holds.
* If each geometric point of `B` factors through one of the homomorphisms `φ i : B → C i`, and if
  all `C i` are of finite type and have Krull dimension at most `d`, then the Krull dimension of `B`
  is at most `d`. Geometrically, the dimension of a scheme that is covered by the images of schemes
  of dimension at most `d` is at most `d`.

These criteria bound the dimension of a moduli scheme from a parametrization of its geometric
points. For example, they apply to the scheme of Langlands parameters: after a stratification, the
parameters in one stratum are given by a conjugating element and an element of a centralizer.

## Main results

* `TauCeti.ringKrullDim_le_of_forall_exists_intermediateField`: the bound by fields of definition.
* `TauCeti.ringKrullDim_le_iff_forall_exists_intermediateField`: the equivalence in finite type.
* `TauCeti.ringKrullDim_le_of_forall_exists_comp_eq`: the bound by a family of homomorphisms.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Lemma VIII.1.4.
* [Stacks Project, Tag 00P0](https://stacks.math.columbia.edu/tag/00P0)
-/

public section

namespace TauCeti

/-- The Krull dimension of a ring is bounded by a common bound for the quotients by the prime
ideals. -/
private theorem ringKrullDim_le_of_forall_quotient {B : Type*} [CommRing B] {d : WithBot ℕ∞}
    (h : ∀ p : Ideal B, p.IsPrime → ringKrullDim (B ⧸ p) ≤ d) : ringKrullDim B ≤ d := by
  refine iSup_le fun l ↦ le_trans ?_ (h l.head.asIdeal l.head.isPrime)
  rw [ringKrullDim_quotient]
  exact le_iSup_of_le (⟨l.length, fun i ↦ ⟨l i, LTSeries.head_le l i⟩, l.step⟩ :
    LTSeries (PrimeSpectrum.zeroLocus (l.head.asIdeal : Set B))) le_rfl

universe u v

variable {K : Type u} [Field K] {B : Type v} [CommRing B] [Algebra K B] {d : ℕ}

/-- **Krull dimension from fields of definition.** If each point of `B` in an algebraically closed
extension of `K` has values in a subextension of transcendence degree at most `d`, then the Krull
dimension of `B` is at most `d`. -/
theorem ringKrullDim_le_of_forall_exists_intermediateField
    (h : ∀ (E : Type v) [Field E] [IsAlgClosed E] [Algebra K E] (f : B →ₐ[K] E),
      ∃ T : IntermediateField K E, Algebra.trdeg K T ≤ d ∧ ∀ b, f b ∈ T) :
    ringKrullDim B ≤ d := by
  refine ringKrullDim_le_of_forall_quotient fun p hp ↦ ?_
  let E := AlgebraicClosure (FractionRing (B ⧸ p))
  let j : B ⧸ p →ₐ[K] E := IsScalarTower.toAlgHom K (B ⧸ p) E
  have hj : Function.Injective j := by
    change Function.Injective (algebraMap (B ⧸ p) E)
    rw [IsScalarTower.algebraMap_eq (B ⧸ p) (FractionRing (B ⧸ p)) E]
    exact (algebraMap (FractionRing (B ⧸ p)) E).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨T, hT, hf⟩ := h E (j.comp (Ideal.Quotient.mkₐ K p))
  have hmem (x : B ⧸ p) : j x ∈ T := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hf b
  have hle : Algebra.trdeg K (B ⧸ p) ≤ d :=
    (trdeg_le_of_injective (j.codRestrict T.toSubalgebra hmem)
      fun _ _ hxy ↦ hj congr(($hxy : E))).trans hT
  refine (ringKrullDim_le_toENat_trdeg K (B ⧸ p)).trans ?_
  refine WithBot.coe_le_coe.mpr ((Cardinal.toENat.monotone' hle).trans_eq ?_)
  simp

/-- A point of an algebra of finite type and of Krull dimension at most `d` has values in a
subextension of transcendence degree at most `d`. -/
theorem exists_intermediateField_of_ringKrullDim_le [Algebra.FiniteType K B]
    (hB : ringKrullDim B ≤ d) {E : Type v} [Field E] [Algebra K E] (f : B →ₐ[K] E) :
    ∃ T : IntermediateField K E, Algebra.trdeg K T ≤ d ∧ ∀ b, f b ∈ T := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let R := Algebra.adjoin K (Set.range f)
  have hR : f.range = R := (Algebra.adjoin_eq f.range).symm
  let g : B →ₐ[K] R := f.codRestrict R fun b ↦ Algebra.subset_adjoin ⟨b, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    rw [← hR] at hx
    obtain ⟨b, rfl⟩ := hx
    exact ⟨b, rfl⟩
  have : Algebra.FiniteType K R := .of_surjective g hg
  refine ⟨IntermediateField.adjoin K (Set.range f), ?_,
    fun b ↦ IntermediateField.subset_adjoin K _ ⟨b, rfl⟩⟩
  have hdim := (ringKrullDim_le_of_surjective g.toRingHom hg).trans hB
  have hfin : Algebra.trdeg K (IntermediateField.adjoin K (Set.range f)) < Cardinal.aleph0 := by
    have := IsLocalization.isAlgebraic (IntermediateField.adjoin K (Set.range f))
      (nonZeroDivisors R)
    have htr := lift_trdeg_add_eq K R (IntermediateField.adjoin K (Set.range f))
    rw [trdeg_eq_zero (R := R), Cardinal.lift_zero, add_zero, Cardinal.lift_inj] at htr
    exact htr ▸ trdeg_lt_aleph0_of_finiteType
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

/-- **Krull dimension from a family that is surjective on geometric points.** Let `φ i : B → C i` be
homomorphisms into algebras of finite type and of Krull dimension at most `d`. If each point of `B`
in an algebraically closed extension of `K` factors through one of the `φ i`, then the Krull
dimension of `B` is at most `d`. -/
theorem ringKrullDim_le_of_forall_exists_comp_eq {ι : Type*} {C : ι → Type v}
    [∀ i, CommRing (C i)] [∀ i, Algebra K (C i)] [∀ i, Algebra.FiniteType K (C i)]
    (φ : (i : ι) → B →ₐ[K] C i) (hC : ∀ i, ringKrullDim (C i) ≤ d)
    (h : ∀ (E : Type v) [Field E] [IsAlgClosed E] [Algebra K E] (f : B →ₐ[K] E),
      ∃ (i : ι) (g : C i →ₐ[K] E), g.comp (φ i) = f) : ringKrullDim B ≤ d := by
  refine ringKrullDim_le_of_forall_exists_intermediateField (K := K) fun E _ _ _ f ↦ ?_
  obtain ⟨i, g, rfl⟩ := h E f
  obtain ⟨T, hT, hg⟩ := exists_intermediateField_of_ringKrullDim_le (hC i) g
  exact ⟨T, hT, fun b ↦ hg ((φ i) b)⟩

end TauCeti
