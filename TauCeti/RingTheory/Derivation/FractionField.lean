/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Derivations of a field of fractions from homomorphisms to the dual numbers

Let `k` be a commutative semiring, `A` a `k`-algebra that is a ring, not necessarily commutative,
and `α : A → F` a `k`-algebra homomorphism to a field such that every element of `F` is a quotient
of two values of `α`. A homomorphism `β : A → F[ε]` that is `α` modulo `ε` and kills the kernel of
`α` has the form `q ↦ α q + ε D (α q)` for a `k`-derivation `D` of `F`.

If `A` is a polynomial ring over a field `k`, then `α` is given by a family `a` of elements that
generates `F` as a field over `k`, and `β` is given by a family `a + ε b` that satisfies all
polynomial relations of `a`. The derivation `D` then maps `a` to `b`.

## Main results

* `AlgHom.exists_derivation_apply_eq_snd_of_ker_le`: the derivation of `F` attached to `β`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.8 (derivations and
  differentials).
-/

public section

open TrivSqZeroExt

/-- **A homomorphism to the dual numbers induces a derivation of the field of fractions.** Let `k`
be a commutative semiring, `A` a ring that is a `k`-algebra, not necessarily commutative, and
`α : A → F` a homomorphism of `k`-algebras to a field `F` in which every element is a quotient
`α r / α s`. Let `β : A → F[ε]` be a homomorphism of `k`-algebras whose first component is `α` and
whose kernel contains the kernel of `α`. Then some `k`-derivation `D` of `F` satisfies
`D (α q) = (β q).snd` for all `q`. -/
theorem AlgHom.exists_derivation_apply_eq_snd_of_ker_le {k A F : Type*} [CommSemiring k] [Ring A]
    [Field F] [Algebra k A] [Algebra k F] (α : A →ₐ[k] F) (β : A →ₐ[k] DualNumber F)
    (hfst : (fstHom k F F).comp β = α)
    (hker : RingHom.ker (α : A →+* F) ≤ RingHom.ker (β : A →+* DualNumber F))
    (hfrac : ∀ z : F, ∃ r s, z = α r / α s) :
    ∃ D : Derivation k F F, ∀ q, D (α q) = (β q).snd := by
  have hβfst (q : A) : (β q).fst = α q := by rw [← hfst, AlgHom.comp_apply, fstHom_apply]
  -- `F` is the field of fractions of the range of `α`
  let R := (α : A →+* F).range
  let f : A →+* R := (α : A →+* F).rangeRestrict
  have hsurj : Function.Surjective f := (α : A →+* F).rangeRestrict_surjective
  have hf (q : A) : algebraMap R F (f q) = α q := by
    rw [Algebra.algebraMap_ofSubring, Subring.subtype_apply, RingHom.coe_rangeRestrict,
      RingHom.coe_coe]
  have : IsFractionRing R F := .of_field _ _ fun z ↦ by
    obtain ⟨r, s, hz⟩ := hfrac z
    exact ⟨f r, f s, by rw [hf, hf, hz]⟩
  -- `β` descends to this range, because it kills the kernel of `α`, and then extends to `F`
  let γ : R →+* DualNumber F :=
    f.liftOfSurjective hsurj ⟨β, (α : A →+* F).ker_rangeRestrict.trans_le hker⟩
  have hγ (q : A) : γ (f q) = β q := f.liftOfSurjective_comp_apply hsurj _ q
  have hunit (y : nonZeroDivisors R) : IsUnit (γ y) := by
    obtain ⟨q, hq⟩ := hsurj y
    rw [← hq, hγ, isUnit_iff_isUnit_fst, hβfst, ← hf, hq]
    exact IsLocalization.map_units F y
  have hlift (q : A) : IsLocalization.lift hunit (α q) = β q := by
    rw [← hf, IsLocalization.lift_eq, hγ]
  let δ : F →ₐ[k] DualNumber F :=
    { IsLocalization.lift hunit with
      commutes' r := by
        simpa only [AlgHom.commutes, RingHom.toFun_eq_coe] using hlift (algebraMap k A r) }
  have hδ (q : A) : δ (α q) = β q := by simpa only [δ, AlgHom.coe_mk] using hlift q
  have hδfst : (fstHom k F F).comp δ = IsScalarTower.toAlgHom k F F := AlgHom.ext fun z ↦ by
    obtain ⟨r, s, rfl⟩ := hfrac z
    simp only [map_div₀, AlgHom.comp_apply, hδ, fstHom_apply, hβfst, IsScalarTower.toAlgHom_apply,
      Algebra.algebraMap_self_apply]
  refine ⟨(TauCeti.derivationToTrivSqZeroExtEquivLift k F F).symm ⟨δ, hδfst⟩, fun q ↦ ?_⟩
  rw [TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply, hδ]
