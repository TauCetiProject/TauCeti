/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Universally injective ring maps and purely inseparable residue field extensions

Let `B` be an `A`-algebra such that two ring homomorphisms from `B` to a field are equal as soon as
they agree on `A`. Then for every prime `Q` of `B` over a prime `q` of `A` the extension of residue
fields `κ(Q) / κ(q)` is purely inseparable, and `Q` is the only prime of `B` over `q`. The
hypothesis says that `Spec B ⟶ Spec A` is universally injective
(`AlgebraicGeometry.UniversallyInjective.SpecMap_iff`), so these are the statements about rings
behind one implication of `AlgebraicGeometry.tfae_universallyInjective`, for use without schemes.

## Main results

* `Ideal.ResidueField.isPurelyInseparable_of_injective_comp`: the residue field extensions are
  purely inseparable.
* `PrimeSpectrum.comap_injective_of_injective_comp`: the map on prime spectra is injective.

## References

* [Stacks Project, Lemma 29.10.2](https://stacks.math.columbia.edu/tag/01S4), universally injective
  morphisms.
-/

public section

universe u

namespace Ideal.ResidueField

/-- If restriction along `A → B` is injective on ring homomorphisms from `B` to every field, then
the residue field extension `κ(Q) / κ(q)` is purely inseparable for every prime `Q` of `B` over a
prime `q` of `A`. -/
theorem isPurelyInseparable_of_injective_comp {A : Type*} {B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (q : Ideal A) [q.IsPrime] (Q : Ideal B) [Q.IsPrime]
    [Algebra q.ResidueField Q.ResidueField] [IsScalarTower A q.ResidueField Q.ResidueField]
    (h : ∀ (K : Type u) [Field K],
      Function.Injective fun g : B →+* K ↦ g.comp (algebraMap A B)) :
    IsPurelyInseparable q.ResidueField Q.ResidueField := by
  rw [isPurelyInseparable_iff_subsingleton_emb, subsingleton_iff]
  intro σ τ
  refine AlgHom.toRingHom_injective (ringHom_ext (h _ ?_))
  ext a
  have ha : algebraMap B Q.ResidueField (algebraMap A B a) =
      algebraMap q.ResidueField Q.ResidueField (algebraMap A q.ResidueField a) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  simp [ha]

end Ideal.ResidueField

namespace PrimeSpectrum

/-- If restriction along `φ : A →+* B` is injective on ring homomorphisms from `B` to every field,
then `Spec B → Spec A` is injective. -/
theorem comap_injective_of_injective_comp {A : Type*} {B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B)
    (hφ : ∀ (K : Type u) [Field K], Function.Injective fun g : B →+* K ↦ g.comp φ) :
    Function.Injective (PrimeSpectrum.comap φ) := by
  intro Q₁ Q₂ h
  let q := Q₂.asIdeal.comap φ
  have hq : q = Q₁.asIdeal.comap φ := congrArg asIdeal h.symm
  let i₁ : q.ResidueField →+* Q₁.asIdeal.ResidueField := Ideal.ResidueField.map q _ φ hq
  let i₂ : q.ResidueField →+* Q₂.asIdeal.ResidueField := Ideal.ResidueField.map q _ φ rfl
  let j : Q₂.asIdeal.ResidueField →+* AlgebraicClosure Q₂.asIdeal.ResidueField := algebraMap _ _
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra q.ResidueField Q₁.asIdeal.ResidueField := i₁.toAlgebra
  let _ : Algebra q.ResidueField (AlgebraicClosure Q₂.asIdeal.ResidueField) := (j.comp i₂).toAlgebra
  have h₁ (a : A) : i₁ (algebraMap A _ a) = algebraMap B _ (φ a) :=
    Ideal.ResidueField.map_algebraMap q _ φ hq a
  have h₂ (a : A) : i₂ (algebraMap A _ a) = algebraMap B _ (φ a) :=
    Ideal.ResidueField.map_algebraMap q _ φ rfl a
  have : IsScalarTower A q.ResidueField Q₁.asIdeal.ResidueField := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A B Q₁.asIdeal.ResidueField]
    exact (h₁ a).symm
  have : IsPurelyInseparable q.ResidueField Q₁.asIdeal.ResidueField :=
    Ideal.ResidueField.isPurelyInseparable_of_injective_comp q Q₁.asIdeal hφ
  -- `κ(Q₁)` is algebraic over `κ(q)`, so it embeds over `κ(q)` in an algebraic closure of `κ(Q₂)`.
  let σ : Q₁.asIdeal.ResidueField →ₐ[q.ResidueField] AlgebraicClosure Q₂.asIdeal.ResidueField :=
    IsAlgClosed.lift
  have key : σ.toRingHom.comp (algebraMap B _) = j.comp (algebraMap B _) := by
    refine hφ _ (RingHom.ext fun a ↦ ?_)
    calc σ (algebraMap B _ (φ a)) = σ (algebraMap q.ResidueField _ (algebraMap A _ a)) :=
          congrArg σ (h₁ a).symm
      _ = j (i₂ (algebraMap A _ a)) := σ.commutes _
      _ = j (algebraMap B _ (φ a)) := congrArg j (h₂ a)
  ext1
  rw [← Q₁.asIdeal.ker_algebraMap_residueField, ← Q₂.asIdeal.ker_algebraMap_residueField,
    ← RingHom.ker_comp_of_injective _ σ.toRingHom.injective, key,
    RingHom.ker_comp_of_injective _ j.injective]

end PrimeSpectrum
