/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Existence

/-!
# The slope decomposition over the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, and `σ` the arithmetic Frobenius of `Breve E`. The ring of integers of `Breve E` is a
complete discrete valuation ring with algebraically closed residue field, and every uniformizer `π`
of `E` is a uniformizer of it, fixed by `σ`. So the results of
`TauCeti.RingTheory.Isocrystal.SlopeSpace.Existence` apply: every isocrystal over `Breve E` is the
direct sum of its slope spaces, which do not depend on `π`. This holds in both characteristics.

## Main results

* `TauCeti.MaxUnramifiedCompletion.iSup_slopeSpace_eq_top`: the slope spaces of a
  finite-dimensional isocrystal span.
* `TauCeti.MaxUnramifiedCompletion.isInternal_slopeSpace`: if the slope spaces span, in finite or
  infinite dimension, then the space is their internal direct sum.
* `TauCeti.MaxUnramifiedCompletion.slopeSpace_eq_of_irreducible`: the slope spaces do not depend on
  the uniformizer.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §3.
-/

public section

open ValuativeRel

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π ϖ : 𝒪[E]}

/-- **The slope spaces of an isocrystal over `Breve E` span.** Let `π` be a uniformizer of the
nonarchimedean local field `E`. The slope spaces of an injective endomorphism of a
finite-dimensional `Breve E`-vector space which is semilinear for the arithmetic Frobenius span
it. -/
theorem iSup_slopeSpace_eq_top (hπ : Irreducible π) {V : Type*} [AddCommGroup V]
    [Module (Breve E) V] [FiniteDimensional (Breve E) V]
    {Φ : V →ₛₗ[(frobenius E : Breve E →+* Breve E)] V} (hΦ : Function.Injective Φ) :
    ⨆ q, Φ.slopeSpace (algebraMap E (Breve E) π) q = ⊤ := by
  have := breveIsDiscreteValuationRing E
  have := breveIsAdicComplete E
  obtain ⟨p, f, hp, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  have : Fact p.Prime := ⟨hp⟩
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply]
  exact LinearMap.iSup_slopeSpace_eq_top (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (σ := (frobenius E : Breve E →+* Breve E))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ
    hπ.algebraMap_integer_breve (by simp) hΦ

variable {V : Type*} [AddCommMonoid V] [Module (Breve E) V]
  {Φ : V →ₛₗ[(frobenius E : Breve E →+* Breve E)] V}

/-- **The slope decomposition over `Breve E`.** If the slope spaces of an endomorphism of `V` which
is semilinear for the arithmetic Frobenius span `V`, then `V` is their internal direct sum. -/
theorem isInternal_slopeSpace (hπ : Irreducible π)
    (h : ⨆ q, Φ.slopeSpace (algebraMap E (Breve E) π) q = ⊤) :
    DirectSum.IsInternal (Φ.slopeSpace (algebraMap E (Breve E) π)) := by
  have := breveIsDiscreteValuationRing E
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply] at h ⊢
  exact LinearMap.isInternal_slopeSpace_of_irreducible (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hπ.algebraMap_integer_breve
    (by simpa using hπ.algebraMap_integer_breve) h

/-- **Slope spaces over `Breve E` do not depend on the uniformizer.** -/
theorem slopeSpace_eq_of_irreducible (hπ : Irreducible π) (hϖ : Irreducible ϖ) (q : ℚ) :
    Φ.slopeSpace (algebraMap E (Breve E) π) q = Φ.slopeSpace (algebraMap E (Breve E) ϖ) q := by
  have := breveIsDiscreteValuationRing E
  have := breveIsAdicComplete E
  obtain ⟨p, f, hp, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  have : Fact p.Prime := ⟨hp⟩
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) ϖ,
    ← Algebra.algebraMap_ofSubsemiring_apply, ← Algebra.algebraMap_ofSubsemiring_apply]
  exact LinearMap.slopeSpace_eq_of_irreducible (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (σ := (frobenius E : Breve E →+* Breve E))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ
    hπ.algebraMap_integer_breve hϖ.algebraMap_integer_breve q

end TauCeti.MaxUnramifiedCompletion
