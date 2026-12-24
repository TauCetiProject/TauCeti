/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Admissible
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Action

/-!
# Crystalline representations and admissibility over the localized period ring

A representation `ρ` of `Γ` on a `ℤ_ℓ`-module `V`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` through `j`, is
**crystalline** (`TauCeti.GaloisRep.IsCrystalline`) when it is admissible for the period ring
`B_max` in Fontaine's sense: the comparison map `B_max ⊗ (B_max ⊗ V)^Γ → B_max ⊗ V` is surjective.
The comparison map here is a tensor product over `ℤ_ℓ`, not over `B_max^Γ`, so it is not injective
in general, and surjectivity is the whole condition. The auxiliary predicates
`TauCeti.GaloisRep.IsMaxAdmissible` (main's `Perfectoid.MaxAdmissible`) and
`TauCeti.GaloisRep.IsPotentiallyMaxAdmissible` say that the periods, or the periods fixed by the
`g` with `j g` near `1`, span `B_max ⊗ V`; the first is a criterion for crystallinity
(`TauCeti.GaloisRep.isCrystalline_iff_span_eq_top`).

Crystallinity is defined here with the period ring `B_max` of main; the classical definition uses
`B_cris`. That the two give the same notion for finite-dimensional representations over `ℚ_ℓ` is a
theorem of Fontaine's theory, which is not proved here, and no reference for it was checked.

## Main definitions

* `TauCeti.GaloisRep.IsCrystalline j ρ`: the comparison map of `ρ` for `B_max` is surjective.
* `TauCeti.GaloisRep.IsMaxAdmissible j ρ`, `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible j ρ`: the
  periods, or the periods fixed near `1`, span `B_max ⊗ V`.

## Main results

* `TauCeti.GaloisRep.isCrystalline_iff_span_eq_top`: **the `B_max` criterion**, `ρ` is crystalline
  if and only if its periods span `B_max ⊗ V`.
* `TauCeti.GaloisRep.isCrystalline_comp_iff`: crystallinity does not change along a surjective
  homomorphism of groups acting.
* `TauCeti.GaloisRep.isCrystalline_trivial`: the trivial representation is crystalline.

## Provenance

Adapted from `src/Lib/PadicHodge/Crystalline/Basic.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology
open scoped TauCeti.Perfectoid.ACris

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

local notation "ht[" p "]" => PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
  (isPrimitiveRootSystem_periodRootSystem p)

/-- `ρ`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` through `j`, is **`B_max`-admissible**: the
`B_max`-periods of `ρ`, the elements of `B_max ⊗ V` fixed by every `j g ⊗ ρ g`, span `B_max ⊗ V`
over `B_max`, that is, the comparison map of `ρ` for `B_max` is surjective. -/
abbrev IsMaxAdmissible (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (ρ : Representation ℤ_[ℓ] Γ V) : Prop :=
  Perfectoid.MaxAdmissible _ ht[ℓ] j ρ

/-- The **potential periods** of `ρ`: the elements of `B_max ⊗ V` fixed by `j g ⊗ ρ g` for all `g`
with `j g` near `1`. -/
abbrev potentialPeriods (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (ρ : Representation ℤ_[ℓ] Γ V) : Submodule ℤ_[ℓ] (BMax ℓ ⊗[ℤ_[ℓ]] V) :=
  Perfectoid.dPcris _ ht[ℓ] j ρ

/-- The potential periods are the elements of `B_max ⊗ V` fixed by `j g ⊗ ρ g` for all `g` with
`j g` near `1`. -/
theorem mem_potentialPeriods_iff {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
    {ρ : Representation ℤ_[ℓ] Γ V} {x : BMax ℓ ⊗[ℤ_[ℓ]] V} :
    x ∈ potentialPeriods j ρ ↔ ∀ᶠ g in (𝓝 1).comap j,
      TensorProduct.map (frobGal ℓ 0 (j g)).toLinearMap (ρ g) x = x := by
  simp only [← periodAction_bMaxAction_apply]
  exact Perfectoid.mem_dPcris_iff _ ht[ℓ] j (ρ := ρ) (x := x)

/-- `ρ` is **potentially `B_max`-admissible**: its potential periods span `B_max ⊗ V` over
`B_max`, that is, the comparison map of `ρ` for `B_max` along the `g` with `j g` near `1` is
surjective. -/
abbrev IsPotentiallyMaxAdmissible (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (ρ : Representation ℤ_[ℓ] Γ V) : Prop :=
  Perfectoid.PotentiallyMaxAdmissible _ ht[ℓ] j ρ

/-- Express potential admissibility directly through period comparison near the identity. -/
theorem isPotentiallyMaxAdmissible_iff_periodComparisonFilter
    (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V) :
    let := bMaxAction j
    have := smulCommClass_bMaxAction j
    IsPotentiallyMaxAdmissible j ρ ↔
      Function.Surjective (ρ.periodComparisonFilter (BMax ℓ) ℤ_[ℓ] ((𝓝 1).comap j)) :=
  (Perfectoid.potentiallyMaxAdmissible_iff_maxAdmissibleAlong _ ht[ℓ] j).trans
    (Perfectoid.maxAdmissibleAlong_iff_periodComparisonFilter_surjective _ ht[ℓ] j
      (ρ := ρ) (l := (𝓝 1).comap j))

/-- `ρ` is potentially `B_max`-admissible if and only if its potential periods span `B_max ⊗ V`. -/
theorem isPotentiallyMaxAdmissible_iff_span_eq_top
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation ℤ_[ℓ] Γ V} :
    IsPotentiallyMaxAdmissible j ρ ↔
      Submodule.span (BMax ℓ) (potentialPeriods j ρ : Set (BMax ℓ ⊗[ℤ_[ℓ]] V)) = ⊤ :=
  Perfectoid.potentiallyMaxAdmissible_iff_span_dPcris_eq_top _ ht[ℓ] j

/-- A `B_max`-admissible representation is potentially `B_max`-admissible. -/
theorem IsMaxAdmissible.isPotentiallyMaxAdmissible
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation ℤ_[ℓ] Γ V}
    (h : IsMaxAdmissible j ρ) : IsPotentiallyMaxAdmissible j ρ :=
  Perfectoid.MaxAdmissible.potentiallyMaxAdmissible h

/-- The trivial representation is `B_max`-admissible: the `1 ⊗ v` are periods, and they span. -/
theorem isMaxAdmissible_trivial (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) :
    IsMaxAdmissible j (Representation.trivial ℤ_[ℓ] Γ V) := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  exact (Perfectoid.maxAdmissible_iff_periodComparison_surjective _ ht[ℓ] j
    (ρ := Representation.trivial ℤ_[ℓ] Γ V)).2
    (Representation.periodComparison_surjective_trivial (BMax ℓ) ℤ_[ℓ])

/-- `ρ`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` through `j`, is **crystalline**: it is admissible for the
period ring `B_max`, that is, Fontaine's comparison map `B_max ⊗ (B_max ⊗ V)^Γ → B_max ⊗ V` is
surjective. The tensor product is over `ℤ_ℓ` rather than `B_max^Γ`, so the map is not injective in
general: for the trivial representation of `Gal(ℚ_ℓᵃˡᵍ/L)`, `L` unramified of degree `2` over `ℚ_ℓ`,
it is multiplication `B_max ⊗ L → B_max`. The classical definition uses `B_cris` instead of
`B_max`; that the two agree for finite-dimensional representations over `ℚ_ℓ` is not proved here,
and no reference for it was checked. -/
def IsCrystalline (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (ρ : Representation ℤ_[ℓ] Γ V) : Prop :=
  letI := bMaxAction j
  haveI := smulCommClass_bMaxAction j
  Function.Surjective (ρ.periodComparison (BMax ℓ) ℤ_[ℓ])

/-- `ρ` is crystalline if and only if it is `B_max`-admissible. -/
theorem isCrystalline_iff_isMaxAdmissible {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
    {ρ : Representation ℤ_[ℓ] Γ V} : IsCrystalline j ρ ↔ IsMaxAdmissible j ρ := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  exact (Perfectoid.maxAdmissible_iff_periodComparison_surjective _ ht[ℓ] j (ρ := ρ)).symm

/-- A crystalline representation is `B_max`-admissible. -/
theorem IsCrystalline.isMaxAdmissible {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
    {ρ : Representation ℤ_[ℓ] Γ V} (h : IsCrystalline j ρ) : IsMaxAdmissible j ρ :=
  isCrystalline_iff_isMaxAdmissible.1 h

/-- A crystalline representation is potentially `B_max`-admissible. -/
theorem IsCrystalline.isPotentiallyMaxAdmissible
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation ℤ_[ℓ] Γ V}
    (h : IsCrystalline j ρ) : IsPotentiallyMaxAdmissible j ρ :=
  h.isMaxAdmissible.isPotentiallyMaxAdmissible

/-- The trivial representation is crystalline. -/
theorem isCrystalline_trivial (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) :
    IsCrystalline j (Representation.trivial ℤ_[ℓ] Γ V) :=
  isCrystalline_iff_isMaxAdmissible.2 (isMaxAdmissible_trivial j)

/-- Crystallinity does not change along a surjective homomorphism `φ : Γ' → Γ`: both actions have
the same invariant periods. -/
theorem isCrystalline_comp_iff {Γ' : Type*} [Monoid Γ']
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation ℤ_[ℓ] Γ V} (φ : Γ' →* Γ)
    (hφ : Function.Surjective φ) :
    IsCrystalline (j.comp φ) (ρ.comp φ) ↔ IsCrystalline j ρ := by
  -- the comparison map only depends on the submodule of invariant periods
  have key (S₁ S₂ : Submodule ℤ_[ℓ] (BMax ℓ ⊗[ℤ_[ℓ]] V)) (h : S₁ = S₂) :
      Function.Surjective (S₁.subtype.liftBaseChange (BMax ℓ)) ↔
        Function.Surjective (S₂.subtype.liftBaseChange (BMax ℓ)) := by
    subst h
    rfl
  have hS : (letI := bMaxAction (j.comp φ)
      haveI := smulCommClass_bMaxAction (j.comp φ)
      Representation.periodInvariants (ρ := ρ.comp φ) (BMax ℓ) ℤ_[ℓ]) =
      (letI := bMaxAction j
      haveI := smulCommClass_bMaxAction j
      ρ.periodInvariants (BMax ℓ) ℤ_[ℓ]) := by
    ext x
    simp only [Representation.mem_periodInvariants_iff, periodAction_bMaxAction_apply,
      MonoidHom.comp_apply]
    exact ⟨fun h g ↦ by obtain ⟨g', rfl⟩ := hφ g; exact h g', fun h g' ↦ h (φ g')⟩
  dsimp only [IsCrystalline]
  rw [Representation.periodComparison_def, Representation.periodComparison_def]
  exact key _ _ hS

/-- `ρ` is `B_max`-admissible if and only if the elements of `B_max ⊗ V` fixed by every
`j g ⊗ ρ g` span it. -/
theorem isMaxAdmissible_iff_span_eq_top
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation ℤ_[ℓ] Γ V} :
    IsMaxAdmissible j ρ ↔
      Submodule.span (BMax ℓ) {x : BMax ℓ ⊗[ℤ_[ℓ]] V |
        ∀ g, TensorProduct.map (frobGal ℓ 0 (j g)).toLinearMap (ρ g) x = x} = ⊤ := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  have h : {x : BMax ℓ ⊗[ℤ_[ℓ]] V |
      ∀ g, TensorProduct.map (frobGal ℓ 0 (j g)).toLinearMap (ρ g) x = x} =
        (ρ.periodInvariants (BMax ℓ) ℤ_[ℓ] : Set (BMax ℓ ⊗[ℤ_[ℓ]] V)) := by
    apply Set.ext
    intro x
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, Representation.mem_periodInvariants_iff]
    exact forall_congr' fun g ↦ Iff.of_eq
      (congrArg (· = x) (periodAction_bMaxAction_apply j ρ g x).symm)
  rw [h]
  exact (Perfectoid.maxAdmissible_iff_periodComparison_surjective _ ht[ℓ] j (ρ := ρ)).trans
    (ρ.periodComparison_surjective_iff_span_eq_top (BMax ℓ) ℤ_[ℓ])

/-- **The `B_max` criterion.** `ρ` is crystalline if and only if the elements of `B_max ⊗ V` fixed
by every `j g ⊗ ρ g` span it. -/
theorem isCrystalline_iff_span_eq_top
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation ℤ_[ℓ] Γ V} :
    IsCrystalline j ρ ↔
      Submodule.span (BMax ℓ) {x : BMax ℓ ⊗[ℤ_[ℓ]] V |
        ∀ g, TensorProduct.map (frobGal ℓ 0 (j g)).toLinearMap (ρ g) x = x} = ⊤ :=
  isCrystalline_iff_isMaxAdmissible.trans isMaxAdmissible_iff_span_eq_top

end TauCeti.GaloisRep
