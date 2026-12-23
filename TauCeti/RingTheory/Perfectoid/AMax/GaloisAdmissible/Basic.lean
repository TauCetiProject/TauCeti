/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Admissible
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Action
public import TauCeti.RepresentationTheory.RestrictScalars

/-!
# Admissibility over the localized period ring

A representation read in the local Galois group through `j` is **`B_max`-admissible** when
its invariant periods span the tensor product over `B_max`. It is **potentially
`B_max`-admissible** when the periods fixed by the elements with `j g` near the identity span.
These auxiliary predicates are the localized period-ring conditions used for the local data.

## Provenance

Adapted from `src/Lib/PadicHodge/Crystalline/Basic.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

attribute [local instance] tiltWittAlgebra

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
    change (∀ g, TensorProduct.map (frobGal ℓ 0 (j g)).toLinearMap (ρ g) x = x) ↔
      x ∈ ρ.periodInvariants (BMax ℓ) ℤ_[ℓ]
    rw [Representation.mem_periodInvariants_iff]
    exact forall_congr' fun g ↦ Iff.of_eq
      (congrArg (· = x) (periodAction_bMaxAction_apply j ρ g x).symm)
  rw [h]
  exact (Perfectoid.maxAdmissible_iff_periodComparison_surjective _ ht[ℓ] j (ρ := ρ)).trans
    (ρ.periodComparison_surjective_iff_span_eq_top (BMax ℓ) ℤ_[ℓ])

section Coefficients

variable {R : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] [Module R V] [IsScalarTower ℤ_[ℓ] R V]

variable (ℓ V) in
/-- The coefficient action of `R` on `B_max ⊗ V`, through `V`. -/
def coeffEnd : R →+* Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V) :=
  (Module.End.baseChangeHom ℤ_[ℓ] (BMax ℓ) V).toRingHom.comp
    (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] V).toRingHom

-- Not a `simp` lemma: `BMax ℓ` is reducible, so the discrimination tree key of the left side
-- unfolds it and has more than a million entries.
theorem coeffEnd_tmul (a : R) (b : BMax ℓ) (v : V) :
    coeffEnd ℓ V a (b ⊗ₜ[ℤ_[ℓ]] v) = b ⊗ₜ[ℤ_[ℓ]] (a • v) :=
  (rfl)

/-- The coefficients commute with the operators `f ⊗ ρ g` of an `R`-linear representation `ρ`. -/
theorem map_restrictScalars_coeffEnd (ρ : Representation R Γ V) (f : BMax ℓ →ₗ[ℤ_[ℓ]] BMax ℓ)
    (g : Γ) (a : R) (x : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    TensorProduct.map f (ρ.restrictScalars ℤ_[ℓ] g) (coeffEnd ℓ V a x) =
      coeffEnd ℓ V a (TensorProduct.map f (ρ.restrictScalars ℤ_[ℓ] g) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [coeffEnd_tmul, TensorProduct.map_tmul, Representation.restrictScalars_apply,
      map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Coefficients

end TauCeti.GaloisRep
