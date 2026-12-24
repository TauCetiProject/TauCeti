/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Basic

/-!
# Potential crystallinity and `B_max`-admissibility over one finite extension

Let `ρ` be an `R`-linear representation of `Γ` on `V`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` through `j`, where
`R` is a `ℤ_ℓ`-algebra. Potential `B_max`-admissibility
(`TauCeti.GaloisRep.IsPotentiallyMaxAdmissible`) asks that the elements of `B_max ⊗ V` fixed near
`1` span; for a general `V` the neighbourhoods need not have a common member. If `V` is finitely
generated over `R`, for example finite-dimensional over `ℚ_ℓᵃˡᵍ`, they do: the periods are stable
under `R`, so the finitely many periods that generate the images of the generators of `V` suffice.

## Main definitions

* `TauCeti.GaloisRep.IsPotentiallyCrystalline`: `ρ` is crystalline after restriction to the inverse
  image of `Gal(ℚ_ℓᵃˡᵍ/L)` for one finite extension `L` of `ℚ_ℓ`.

## Main results

* `TauCeti.GaloisRep.IsPotentiallyCrystalline.isPotentiallyMaxAdmissible`: a potentially
  crystalline representation is potentially `B_max`-admissible.
* `TauCeti.GaloisRep.IsCrystalline.isPotentiallyCrystalline`: a crystalline representation is
  potentially crystalline.
* `TauCeti.GaloisRep.isPotentiallyMaxAdmissible_iff_exists_finiteDimensional`: if `V` is finitely
  generated over `R`, then `ρ` is potentially `B_max`-admissible if and only if it is
  `B_max`-admissible over one finite extension of `ℚ_ℓ`.
* `TauCeti.GaloisRep.isPotentiallyCrystalline_iff_isPotentiallyMaxAdmissible`: if `V` is finitely
  generated over `R`, potential crystallinity is potential `B_max`-admissibility.

-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology Filter
open scoped TauCeti.Perfectoid.ACris

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

/-- The open subgroups `Gal(ℚ_ℓᵃˡᵍ/L)`, for `L` finite over `ℚ_ℓ`, pulled back along `j`, form a
basis of the neighbourhoods of `1`. -/
private theorem hasBasis_comap_nhds_one (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) :
    ((𝓝 1).comap j).HasBasis
      (fun L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦ FiniteDimensional ℚ_[ℓ] L)
      (fun L ↦ ((L.fixingSubgroup.comap j : Subgroup Γ) : Set Γ)) :=
  (show (𝓝 (1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)).HasBasis
      (fun L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦ FiniteDimensional ℚ_[ℓ] L)
      (fun L ↦ (L.fixingSubgroup : Set (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))) from
    ⟨fun U ↦ krullTopology_mem_nhds_one_iff _ _ U⟩).comap j

/-- `B_max`-admissibility of the restriction to the inverse image of `Gal(ℚ_ℓᵃˡᵍ/L)` is
surjectivity of the comparison map along the principal filter of that subgroup. -/
private theorem isMaxAdmissible_comp_fixingSubgroup_iff
    (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) :
    letI := bMaxAction j
    haveI := smulCommClass_bMaxAction j
    IsMaxAdmissible (j.comp (L.fixingSubgroup.comap j).subtype)
        (ρ.comp (L.fixingSubgroup.comap j).subtype) ↔
      Function.Surjective (ρ.periodComparisonFilter (BMax ℓ) ℤ_[ℓ]
        (𝓟 ((L.fixingSubgroup.comap j : Subgroup Γ) : Set Γ))) := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  rw [IsMaxAdmissible, Perfectoid.maxAdmissible_iff_maxAdmissibleAlong_top,
    Perfectoid.maxAdmissibleAlong_comp_iff, Filter.map_top, Subgroup.coe_subtype,
    Subtype.range_coe]
  exact Perfectoid.maxAdmissibleAlong_iff_periodComparisonFilter_surjective _
    (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
      (isPrimitiveRootSystem_periodRootSystem ℓ)) j

/-- `ρ`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` through `j`, is **potentially crystalline**: for one finite
extension `L` of `ℚ_ℓ` in `ℚ_ℓᵃˡᵍ`, its restriction to the inverse image of `Gal(ℚ_ℓᵃˡᵍ/L)` is
crystalline (`TauCeti.GaloisRep.IsCrystalline`). -/
def IsPotentiallyCrystalline (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (ρ : Representation ℤ_[ℓ] Γ V) : Prop :=
  ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] L ∧
    IsCrystalline (j.comp (L.fixingSubgroup.comap j).subtype)
      (ρ.comp (L.fixingSubgroup.comap j).subtype)

/-- Restate the definition of `IsPotentiallyCrystalline`. -/
theorem isPotentiallyCrystalline_iff {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
    {ρ : Representation ℤ_[ℓ] Γ V} : IsPotentiallyCrystalline j ρ ↔
      ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] L ∧
        IsCrystalline (j.comp (L.fixingSubgroup.comap j).subtype)
          (ρ.comp (L.fixingSubgroup.comap j).subtype) :=
  Iff.rfl

/-- A potentially crystalline representation is potentially `B_max`-admissible. -/
theorem IsPotentiallyCrystalline.isPotentiallyMaxAdmissible
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation ℤ_[ℓ] Γ V}
    (h : IsPotentiallyCrystalline j ρ) : IsPotentiallyMaxAdmissible j ρ := by
  obtain ⟨L, hL, hc⟩ := h
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  refine (isPotentiallyMaxAdmissible_iff_periodComparisonFilter j ρ).2 ?_
  exact ρ.periodComparisonFilter_surjective_of_le
    (le_principal_iff.2 ((hasBasis_comap_nhds_one j).mem_of_mem hL))
    ((isMaxAdmissible_comp_fixingSubgroup_iff j ρ L).1 hc.isMaxAdmissible)

/-- A crystalline representation is potentially crystalline, with `L = ℚ_ℓ`. -/
theorem IsCrystalline.isPotentiallyCrystalline
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation ℤ_[ℓ] Γ V}
    (h : IsCrystalline j ρ) : IsPotentiallyCrystalline j ρ := by
  have hs : Function.Surjective ((⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)).fixingSubgroup.comap
      j).subtype := fun g ↦ ⟨⟨g, by simp [IntermediateField.fixingSubgroup_bot]⟩, rfl⟩
  exact ⟨⊥, inferInstance, (isCrystalline_comp_iff _ hs).2 h⟩

variable {R : Type*} [Semiring R] [Algebra ℤ_[ℓ] R] [Module R V] [IsScalarTower ℤ_[ℓ] R V]

/-- **One finite extension.** Let `V` be finitely generated over a ring `R` of scalars commuting
with the action, for example a finite-dimensional representation over `ℚ_ℓᵃˡᵍ`. Then `ρ` is
potentially `B_max`-admissible if and only if, for one finite extension `L` of `ℚ_ℓ` in `ℚ_ℓᵃˡᵍ`,
its restriction to the inverse image of `Gal(ℚ_ℓᵃˡᵍ/L)` is `B_max`-admissible. -/
theorem isPotentiallyMaxAdmissible_iff_exists_finiteDimensional [Module.Finite R V]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation R Γ V} :
    IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]) ↔
      ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] L ∧
        IsMaxAdmissible (j.comp (L.fixingSubgroup.comap j).subtype)
          ((ρ.restrictScalars ℤ_[ℓ]).comp (L.fixingSubgroup.comap j).subtype) := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  refine (isPotentiallyMaxAdmissible_iff_periodComparisonFilter j _).trans ?_
  rw [ρ.periodComparisonFilter_surjective_iff_exists_principal_of_hasBasis (BMax ℓ) ℤ_[ℓ]
      (hasBasis_comap_nhds_one j)]
  exact exists_congr fun L ↦ and_congr_right fun _ ↦
    (isMaxAdmissible_comp_fixingSubgroup_iff j (ρ.restrictScalars ℤ_[ℓ]) L).symm

/-- **The `B_max` criterion for potential crystallinity.** If `V` is finitely generated over `R`,
then `ρ` is potentially crystalline if and only if the periods fixed by the `g` with `j g` near `1`
span `B_max ⊗ V`. -/
theorem isPotentiallyCrystalline_iff_isPotentiallyMaxAdmissible [Module.Finite R V]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation R Γ V} :
    IsPotentiallyCrystalline j (ρ.restrictScalars ℤ_[ℓ]) ↔
      IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]) :=
  (isPotentiallyMaxAdmissible_iff_exists_finiteDimensional.trans
    (exists_congr fun _ ↦ and_congr_right fun _ ↦ isCrystalline_iff_isMaxAdmissible.symm)).symm

end TauCeti.GaloisRep
