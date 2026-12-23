/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Basic

import TauCeti.RepresentationTheory.PeriodRing.Filter.SubgroupBasis

/-!
# Potential `B_max`-admissibility over one finite extension

Let `ρ` be an `R`-linear representation of `Γ` on `V`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` through `j`, where
`R` is a commutative `ℤ_ℓ`-algebra. Potential `B_max`-admissibility
(`TauCeti.GaloisRep.IsPotentiallyMaxAdmissible`) asks that the elements of `B_max ⊗ V` fixed near
`1` span; for a general `V` the neighbourhoods need not have a common member. If `V` is finitely
generated over `R`, for example finite-dimensional over `ℚ_ℓᵃˡᵍ`, they do: the periods are stable
under `R`, so the finitely many periods that generate the images of the generators of `V` suffice.

## Main results

* `TauCeti.GaloisRep.isPotentiallyMaxAdmissible_iff_exists_finiteDimensional`: if `V` is finitely
  generated over `R`, then `ρ` is potentially `B_max`-admissible if and only if it is
  `B_max`-admissible over one finite extension of `ℚ_ℓ`.

-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology Filter

attribute [local instance] tiltWittAlgebra

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

variable {R : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] [Module R V] [IsScalarTower ℤ_[ℓ] R V]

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
  let H (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) := L.fixingSubgroup.comap j
  have hb : (𝓝 (1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)).HasBasis
      (fun L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦ FiniteDimensional ℚ_[ℓ] L)
      (fun L ↦ (L.fixingSubgroup : Set (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))) :=
    ⟨fun U ↦ krullTopology_mem_nhds_one_iff _ _ U⟩
  have hb' : ((𝓝 1).comap j).HasBasis
      (fun L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦ FiniteDimensional ℚ_[ℓ] L)
      (fun L ↦ (H L : Set Γ)) := hb.comap j
  have hcomparison : IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]) ↔
      Function.Surjective ((ρ.restrictScalars ℤ_[ℓ]).periodComparisonFilter
        (BMax ℓ) ℤ_[ℓ] ((𝓝 1).comap j)) :=
    isPotentiallyMaxAdmissible_iff_periodComparisonFilter j (ρ.restrictScalars ℤ_[ℓ])
  rw [hcomparison,
    ρ.periodComparisonFilter_surjective_iff_exists_principal_of_hasBasis (BMax ℓ) ℤ_[ℓ] hb']
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ ?_
  rw [Representation.periodComparisonFilter_surjective_iff_span_eq_top,
    isMaxAdmissible_iff_span_eq_top]
  have hsets :
      ((ρ.restrictScalars ℤ_[ℓ]).periodInvariantsFilter (BMax ℓ) ℤ_[ℓ] (𝓟 (H L : Set Γ)) :
        Set (BMax ℓ ⊗[ℤ_[ℓ]] V)) =
        {d : BMax ℓ ⊗[ℤ_[ℓ]] V | ∀ g : H L,
          TensorProduct.map (frobGal ℓ 0 (j g.val)).toLinearMap
            (ρ.restrictScalars ℤ_[ℓ] g.val) d = d} := by
    apply Set.ext
    intro d
    rw [SetLike.mem_coe, Representation.mem_periodInvariantsFilter_iff]
    simp only [Filter.Eventually, Filter.mem_principal, Set.subset_def, Set.mem_ofPred_eq]
    constructor
    · intro hd g
      exact (periodAction_bMaxAction_apply j (ρ.restrictScalars ℤ_[ℓ]) g.val d).symm.trans
        (hd g.val g.property)
    · intro hd g hg
      exact (periodAction_bMaxAction_apply j (ρ.restrictScalars ℤ_[ℓ]) g d).trans (hd ⟨g, hg⟩)
  simp only [hsets, MonoidHom.comp_apply, Subgroup.coe_subtype, H]

end TauCeti.GaloisRep
