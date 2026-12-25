/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.CharTwist
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Normal
import Mathlib.GroupTheory.IndexNormal

/-!
# Corestriction at index two and the twist by the sign character

Let `U` be a subgroup of index two in a profinite group `G`, let `χ : G →ₜ* ℤˣ` be a continuous
character with kernel `U`, and let `M` be a discrete `G`-module with twist `Mᵡ`. Then
`res ∘ cor` for `M`, plus `res ∘ cor` for `Mᵡ`, is multiplication by `2` on `Hⁿ(U, M)`. The
subgroup `U` is open, as the kernel of a continuous character into a discrete group.

## Main results

* `Subgroup.corestriction_comp_res_add_charTwist`: the identity above.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, Proposition 9.5.
-/

public section

open CategoryTheory TauCeti TauCeti.ContinuousCohomology TauCeti.ContCohomology

universe u

namespace Subgroup

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (U : Subgroup G) (χ : G →ₜ* ℤˣ)
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **Restriction of the two corestrictions at index two.** Let `U` be a subgroup of index two
and `χ` a continuous character with kernel `U`, so that `U` is open. Then `res ∘ cor` for `M`,
plus `res ∘ cor` for the twist `Mᵡ` read through `charTwistCohomologyIso`, is multiplication by
`2` on `Hⁿ(U, M)`. -/
theorem corestriction_comp_res_add_charTwist (hU2 : U.index = 2) (hχ : ∀ g, χ g = 1 ↔ g ∈ U)
    (n : ℕ) :
    letI : U.FiniteIndex := ⟨by omega⟩
    have hU : IsOpen (U : Set G) :=
      (Set.ext hχ : χ ⁻¹' {1} = U) ▸ (isOpen_discrete {1}).preimage χ.continuous
    (corestriction U M hU n ≫ res U (ofDiscreteModule ℤ G M) n :
        continuousCohomology n (ofDiscreteModule ℤ U M) ⟶
          continuousCohomology n (ofDiscreteModule ℤ U M)) +
      (U.charTwistCohomologyIso χ M (fun u hu => (hχ u).2 hu) n).inv ≫
        (corestriction U (χ.CharTwist M) hU n ≫
          res U (ofDiscreteModule ℤ G (χ.CharTwist M)) n) ≫
        (U.charTwistCohomologyIso χ M (fun u hu => (hχ u).2 hu) n).hom =
      2 • 𝟙 _ := by
  have : U.FiniteIndex := ⟨by omega⟩
  have hU : IsOpen (U : Set G) :=
    (Set.ext hχ : χ ⁻¹' {1} = U) ▸ (isOpen_discrete {1}).preimage χ.continuous
  have := Subgroup.normal_of_index_eq_two hU2
  obtain ⟨s, hs, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hU2
  have hχs := (Int.units_eq_one_or (χ s)).resolve_left (mt (hχ s).1 hs)
  have ht := U.indexTwoTransversal_mk hU2 hs
  refine (congrArg₂ (· + (U.charTwistCohomologyIso χ M (fun u hu => (hχ u).2 hu) n).inv ≫ · ≫
      (U.charTwistCohomologyIso χ M (fun u hu => (hχ u).2 hu) n).hom)
    (corestriction_comp_res_eq_sum_conjNormalMap U M hU _ ht n)
    (corestriction_comp_res_eq_sum_conjNormalMap U (χ.CharTwist M) hU _ ht n)).trans ?_
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, conjNormalMap_charTwist,
    Preadditive.comp_zsmul, Iso.inv_hom_id_assoc]
  rw [← Finset.sum_add_distrib, sum_quotient_eq_add_of_index_two hU2 hs,
    Subgroup.indexTwoTransversal_mk_one, Subgroup.indexTwoTransversal_of_ne s
      (mk_ne_mk_one_of_notMem hs)]
  simp [hχs, two_smul]

end Subgroup
