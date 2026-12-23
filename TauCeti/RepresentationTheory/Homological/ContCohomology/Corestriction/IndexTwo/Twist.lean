/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.CharTwist
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Normal
import Mathlib.GroupTheory.IndexNormal

/-!
# Corestriction at index two and the twist by the sign character

Let `U` be an open subgroup of index two in a profinite group `G`, let `χ : G →ₜ* ℤˣ` be a
character with kernel `U`, and let `M` be a discrete `G`-module with twist `Mᵡ`. Then
`res ∘ cor` for `M`, plus `res ∘ cor` for `Mᵡ`, is multiplication by `2` on `Hⁿ(U, M)`.

## Main results

* `TauCeti.ContinuousCohomology.charTwistCohomologyIso`: `Hⁿ(V, Mᵡ) ≅ Hⁿ(V, M)` when `χ = 1`
  on `V`.
* `TauCeti.ContinuousCohomology.conjNormalMap_charTwist`: under this isomorphism, the conjugation
  `(g)_*` of `Mᵡ` is `χ g` times the conjugation `(g)_*` of `M`.
* `TauCeti.ContinuousCohomology.corestriction_comp_res_add_charTwist`: the identity above.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, Proposition 9.5.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace ContinuousCohomology

open TauCeti.ContCohomology

section Conj

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : Subgroup G) [V.Normal] (χ : G →ₜ* ℤˣ) (M : Type u) [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M]

omit [V.Normal] in
/-- The isomorphism `Hⁿ(V, Mᵡ) ≅ Hⁿ(V, M)` induced by `TauCeti.charTwistIso`, for `χ` trivial on
`V`. -/
noncomputable def charTwistCohomologyIso (hV : ∀ v ∈ V, χ v = 1) (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ V (CharTwist χ M)) ≅
      continuousCohomology n (ofDiscreteModule ℤ V M) :=
  (continuousCohomologyFunctor ℤ V n).mapIso (charTwistIso χ M V hV)

/-- **Conjugation on the twist.** If `χ` is trivial on the normal subgroup `V`, then under
`charTwistCohomologyIso`, the conjugation `(g)_*` of the twist is `χ g` times the conjugation
`(g)_*` of `M`. -/
theorem conjNormalMap_charTwist (hV : ∀ v ∈ V, χ v = 1) (g : G) (n : ℕ) :
    conjNormalMap V (CharTwist χ M) g n ≫ (charTwistCohomologyIso V χ M hV n).hom =
      (χ g : ℤ) • ((charTwistCohomologyIso V χ M hV n).hom ≫ conjNormalMap V M g n) := by
  rw [conjNormalMap_def, conjNormalMap_def]
  refine (map_comp_coeffMap _ _ ((χ g : ℤ) • conjNormalPair V M g)
    (charTwistIso χ M V hV).hom (charTwistIso χ M V hV).hom ?_ n).trans ?_
  · refine TopRep.hom_ext (DFunLike.ext _ _ fun (m : CharTwist χ M) => ?_)
    obtain ⟨m, rfl⟩ := (CharTwist.of χ M).surjective m
    -- `change`: no rewrite lemma applies a composite of `TopRep` morphisms to an element of `Mᵡ`.
    change (χ g : ℤ) • (conjNormalPair V M g).hom
        ((charTwistIso χ M V hV).hom.hom (CharTwist.of χ M m)) =
      (charTwistIso χ M V hV).hom.hom
        ((conjNormalPair V (CharTwist χ M) g).hom (CharTwist.of χ M m))
    refine Eq.trans ?_ (congrArg (charTwistIso χ M V hV).hom.hom
      (conjNormalPair_hom_apply V (CharTwist χ M) g (CharTwist.of χ M m))).symm
    rw [CharTwist.smul_of, charTwistIso_hom_hom_apply, charTwistIso_hom_hom_apply]
    exact congrArg _ (conjNormalPair_hom_apply V M g m)
  · rw [← mapLinearMap_apply, map_zsmul, mapLinearMap_apply]
    exact Preadditive.comp_zsmul _ _ _

end Conj

section IndexTwo

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (U : Subgroup G) (hU : IsOpen (U : Set G)) (χ : G →ₜ* ℤˣ)
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **Restriction of the two corestrictions at index two.** Let `U` be an open subgroup of index
two and `χ` a character with kernel `U`. Then `res ∘ cor` for `M`, plus `res ∘ cor` for the twist
`Mᵡ` read through `charTwistCohomologyIso`, is multiplication by `2` on `Hⁿ(U, M)`. -/
theorem corestriction_comp_res_add_charTwist (hU2 : U.index = 2) (hχ : ∀ g, χ g = 1 ↔ g ∈ U)
    (n : ℕ) :
    letI : U.FiniteIndex := ⟨by omega⟩
    (corestriction U M hU n ≫ res U (ofDiscreteModule ℤ G M) n :
        continuousCohomology n (ofDiscreteModule ℤ U M) ⟶
          continuousCohomology n (ofDiscreteModule ℤ U M)) +
      (charTwistCohomologyIso U χ M (fun u hu => (hχ u).2 hu) n).inv ≫
        (corestriction U (CharTwist χ M) hU n ≫
          res U (ofDiscreteModule ℤ G (CharTwist χ M)) n) ≫
        (charTwistCohomologyIso U χ M (fun u hu => (hχ u).2 hu) n).hom =
      2 • 𝟙 _ := by
  have : U.FiniteIndex := ⟨by omega⟩
  have := Subgroup.normal_of_index_eq_two hU2
  obtain ⟨s, -, hs⟩ := exists_mem_notMem_of_lt
    (lt_top_iff_ne_top.2 fun h => by simp [h] at hU2 : U < ⊤)
  have hχs := (Int.units_eq_one_or (χ s)).resolve_left (mt (hχ s).1 hs)
  have ht := U.indexTwoTransversal_mk hU2 hs
  refine (congrArg₂ (· + (charTwistCohomologyIso U χ M (fun u hu => (hχ u).2 hu) n).inv ≫ · ≫
      (charTwistCohomologyIso U χ M (fun u hu => (hχ u).2 hu) n).hom)
    (corestriction_comp_res_eq_sum_conjNormalMap U M hU _ ht n)
    (corestriction_comp_res_eq_sum_conjNormalMap U (CharTwist χ M) hU _ ht n)).trans ?_
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, conjNormalMap_charTwist,
    Preadditive.comp_zsmul, Iso.inv_hom_id_assoc]
  rw [← Finset.sum_add_distrib, sum_quotient_eq_add_of_index_two hU2 hs,
    Subgroup.indexTwoTransversal_mk_one, Subgroup.indexTwoTransversal_of_ne s
      (mk_ne_mk_one_of_notMem hs)]
  simp [hχs, two_smul]

end IndexTwo

end ContinuousCohomology

end TauCeti
