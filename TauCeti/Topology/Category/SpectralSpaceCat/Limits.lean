/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.SpectralSpaceCat
public import TauCeti.Topology.Spectral.Limits.Maps

/-!
# Limits of spectral spaces

The category of spectral spaces has small limits. The forgetful functor to topological
spaces preserves them.

## Main definitions

* `TauCeti.SpectralSpaceCat.limitCone` equips the topological limit with its spectral
  space structure.
* `TauCeti.SpectralSpaceCat.limitConeIsLimit` verifies its universal property.

## References

* P. Scholze, *Étale cohomology of diamonds*, §2, Lemma 2.11, p. 13, for cofiltered
  inverse limits. The construction here works for arbitrary small diagrams.
* The construction lifts `TopCat.limitCone` using `CategoryTheory.Limits.IsLimit.ofFaithful`.
-/

public section

universe w v u

open CategoryTheory Limits

namespace TauCeti.SpectralSpaceCat

variable {J : Type v} [Category.{w} J] (F : J ⥤ SpectralSpaceCat.{max v u})

/-- The topological limit with its spectral projections. -/
-- Expose the cone so its underlying object and projections compute as those of TopCat.
@[expose]
noncomputable def limitCone : Cone F :=
  let T := TopCat.limitCone (F ⋙ toTopCat)
  have : SpectralSpace T.pt :=
    TopCat.spectralSpace_limitCone _ (isSpectralMap_comp_toTopCat_map F)
  { pt := of T.pt
    π :=
      { app := fun j ↦ ofHom
          ⟨(T.π.app j).hom, TopCat.isSpectralMap_limitCone_π _
            (isSpectralMap_comp_toTopCat_map F) j⟩
        -- The projections have the same underlying functions in both categories.
        naturality := fun _ _ a ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          (ConcreteCategory.congr_hom (T.w a) x).symm } }

/-- The underlying cone is the chosen topological limit cone. -/
@[simp]
theorem toTopCat_mapCone_limitCone :
    toTopCat.mapCone (limitCone F) = TopCat.limitCone (F ⋙ toTopCat) := (rfl)

/-- The topological limit of spectral spaces is also a limit in spectral spaces. -/
noncomputable def limitConeIsLimit : IsLimit (limitCone F) := by
  -- The underlying cone is definitionally the topological cone, as recorded above.
  refine IsLimit.ofFaithful toTopCat (TopCat.limitConeIsLimit (F ⋙ toTopCat)) ?_ ?_
  · intro s
    let h := TopCat.limitConeIsLimit (F ⋙ toTopCat)
    let f := h.lift (toTopCat.mapCone s)
    have : SpectralSpace (toTopCat.mapCone s).pt := inferInstanceAs (SpectralSpace s.pt)
    have : SpectralSpace (TopCat.limitCone (F ⋙ toTopCat)).pt :=
      TopCat.spectralSpace_limitCone _ (isSpectralMap_comp_toTopCat_map F)
    have hf : IsSpectralMap f := by
      apply (TopCat.isSpectralMap_of_isLimit_iff _ (isSpectralMap_comp_toTopCat_map F) _ h f).2
      intro j
      rw [← TopCat.coe_comp, h.fac]
      exact isSpectralMap_toTopCat_map (s.π.app j)
    exact ofHom ⟨f.hom, hf⟩
  · intro s
    rfl

/-- Spectral spaces have limits of diagrams whose objects fit in the carrier universe. -/
instance : HasLimitsOfSize.{w, v} SpectralSpaceCat.{max v u} where
  has_limits_of_shape _ _ := { has_limit := fun G ↦
    ⟨⟨limitCone G, limitConeIsLimit G⟩⟩ }

/-- Forgetting to topological spaces preserves small limits of spectral spaces. -/
instance : PreservesLimitsOfSize.{w, v} toTopCat.{max v u} where
  preservesLimitsOfShape := { preservesLimit := fun {G} ↦
    preservesLimit_of_preserves_limit_cone (limitConeIsLimit G) (by
      rw [toTopCat_mapCone_limitCone]
      exact TopCat.limitConeIsLimit _) }

end TauCeti.SpectralSpaceCat
