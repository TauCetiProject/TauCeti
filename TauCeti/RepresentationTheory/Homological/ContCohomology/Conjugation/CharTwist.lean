/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.CharTwist
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation

/-!
# Conjugation on the cohomology of a sign twist

Let `V` be a normal subgroup of a topological group `G`, let `χ : G →ₜ* ℤˣ` be trivial on `V`,
and let `M` be a discrete `G`-module with twist `Mᵡ`. Then `Hⁿ(V, Mᵡ) ≅ Hⁿ(V, M)`, and under this
isomorphism the conjugation `(g)_*` of `Mᵡ` is `χ g` times the conjugation `(g)_*` of `M`.

## Main results

* `Subgroup.charTwistCohomologyIso`: `Hⁿ(V, Mᵡ) ≅ Hⁿ(V, M)` when `χ = 1` on `V`, with
  `Subgroup.charTwistCohomologyIso_hom` and `Subgroup.charTwistCohomologyIso_inv`.
* `Subgroup.conjNormalMap_charTwist`: the conjugation of the twist is `χ g` times the
  conjugation of `M`.
-/

public section

open CategoryTheory ContinuousMonoidHom

universe u

namespace TauCeti.ContinuousCohomology

open TauCeti.ContCohomology

-- The declarations take a `Subgroup` first, so they live in `_root_.Subgroup` (dot notation).

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : Subgroup G) [V.Normal] (χ : G →ₜ* ℤˣ) (M : Type u) [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M]

omit [V.Normal] in
/-- The isomorphism `Hⁿ(V, Mᵡ) ≅ Hⁿ(V, M)` induced by `ContinuousMonoidHom.charTwistIso`, for
`χ` trivial on `V`. -/
noncomputable def _root_.Subgroup.charTwistCohomologyIso (hV : ∀ v ∈ V, χ v = 1) (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ V (χ.CharTwist M)) ≅
      continuousCohomology n (ofDiscreteModule ℤ V M) :=
  (continuousCohomologyFunctor ℤ V n).mapIso (χ.charTwistIso M V hV)

omit [V.Normal] in
/-- The forward map of `charTwistCohomologyIso` is induced by `charTwistIso`. -/
theorem _root_.Subgroup.charTwistCohomologyIso_hom (hV : ∀ v ∈ V, χ v = 1) (n : ℕ) :
    (V.charTwistCohomologyIso χ M hV n).hom =
      (continuousCohomologyFunctor ℤ V n).map (χ.charTwistIso M V hV).hom :=
  (rfl)

omit [V.Normal] in
/-- The inverse map of `charTwistCohomologyIso` is induced by the inverse of `charTwistIso`. -/
theorem _root_.Subgroup.charTwistCohomologyIso_inv (hV : ∀ v ∈ V, χ v = 1) (n : ℕ) :
    (V.charTwistCohomologyIso χ M hV n).inv =
      (continuousCohomologyFunctor ℤ V n).map (χ.charTwistIso M V hV).inv :=
  (rfl)

/-- **Conjugation on the twist.** If `χ` is trivial on the normal subgroup `V`, then under
`charTwistCohomologyIso`, the conjugation `(g)_*` of the twist is `χ g` times the conjugation
`(g)_*` of `M`. -/
theorem _root_.Subgroup.conjNormalMap_charTwist (hV : ∀ v ∈ V, χ v = 1) (g : G) (n : ℕ) :
    conjNormalMap V (χ.CharTwist M) g n ≫ (V.charTwistCohomologyIso χ M hV n).hom =
      (χ g : ℤ) • ((V.charTwistCohomologyIso χ M hV n).hom ≫ conjNormalMap V M g n) := by
  rw [conjNormalMap_def, conjNormalMap_def]
  refine (map_comp_coeffMap _ _ ((χ g : ℤ) • conjNormalPair V M g)
    (χ.charTwistIso M V hV).hom (χ.charTwistIso M V hV).hom ?_ n).trans ?_
  · refine TopRep.hom_ext (DFunLike.ext _ _ fun (m : χ.CharTwist M) => ?_)
    obtain ⟨m, rfl⟩ := (χ.charTwistEquiv M).surjective m
    -- `change`: no rewrite lemma applies a composite of `TopRep` morphisms to an element of `Mᵡ`.
    change (χ g : ℤ) • (conjNormalPair V M g).hom
        ((χ.charTwistIso M V hV).hom.hom (χ.charTwistEquiv M m)) =
      (χ.charTwistIso M V hV).hom.hom
        ((conjNormalPair V (χ.CharTwist M) g).hom (χ.charTwistEquiv M m))
    refine Eq.trans ?_ (congrArg (χ.charTwistIso M V hV).hom.hom
      (conjNormalPair_hom_apply V (χ.CharTwist M) g (χ.charTwistEquiv M m))).symm
    rw [smul_charTwistEquiv, charTwistIso_hom_hom_apply, charTwistIso_hom_hom_apply]
    exact congrArg _ (conjNormalPair_hom_apply V M g m)
  · rw [← mapLinearMap_apply, map_zsmul, mapLinearMap_apply]
    exact Preadditive.comp_zsmul _ _ _

end TauCeti.ContinuousCohomology
