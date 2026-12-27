/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Completion.Basic
public import TauCeti.RingTheory.Huber.FiniteEtaleTorsorTower.Colimit
public import TauCeti.Topology.Algebra.UniformMulAction

import TauCeti.Topology.Algebra.GroupAction.InvariantBasis

/-!
# The completed Huber pair of a finite étale torsor tower

Let `(A, A⁺)` be a Huber pair with `A` a Tate ring, and `T` a finite étale torsor tower over `A`
with levels `A_i`, colimit `A_∞ = colim_i A_i` and profinite group `G = lim_i G i`. This file
completes the uniform Huber pair `(A_∞, A_∞⁺)` of
`TauCeti.FiniteEtaleTorsorTower.colimPair`.

The completion `Â_∞` is a uniform Tate ring by the general results on completions
(`TauCeti.Huber.IsUniform.completion`). Morphisms from `(Â_∞, Â_∞⁺)` to a complete Hausdorff
uniform pair `(B, B⁺)` correspond
to compatible families of morphisms `(A_i, A_i⁺) → (B, B⁺)`. The group `G` acts continuously on
`Â_∞` by ring automorphisms, preserves `Â_∞⁺` and fixes the image of `A`.

## Main definitions

* `TauCeti.FiniteEtaleTorsorTower.completion`: the completed pair `(Â_∞, Â_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.toCompletion`: the morphism `(A_i, A_i⁺) → (Â_∞, Â_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.completionStructureHom`: the morphism `(A, A⁺) → (Â_∞, Â_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.completion.lift`: the morphism out of `(Â_∞, Â_∞⁺)` induced by a
  compatible family.

## Main results

* `TauCeti.FiniteEtaleTorsorTower.completion.hom_ext` and
  `TauCeti.FiniteEtaleTorsorTower.completion.lift_comp_toCompletion`: the universal property.
* `TauCeti.FiniteEtaleTorsorTower.continuousSMul_completion`: the action `G × Â_∞ → Â_∞` is
  continuous.
* `TauCeti.FiniteEtaleTorsorTower.smul_toCompletion`: on the image of a level, `G` acts through its
  quotient `G i`.

## References

* P. Scholze, *Étale cohomology of diamonds*, the completion `Â_∞` of a tower of finite étale
  Galois covers of an affinoid.
-/

public section

universe u

namespace TauCeti.FiniteEtaleTorsorTower

open Huber UniformSpace

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (T : FiniteEtaleTorsorTower A) [IsTateRing A]

/-- The uniformity of the additive group of `A_∞`. -/
noncomputable instance uniformSpaceColim : UniformSpace T.colim :=
  IsTopologicalAddGroup.rightUniformSpace T.colim

/-- `A_∞` is a uniform additive group for this uniformity. -/
instance isUniformAddGroup_colim : IsUniformAddGroup T.colim :=
  isUniformAddGroup_of_addCommGroup

/-- The maps `x ↦ g • x` of `A_∞`, for `g` in the limit group, are uniformly equicontinuous. -/
private theorem uniformEquicontinuous_smul_colim :
    UniformEquicontinuous fun g : T.group ↦ (g • · : T.colim → T.colim) := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  exact uniformEquicontinuous_smul_of_hasBasis (T.hasBasis_nhds_zero_colim hϖ)
    fun n _ g _ ↦ T.smul_mem_pow_smul_colimPowerBounded g ϖ n

/-- Each element of the limit group acts uniformly continuously on `A_∞`. -/
instance uniformContinuousConstSMul_colim : UniformContinuousConstSMul T.group T.colim :=
  ⟨T.uniformEquicontinuous_smul_colim.uniformContinuous⟩

/-- **The action of the limit group on the completion is continuous**: the action map
`G × Â_∞ → Â_∞` is continuous for the profinite topology of `G`. -/
instance continuousSMul_completion : ContinuousSMul T.group (Completion T.colim) :=
  Completion.continuousSMul_of_uniformEquicontinuous
    (fun _ ↦ continuous_id.smul continuous_const) T.uniformEquicontinuous_smul_colim

variable (P : Pair A)

/-- **The completed Huber pair `(Â_∞, Â_∞⁺)` of a finite étale torsor tower**: the completion of
`(A_∞, A_∞⁺)`. -/
noncomputable def completion : Pair (Completion T.colim) :=
  (T.colimPair P).completion

/-- `(Â_∞, Â_∞⁺)` is the completion of the Huber pair `(A_∞, A_∞⁺)`. -/
theorem completion_def : T.completion P = (T.colimPair P).completion :=
  (rfl)

/-- The limit group preserves `Â_∞⁺`. -/
instance isInvariantSubring_completion_plus :
    IsInvariantSubring T.group (T.completion P).plus := by
  rw [completion_def, Pair.completion_plus]
  infer_instance

/-- The canonical morphism of Huber pairs `(A_i, A_i⁺) → (Â_∞, Â_∞⁺)`. -/
noncomputable def toCompletion (i : T.ι) : Pair.Hom (T.levelPair P i) (T.completion P) :=
  (T.colimPair P).completionHom.comp (T.toColimHom P i)

/-- On elements, `toCompletion` is the map to the colimit followed by the completion map. -/
@[simp]
theorem toCompletion_toRingHom_apply (i : T.ι) (a : T.level i) :
    (T.toCompletion P i).toRingHom a = (T.toColim i a : Completion T.colim) := by
  simp [toCompletion]

/-- The morphisms to `(Â_∞, Â_∞⁺)` are compatible with the transition morphisms. -/
@[simp]
theorem toCompletion_comp_transitionHom {i j : T.ι} (h : i ≤ j) :
    (T.toCompletion P j).comp (T.transitionHom P h) = T.toCompletion P i :=
  Pair.Hom.ext <| RingHom.ext fun a ↦ by simp

/-- The structure morphism `(A, A⁺) → (Â_∞, Â_∞⁺)`. -/
noncomputable def completionStructureHom : Pair.Hom P (T.completion P) :=
  (T.colimPair P).completionHom.comp (T.colimStructureHom P)

/-- The structure morphism is the composite of the structure morphism of any level with the morphism
from this level. -/
@[simp]
theorem toCompletion_comp_levelStructureHom (i : T.ι) :
    (T.toCompletion P i).comp (T.levelStructureHom P i) = T.completionStructureHom P :=
  Pair.Hom.ext <| RingHom.ext fun a ↦ by
    simp [completionStructureHom, T.algebraMap_colim_apply i]

/-- On elements, the structure morphism is the structure map of the colimit followed by the
completion map. This is not a simp lemma, because `smul_completionStructureHom` is about the
structure morphism. -/
theorem completionStructureHom_toRingHom_apply (a : A) :
    (T.completionStructureHom P).toRingHom a =
      (algebraMap A T.colim a : Completion T.colim) := by
  simp [completionStructureHom]

/-- On elements, the structure morphism is the structure map of any level followed by the morphism
from this level. -/
theorem completionStructureHom_apply (i : T.ι) (a : A) :
    (T.completionStructureHom P).toRingHom a =
      (T.toCompletion P i).toRingHom (algebraMap A (T.level i) a) := by
  rw [completionStructureHom_toRingHom_apply, toCompletion_toRingHom_apply,
    T.algebraMap_colim_apply i]

/-- On the image of a level in the completion, the limit group acts through the group of that
level. -/
@[simp]
theorem smul_coe_toColim (g : T.group) (i : T.ι) (a : T.level i) :
    g • (T.toColim i a : Completion T.colim) =
      (T.toColim i (T.toLevelGroup i g • a) : Completion T.colim) := by
  rw [← Completion.coe_smul, smul_toColim]

/-- On the image of a level, the limit group acts through the group of that level. -/
theorem smul_toCompletion (g : T.group) (i : T.ι) (a : T.level i) :
    g • (T.toCompletion P i).toRingHom a =
      (T.toCompletion P i).toRingHom (T.toLevelGroup i g • a) := by
  simp only [toCompletion_toRingHom_apply, smul_coe_toColim]

/-- The limit group fixes the image of the base ring. -/
@[simp]
theorem smul_completionStructureHom (g : T.group) (a : A) :
    g • (T.completionStructureHom P).toRingHom a = (T.completionStructureHom P).toRingHom a := by
  rw [completionStructureHom_toRingHom_apply, ← Completion.coe_smul, smul_algebraMap]

/-! ### The universal property -/

namespace completion

variable {P} {B : Type*} [CommRing B]

/-- **Uniqueness.** Two morphisms from `(Â_∞, Â_∞⁺)` to a Hausdorff pair that agree on every level
are equal. -/
theorem hom_ext [TopologicalSpace B] [IsTopologicalRing B] [T2Space B] [IsHuberRing B] {V : Pair B}
    {f g : Pair.Hom (T.completion P) V}
    (h : ∀ i, f.comp (T.toCompletion P i) = g.comp (T.toCompletion P i)) : f = g :=
  -- `toCompletion` is the composite of `toColimHom` and the completion morphism
  Pair.Hom.ext_completion <| T.colimPair_hom_ext fun i ↦
    (Pair.Hom.comp_assoc f _ _).trans ((h i).trans (Pair.Hom.comp_assoc g _ _).symm)

variable [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B]
  [CompleteSpace B] [T0Space B] [IsUniform B] {V : Pair B}
  (f : ∀ i, Pair.Hom (T.levelPair P i) V)
  (hf : ∀ ⦃i j⦄ (h : i ≤ j), (f j).comp (T.transitionHom P h) = f i)

/-- **The universal property of `(Â_∞, Â_∞⁺)`.** A compatible family of morphisms
`(A_i, A_i⁺) → (B, B⁺)` into a complete Hausdorff uniform Huber pair induces a morphism
`(Â_∞, Â_∞⁺) → (B, B⁺)`. -/
noncomputable def lift : Pair.Hom (T.completion P) V :=
  (T.colimPairLift f hf).extension

/-- The induced morphism is given on the image of a level by the member of the family at that
level. -/
@[simp]
theorem lift_toRingHom_toColim (i : T.ι) (a : T.level i) :
    (lift T f hf).toRingHom (T.toColim i a : Completion T.colim) = (f i).toRingHom a :=
  ((T.colimPairLift f hf).extension_toRingHom_coe _).trans
    (T.colimPairLift_toRingHom_toColim f hf i a)

/-- The induced morphism restricts to the family on the levels. -/
@[simp]
theorem lift_comp_toCompletion (i : T.ι) : (lift T f hf).comp (T.toCompletion P i) = f i :=
  Pair.Hom.ext <| RingHom.ext fun a ↦ by simp

end completion

end TauCeti.FiniteEtaleTorsorTower
