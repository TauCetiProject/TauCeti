/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Completion.Uniform
public import TauCeti.RingTheory.Huber.FiniteEtaleTorsorTower.Colimit
public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Uniformization
public import TauCeti.Topology.Algebra.UniformMulAction

/-!
# The completed tower pair of a finite étale torsor tower

Let `(A, A⁺)` be a Huber pair with `A` a Tate ring, and `T` a finite étale torsor tower over `A`
with levels `A_i`, colimit `A_∞` and profinite group `G = lim_i G i`. This file completes the
uniform Tate pair `(A_∞, A_∞⁺)` of `TauCeti.FiniteEtaleTorsorTower.colimPair` to the *completed
tower pair* `(Â_∞, Â_∞⁺)`: `Â_∞` is the Hausdorff completion of `A_∞` and `Â_∞⁺` the closure of the
image of `A_∞⁺ = colim_i A_i⁺`. This is the uniform completion of `A_∞` in Scholze's Lemma 15.3,
on which the profinite group `G` acts continuously; its self-products and finite étale algebras
are what descent along the tower uses.

* `Â_∞` is a complete Hausdorff uniform Tate ring: the general instances on completions apply, as
  `A_∞` is a uniform Tate ring.
* The completed tower pair is the uniformization of `(A_∞, A_∞⁺)`: since `A_∞` is uniform, the
  spectral topology of `A_∞` is its own topology, and the two completions agree.
* Morphisms `(Â_∞, Â_∞⁺) → (B, B⁺)` into a complete Hausdorff uniform Huber pair correspond to
  families of morphisms `(A_i, A_i⁺) → (B, B⁺)` compatible with the transition maps.
* `G` acts on `Â_∞` by ring automorphisms extending its action on `A_∞`. The action fixes the image
  of `A`, preserves `Â_∞⁺`, and the action map `G × Â_∞ → Â_∞` is continuous, since the action
  on `A_∞` is jointly continuous and joint continuity passes to completions.

## Main definitions

* `TauCeti.FiniteEtaleTorsorTower.completion`: the completed tower pair `(Â_∞, Â_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.toCompletion`: the morphisms `(A_i, A_i⁺) → (Â_∞, Â_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.completionStructureHom`: the structure morphism
  `(A, A⁺) → (Â_∞, Â_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.completionLift`: the morphism out of `(Â_∞, Â_∞⁺)` given by a
  compatible family of morphisms out of the levels.
* `TauCeti.FiniteEtaleTorsorTower.uniformizationToCompletion` and
  `TauCeti.FiniteEtaleTorsorTower.completionToUniformization`: the mutually inverse morphisms
  between the uniformization of `(A_∞, A_∞⁺)` and the completed tower pair.

## Main results

* `TauCeti.FiniteEtaleTorsorTower.completionLift_comp_toCompletion` and
  `TauCeti.FiniteEtaleTorsorTower.completion_hom_ext`: the universal property of `(Â_∞, Â_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.smul_coe_toColim`: the action of `G` on the image of a level.
* `TauCeti.FiniteEtaleTorsorTower.smul_coe_algebraMap`: `G` fixes the image of `A`.
* `TauCeti.FiniteEtaleTorsorTower.uniformizationToCompletion_comp_uniformizationHom` and
  `TauCeti.FiniteEtaleTorsorTower.completionToUniformization_comp_completionHom`: the comparison
  morphisms are the identity on `A_∞`.
* `TauCeti.FiniteEtaleTorsorTower.uniformizationToCompletion_comp_completionToUniformization` and
  `TauCeti.FiniteEtaleTorsorTower.completionToUniformization_comp_uniformizationToCompletion`: the
  completed tower pair is the uniformization of `(A_∞, A_∞⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.continuous_smul_completion`: the action `G × Â_∞ → Â_∞` is
  continuous.

## References

* P. Scholze, *Étale cohomology of diamonds*, §15, Lemma 15.3 and Proposition 15.4.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 10, Lemma 10.1.6.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 2.8.13.
-/

public section

universe u

open Topology UniformSpace

namespace TauCeti.FiniteEtaleTorsorTower

open Huber

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  (T : FiniteEtaleTorsorTower A) {i j : T.ι}

/-! ### The completion of the colimit -/

/-- The uniform structure on the colimit `A_∞` of its topological additive group, with respect to
which `Â_∞` is its completion. -/
noncomputable instance uniformSpaceColim : UniformSpace T.colim :=
  IsTopologicalAddGroup.rightUniformSpace T.colim

/-- The uniform structure on `A_∞` is that of a uniform additive group. -/
instance isUniformAddGroup_colim : IsUniformAddGroup T.colim :=
  isUniformAddGroup_of_addCommGroup

variable (P : Pair A)

/-- **The completed tower pair `(Â_∞, Â_∞⁺)`** of a finite étale torsor tower: the completion of
the Huber pair `(A_∞, A_∞⁺)`, so that `Â_∞` is the Hausdorff completion of `A_∞` and `Â_∞⁺` is the
closure of the image of `A_∞⁺`. -/
noncomputable abbrev completion : Pair (Completion T.colim) :=
  (T.colimPair P).completion

/-- The morphism `(A_i, A_i⁺) → (Â_∞, Â_∞⁺)` from a level to the completed tower pair. -/
noncomputable def toCompletion (i : T.ι) : Pair.Hom (T.levelPair P i) (T.completion P) :=
  (T.colimPair P).completionHom.comp (T.toColimHom P i)

/-- The morphism from a level to `Â_∞` is the map to `A_∞` followed by the completion map. -/
@[simp]
theorem toCompletion_toRingHom_apply (i : T.ι) (a : T.level i) :
    (T.toCompletion P i).toRingHom a = (T.toColim i a : Completion T.colim) := by
  simp [toCompletion]

/-- The morphisms to `(Â_∞, Â_∞⁺)` are compatible with the transition morphisms. -/
@[simp]
theorem toCompletion_comp_transitionHom (h : i ≤ j) :
    (T.toCompletion P j).comp (T.transitionHom P h) = T.toCompletion P i := by
  rw [toCompletion, Pair.Hom.comp_assoc, toColimHom_comp_transitionHom, toCompletion]

/-- The structure morphism `(A, A⁺) → (Â_∞, Â_∞⁺)`. -/
noncomputable def completionStructureHom : Pair.Hom P (T.completion P) :=
  (T.colimPair P).completionHom.comp (T.colimStructureHom P)

/-- The structure morphism of the completed tower pair is `algebraMap A A_∞` followed by the
completion map. -/
@[simp]
theorem completionStructureHom_toRingHom_apply (a : A) :
    (T.completionStructureHom P).toRingHom a = (algebraMap A T.colim a : Completion T.colim) := by
  simp [completionStructureHom]

/-- The structure morphism of the completed tower pair factors through every level. -/
@[simp]
theorem toCompletion_comp_levelStructureHom (i : T.ι) :
    (T.toCompletion P i).comp (T.levelStructureHom P i) = T.completionStructureHom P := by
  rw [toCompletion, Pair.Hom.comp_assoc, toColimHom_comp_levelStructureHom, completionStructureHom]

/-- The structure morphism of the completed tower pair is the composite through any level. -/
theorem completionStructureHom_apply (i : T.ι) (a : A) :
    (T.completionStructureHom P).toRingHom a =
      (T.toCompletion P i).toRingHom (algebraMap A (T.level i) a) := by
  rw [← toCompletion_comp_levelStructureHom, Pair.Hom.toRingHom_comp, RingHom.comp_apply,
    levelStructureHom_toRingHom]

/-! ### The universal property -/

variable {P}

/-- **Uniqueness.** Two morphisms out of `(Â_∞, Â_∞⁺)` into a Hausdorff Huber pair that agree on
every level are equal. -/
theorem completion_hom_ext {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [T2Space B] [IsHuberRing B] {V : Pair B} {f g : Pair.Hom (T.completion P) V}
    (h : ∀ i, f.comp (T.toCompletion P i) = g.comp (T.toCompletion P i)) : f = g :=
  Pair.Hom.ext_completion <| T.colimPair_hom_ext fun i ↦ by
    simpa only [toCompletion, Pair.Hom.comp_assoc] using h i

variable {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsHuberRing B] [IsUniform B] {V : Pair B}
  (f : ∀ i, Pair.Hom (T.levelPair P i) V)
  (hf : ∀ ⦃i j⦄ (h : i ≤ j), (f j).comp (T.transitionHom P h) = f i)

/-- **The universal property of `(Â_∞, Â_∞⁺)`.** A compatible family of morphisms of Huber pairs
`(A_i, A_i⁺) → (B, B⁺)` into a complete Hausdorff uniform Huber pair induces a morphism
`(Â_∞, Â_∞⁺) → (B, B⁺)`. It is unique by `TauCeti.FiniteEtaleTorsorTower.completion_hom_ext`. -/
noncomputable def completionLift : Pair.Hom (T.completion P) V :=
  (T.colimPairLift f hf).extension

/-- The morphism induced by a compatible family is given on the image of a level by the member of
the family at that level. -/
@[simp]
theorem completionLift_toRingHom_toColim (i : T.ι) (a : T.level i) :
    (T.completionLift f hf).toRingHom (T.toColim i a : Completion T.colim) = (f i).toRingHom a := by
  rw [completionLift, Pair.Hom.extension_toRingHom_coe, colimPairLift_toRingHom_toColim]

/-- The morphism induced by a compatible family restricts to the family on the levels. -/
@[simp]
theorem completionLift_comp_toCompletion (i : T.ι) :
    (T.completionLift f hf).comp (T.toCompletion P i) = f i :=
  Pair.Hom.ext <| RingHom.ext fun a ↦ by simp

/-! ### Comparison with the uniformization -/

variable (P)

/-- The morphism from the uniformization of `(A_∞, A_∞⁺)` to the completed tower pair: the
factorisation of the completion map through the uniformization. -/
noncomputable def uniformizationToCompletion :
    Pair.Hom (T.colimPair P).uniformization (T.completion P) :=
  (T.colimPair P).completionHom.uniformizationLift

/-- The morphism from the completed tower pair to the uniformization of `(A_∞, A_∞⁺)`: the
extension of the uniformization map to the completion. -/
noncomputable def completionToUniformization :
    Pair.Hom (T.completion P) (T.colimPair P).uniformization :=
  (T.colimPair P).uniformizationHom.extension

/-- The morphism from the uniformization to the completed tower pair restricts along the
uniformization map to the completion map. -/
@[simp]
theorem uniformizationToCompletion_comp_uniformizationHom :
    (T.uniformizationToCompletion P).comp (T.colimPair P).uniformizationHom =
      (T.colimPair P).completionHom :=
  Pair.Hom.uniformizationLift_comp_uniformizationHom _

/-- The morphism from the uniformization to the completed tower pair sends the image `ι(x)` of
`x ∈ A_∞` to its image in `Â_∞`. -/
@[simp]
theorem uniformizationToCompletion_toRingHom_toUniformization (x : T.colim) :
    (T.uniformizationToCompletion P).toRingHom (toUniformization T.colim x) =
      (x : Completion T.colim) := by
  have h := congr($(T.uniformizationToCompletion_comp_uniformizationHom P).toRingHom x)
  rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, Pair.Hom.toRingHom_completionHom,
    Pair.Hom.toRingHom_uniformizationHom] at h
  exact h

/-- The morphism from the completed tower pair to the uniformization restricts along the
completion map to the uniformization map. -/
@[simp]
theorem completionToUniformization_comp_completionHom :
    (T.completionToUniformization P).comp (T.colimPair P).completionHom =
      (T.colimPair P).uniformizationHom :=
  Pair.Hom.extension_comp_completionHom _

/-- The morphism from the completed tower pair to the uniformization sends the image of
`x ∈ A_∞` in `Â_∞` to its image `ι(x)`. -/
@[simp]
theorem completionToUniformization_toRingHom_coe (x : T.colim) :
    (T.completionToUniformization P).toRingHom (x : Completion T.colim) =
      toUniformization T.colim x := by
  have h := congr($(T.completionToUniformization_comp_completionHom P).toRingHom x)
  rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, Pair.Hom.toRingHom_completionHom,
    Pair.Hom.toRingHom_uniformizationHom] at h
  exact h

/-- **The completed tower pair is the uniformization of `(A_∞, A_∞⁺)`**: the comparison morphisms
are mutually inverse; this is one of the two composites. -/
@[simp]
theorem uniformizationToCompletion_comp_completionToUniformization :
    (T.uniformizationToCompletion P).comp (T.completionToUniformization P) =
      Pair.Hom.id (T.completion P) :=
  Pair.Hom.ext_completion <| by
    rw [Pair.Hom.comp_assoc, completionToUniformization_comp_completionHom,
      uniformizationToCompletion_comp_uniformizationHom, Pair.Hom.id_comp]

/-- **The completed tower pair is the uniformization of `(A_∞, A_∞⁺)`**: the comparison morphisms
are mutually inverse; this is the other composite. -/
@[simp]
theorem completionToUniformization_comp_uniformizationToCompletion :
    (T.completionToUniformization P).comp (T.uniformizationToCompletion P) =
      Pair.Hom.id (T.colimPair P).uniformization :=
  Pair.Hom.ext_uniformization <| by
    rw [Pair.Hom.comp_assoc, uniformizationToCompletion_comp_uniformizationHom,
      completionToUniformization_comp_completionHom, Pair.Hom.id_comp]

/-! ### The action of the limit group -/

/-- The limit group acts on `A_∞` by uniformly continuous maps. -/
instance uniformContinuousConstSMul_colim : UniformContinuousConstSMul T.group T.colim :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _

/-- **The action of the limit group on the image of a level in `Â_∞`**: for `g ∈ G` and `a ∈ A_i`,
`g • a = ρ_i(g) • a`, where `ρ_i : G → G_i` is the projection. Through
`TauCeti.FiniteEtaleTorsorTower.toCompletion_toRingHom_apply` this is the equation
`g • j_i(a) = j_i(ρ_i(g) • a)` for the morphism `j_i : (A_i, A_i⁺) → (Â_∞, Â_∞⁺)`. -/
@[simp]
theorem smul_coe_toColim (g : T.group) (a : T.level i) :
    g • (T.toColim i a : Completion T.colim) =
      (T.toColim i (T.toLevelGroup i g • a) : Completion T.colim) := by
  rw [← Completion.coe_smul, smul_toColim]

/-- **The limit group fixes the image of `A` in `Â_∞`.** Through
`TauCeti.FiniteEtaleTorsorTower.completionStructureHom_toRingHom_apply` this says that `G` acts by
automorphisms over the structure morphism `(A, A⁺) → (Â_∞, Â_∞⁺)`. -/
@[simp]
theorem smul_coe_algebraMap (g : T.group) (a : A) :
    g • (algebraMap A T.colim a : Completion T.colim) = algebraMap A T.colim a := by
  rw [← Completion.coe_smul, smul_algebraMap]

/-- The limit group preserves the plus ring `Â_∞⁺`. As it acts continuously, it acts on
`(Â_∞, Â_∞⁺)` by automorphisms of Huber pairs. -/
instance isInvariantSubring_completion_plus : IsInvariantSubring T.group (T.completion P).plus where
  smul_mem g x hx := by
    rw [Pair.completion_plus, completionPlus_def] at hx ⊢
    exact Completion.mapsTo_smul_closure_image (fun _ hy ↦ IsInvariantSubring.smul_mem g hy) hx

/-- **The action of the limit group on the completed tower pair is continuous**: the action map
`G × Â_∞ → Â_∞` is continuous for the profinite topology of `G`, since the action on `A_∞` is
(`TauCeti.FiniteEtaleTorsorTower.continuousSMul_colim`) and joint continuity passes to completions
(`UniformSpace.Completion.continuousSMul`). -/
theorem continuous_smul_completion :
    Continuous fun p : T.group × Completion T.colim ↦ p.1 • p.2 :=
  continuous_smul

end TauCeti.FiniteEtaleTorsorTower
