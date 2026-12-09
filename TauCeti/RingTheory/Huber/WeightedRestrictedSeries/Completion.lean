/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Topology.Maps.OpenQuotient
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Map
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Polynomial
public import Mathlib.Topology.Algebra.Nonarchimedean.Completion
public import TauCeti.Topology.Algebra.UniformRing

import TauCeti.Topology.UniformSpace.DiscreteUniformity

/-!
# The completed restricted power-series algebra `A⟨X₁,…,Xₖ⟩`

For a nonarchimedean commutative ring `A`, the separated completion of the ring of restricted
power series in `k` variables — the weighted ring `TauCeti.Huber.weightedRestrictedSubring`
at the trivial weight family `Tᵢ = {1}` (Wedhorn *Adic Spaces*, arXiv:1910.05934v1, Example
5.54). `A` is not assumed complete or Hausdorff; for `k = 0` the construction is the separated
completion of `A` itself.

Being a completion, `A⟨X₁,…,Xₖ⟩` is a complete Hausdorff topological `A`-algebra with all of
that structure found by instance search. It is also again **nonarchimedean**, since the completion
of a nonarchimedean group is one, so it is itself a legal coefficient ring for the construction:
the iterated algebra `A⟨X₁,…,Xₖ⟩⟨Y₁,…,Y_m⟩` is well-formed, and `A⟨X₁,…,Xₖ⟩` is a legal target of
the universal property in `TauCeti.RingTheory.Huber.WeightedEval.Completion`, whose targets must
be complete, Hausdorff and nonarchimedean. That instance is Mathlib's, and is available here only
because this module imports it.

This module fixes the notation and records what instance search does not supply: continuity of the
structure map, joint continuity of the `A`-scalar action — so that `A⟨X₁,…,Xₖ⟩` is a topological
`A`-algebra and results about topological `A`-modules apply to it — and, at `k = 0`, where the
construction degenerates to the separated completion of `A`, the identification of `A⟨⟩` with `Â`
together with its topological API.

The predicate that every `A⟨X₁,…,Xₖ⟩` is noetherian is
`TauCeti.Huber.IsStronglyNoetherian`, in `TauCeti.RingTheory.Huber.StronglyNoetherian`; the
comparison with the plain restricted-series ring, whenever that ring is itself complete and
Hausdorff — over a complete Hausdorff base, and over a discrete one — is
`TauCeti.Huber.restrictedMvPowerSeriesCompletionEquiv`, in
`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete`.

## Main definitions

* `TauCeti.Huber.restrictedMvPowerSeriesCompletion`: the completed restricted power-series
  algebra `A⟨X₁,…,Xₖ⟩`.
* `TauCeti.Huber.weightedMapCompletion`: the map `A⟨X⟩_T → B⟨X⟩_S` on completions induced by a
  continuous ring map carrying each weight into the corresponding one — the completion-level
  companion of `TauCeti.Huber.weightedMap`.
* `TauCeti.Huber.weightedMapCompletionEquiv`: the `RingEquiv` `A⟨X⟩_T ≃+* B⟨X⟩_S` on completions
  induced by a bicontinuous ring isomorphism carrying the weights into one another in both
  directions.
* `TauCeti.Huber.restrictedMvPowerSeriesCompletionFinZeroEquiv`: at `k = 0`, the identification
  of `A⟨⟩` with the separated completion `Â`, carried across the completions from the
  ring-level `TauCeti.Huber.weightedRestrictedSubringFinZeroEquiv`.
* `IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv`: the isomorphism
  `A⟨X₁,…,Xₖ⟩ ≃+* B⟨X₁,…,Xₖ⟩` induced by a dense inducing ring map `A → B`. For the completion
  map `A → Â` it says that `A` and its separated completion have the same completed restricted
  power-series algebras.
* `TauCeti.Huber.weightedPolynomialCompletionEquivOfDiscrete`: over a discrete base `A`, the
  canonical ring isomorphism `A[X₁, …, Xₖ] ≃+* Â⟨X₁, …, Xₖ⟩_T`.
* `TauCeti.Huber.weightedCompletionQuotientHom`: transport an algebra homomorphism
  `A[X₁, …, Xₖ] →ₐ[A] B` over a discrete base `A` to `Â⟨X₁, …, Xₖ⟩_T →+* B`.

## Main results

* `TauCeti.Huber.mem_of_mem_nhds_of_forall_weightedX_mem`: a neighbourhood subring
  containing the constants and variables contains the entire completion.
* `TauCeti.Huber.continuous_algebraMap_completion_weightedRestrictedSubring`: the structure map
  `A → A⟨X⟩_T` into the completion is continuous, for an arbitrary weight family;
  `TauCeti.Huber.continuous_algebraMap_restrictedMvPowerSeriesCompletion` is the trivial-weight
  case, the structure map `A → A⟨X₁,…,Xₖ⟩`.
* `TauCeti.Huber.continuousSMul_completion_weightedRestrictedSubring`: scalar multiplication on
  the completion is jointly continuous, so it is a topological `A`-algebra.
* `TauCeti.Huber.weightedMapCompletion_coe`,
  `TauCeti.Huber.weightedMapCompletion_comp_algebraMap`, and
  `TauCeti.Huber.continuous_weightedMapCompletion`: the induced map on the image of `A⟨X⟩_T`,
  its structure-map compatibility, and its continuity.
* `TauCeti.Huber.weightedMapCompletion_id` and `TauCeti.Huber.weightedMapCompletion_comp`: the
  functor laws.
* `TauCeti.Huber.weightedMapCompletionEquiv_apply`, `…_symm_apply`, `…_coe_weightedC`, and
  `…_coe_weightedX`: each direction of the equivalence is the corresponding
  `TauCeti.Huber.weightedMapCompletion`, acting coefficientwise on constants and fixing variables.
* `TauCeti.Huber.continuous_weightedMapCompletionEquiv` and its `_symm`: the equivalence is one
  of topological rings.
* `TauCeti.Huber.restrictedMvPowerSeriesCompletionFinZeroEquiv_coe`,
  `…_symm_coe`, `continuous_restrictedMvPowerSeriesCompletionFinZeroEquiv` and its `_symm`: the
  zero-variable identification on canonical images, and its continuity in both directions.
* `Topology.IsInducing.weightedMap_one_weight` and `DenseRange.weightedMap_one_weight`: the
  coefficientwise map `A⟨X₁,…,Xₖ⟩ → B⟨X₁,…,Xₖ⟩` on the uncompleted rings is inducing, or has
  dense range, when `φ : A → B` is. These are the two inputs of the isomorphism above.
* `IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv_apply`,
  `IsDenseInducing.continuous_restrictedMvPowerSeriesCompletionEquiv` and its `_symm`: that
  isomorphism is `TauCeti.Huber.weightedMapCompletion`, and it is one of topological rings.
* `TauCeti.Huber.isOpenQuotientMap_weightedCompletionQuotientHom`,
  `TauCeti.Huber.weightedCompletionQuotientHom_algebraMap`, and
  `TauCeti.Huber.weightedCompletionQuotientHom_weightedX`: open quotient, scalar compatibility,
  and variable image properties of `TauCeti.Huber.weightedCompletionQuotientHom`.

## Provenance

AINTLIB (`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08` formalises restricted power series in
`projects/AdicSpaces/Adic spaces/RestrictedPowerSeries.lean`. It was consulted and not ported:
everything there is stated for the *uncompleted* restricted-series subring, which matches Wedhorn
only for complete Hausdorff rings, whereas this file defines `A⟨X₁,…,Xₖ⟩` through the separated
completion, so that the object is the intended one for an arbitrary Tate ring. The two descriptions
are identified, where they agree, by `TauCeti.Huber.restrictedMvPowerSeriesCompletionEquiv`. Nothing
was copied.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], Remark and Definition 5.48, and Example 5.54 for
  the case `Tᵢ = {1}`.
-/

public section

namespace TauCeti.Huber

variable (k : ℕ) (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- The completed restricted power-series algebra `A⟨X₁,…,Xₖ⟩` of a nonarchimedean commutative
ring `A`: the separated completion of the ring of restricted power series in `k` variables —
the weighted ring `TauCeti.Huber.weightedRestrictedSubring` at the trivial weight family
`Tᵢ = {1}` — with respect to the uniformity of its ring topology. For `k = 0` this is the
separated completion of `A` itself. -/
noncomputable abbrev restrictedMvPowerSeriesCompletion : Type _ :=
  UniformSpace.Completion
    (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight)

/-- The structure map `A → A⟨X⟩_T` into the completion of a weighted restricted power-series ring
is continuous. Nothing in the argument uses the shape of the weights, so it is stated for an
arbitrary weight family; `continuous_algebraMap_restrictedMvPowerSeriesCompletion` is the trivial
one. -/
theorem continuous_algebraMap_completion_weightedRestrictedSubring {T : Fin k → Set A}
    (hT : IsWeightFamily T) :
    Continuous (algebraMap A (UniformSpace.Completion (weightedRestrictedSubring T hT))) := by
  have h : Continuous (algebraMap A (weightedRestrictedSubring T hT)) :=
    (continuous_weightedC hT).congr fun a ↦ Subtype.ext (by simp)
  exact ((UniformSpace.Completion.continuous_coe _).comp h).congr fun a ↦
    (UniformSpace.Completion.algebraMap_def _ _ a).symm

/-- **The structure map into the completion is the constant series**, read in the completion.

This is what lets a statement about the generators — phrased with `weightedC` — meet one about the
`A`-algebra structure, phrased with `algebraMap`. -/
@[simp]
theorem algebraMap_completion_weightedRestrictedSubring_apply {T : Fin k → Set A}
    (hT : IsWeightFamily T) (a : A) :
    algebraMap A (UniformSpace.Completion (weightedRestrictedSubring T hT)) a
      = ((weightedC T hT a : weightedRestrictedSubring T hT) :
        UniformSpace.Completion (weightedRestrictedSubring T hT)) := by
  rw [UniformSpace.Completion.algebraMap_def]
  exact congrArg _ (Subtype.ext (by simp))

/-- **Scalar multiplication on the completion of a weighted restricted power-series ring is
jointly continuous**: `A⟨X⟩_T` is a topological `A`-algebra. Results about topological modules
over `A` therefore apply to it. -/
instance continuousSMul_completion_weightedRestrictedSubring {T : Fin k → Set A}
    {hT : IsWeightFamily T} :
    ContinuousSMul A (UniformSpace.Completion (weightedRestrictedSubring T hT)) :=
  continuousSMul_of_algebraMap _ _
    (continuous_algebraMap_completion_weightedRestrictedSubring k A hT)

/-- The structure map `A → A⟨X₁,…,Xₖ⟩` is continuous. -/
theorem continuous_algebraMap_restrictedMvPowerSeriesCompletion :
    Continuous (algebraMap A (restrictedMvPowerSeriesCompletion k A)) :=
  continuous_algebraMap_completion_weightedRestrictedSubring k A isWeightFamily_one_weight

/-! ### Functoriality in the coefficient ring -/

section Functoriality

variable {k} {A}
variable {B : Type*} [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B]
  {φ : A →+* B} {T : Fin k → Set A} {S : Fin k → Set B}

/-- **The completed weighted series ring is functorial in the coefficient ring.** A continuous
ring map `φ : A → B` carrying each weight `T i` into `S i` induces `A⟨X⟩_T → B⟨X⟩_S` by
`TauCeti.Huber.weightedMap`; that map is continuous, so it extends to the completions.

This is the completion-level companion of `TauCeti.Huber.weightedMap`. The subring-level map is
not enough on its own: `TauCeti.Huber.restrictedMvPowerSeriesCompletion` — the object
`IsStronglyNoetherian` is stated over, written `A⟨X₁,…,Xₖ⟩` — is a completion, so any statement
natural in `A` has to live here. -/
noncomputable def weightedMapCompletion (hφ : Continuous φ) (hT : IsWeightFamily T)
    (hS : IsWeightFamily S) (hTS : ∀ i, φ '' T i ⊆ S i) :
    UniformSpace.Completion (weightedRestrictedSubring T hT) →+*
      UniformSpace.Completion (weightedRestrictedSubring S hS) :=
  UniformSpace.Completion.mapRingHom (weightedMap hφ hT hS hTS)
    (continuous_weightedMap hφ hT hS hTS)

/-- The value of `TauCeti.Huber.weightedMapCompletion` on the canonical image of a weighted
restricted series: it agrees with `TauCeti.Huber.weightedMap`. -/
@[simp]
theorem weightedMapCompletion_coe (hφ : Continuous φ) (hT : IsWeightFamily T)
    (hS : IsWeightFamily S) (hTS : ∀ i, φ '' T i ⊆ S i) (f : weightedRestrictedSubring T hT) :
    weightedMapCompletion hφ hT hS hTS f = weightedMap hφ hT hS hTS f :=
  UniformSpace.Completion.mapRingHom_coe _ _

/-- `TauCeti.Huber.weightedMapCompletion` is continuous, so it is a morphism of *topological*
rings. -/
theorem continuous_weightedMapCompletion (hφ : Continuous φ) (hT : IsWeightFamily T)
    (hS : IsWeightFamily S) (hTS : ∀ i, φ '' T i ⊆ S i) :
    Continuous (weightedMapCompletion hφ hT hS hTS) :=
  UniformSpace.Completion.continuous_map

/-- `TauCeti.Huber.weightedMapCompletion` commutes with the structure maps from `A` and `B`. -/
@[simp]
theorem weightedMapCompletion_comp_algebraMap (hφ : Continuous φ) (hT : IsWeightFamily T)
    (hS : IsWeightFamily S) (hTS : ∀ i, φ '' T i ⊆ S i) :
    (weightedMapCompletion hφ hT hS hTS).comp
        (algebraMap A (UniformSpace.Completion (weightedRestrictedSubring T hT))) =
      (algebraMap B (UniformSpace.Completion (weightedRestrictedSubring S hS))).comp φ := by
  ext a
  simp [algebraMap_completion_weightedRestrictedSubring_apply]

/-- **The identity law**: the map induced by `RingHom.id` is the identity. -/
@[simp]
theorem weightedMapCompletion_id (hT : IsWeightFamily T) :
    weightedMapCompletion (φ := RingHom.id A)
        (by simpa only [RingHom.coe_id] using continuous_id) hT hT
        (fun _ ↦ by simpa only [RingHom.coe_id] using (Set.image_id _).subset)
      = RingHom.id (UniformSpace.Completion (weightedRestrictedSubring T hT)) := by
  simp only [weightedMapCompletion, weightedMap_id]
  exact UniformSpace.Completion.mapRingHom_id

/-- **The composition law**: composing the maps induced by `φ` and `ψ` gives the map induced by
`ψ ∘ φ`. Stated in the collapsing direction, matching
`UniformSpace.Completion.mapRingHom_comp`, so that a composite normalizes to a single induced
map. With `TauCeti.Huber.weightedMapCompletion_id` this is what makes `A⟨X⟩_T` functorial in the
pair `(A, T)` at the level of completions — the §0.4 weighted restricted-series functoriality.

This is **not** Remark 8.29's naturality, which varies the *module* with the coefficient ring
fixed.

A caller holding a weight hypothesis in the form `φ '' T i ⊆ S i` converts it with
`Set.image_subset_iff`. -/
@[simp]
theorem weightedMapCompletion_comp {C : Type*} [CommRing C] [TopologicalSpace C]
    [NonarchimedeanRing C] {ψ : B →+* C} {R : Fin k → Set C} (hφ : Continuous φ)
    (hψ : Continuous ψ) (hT : IsWeightFamily T) (hS : IsWeightFamily S) (hR : IsWeightFamily R)
    (hTS : ∀ i, T i ⊆ φ ⁻¹' S i) (hSR : ∀ i, S i ⊆ ψ ⁻¹' R i) :
    (weightedMapCompletion hψ hS hR fun i ↦ Set.image_subset_iff.mpr (hSR i)).comp
        (weightedMapCompletion hφ hT hS fun i ↦ Set.image_subset_iff.mpr (hTS i))
      = weightedMapCompletion (φ := ψ.comp φ)
          (by simpa only [RingHom.coe_comp] using hψ.comp hφ) hT hR
          (fun i ↦ Set.image_subset_iff.mpr ((hTS i).trans (Set.preimage_mono (hSR i)))) := by
  have hTS' : ∀ i, φ '' T i ⊆ S i := fun i ↦ Set.image_subset_iff.mpr (hTS i)
  have hSR' : ∀ i, ψ '' S i ⊆ R i := fun i ↦ Set.image_subset_iff.mpr (hSR i)
  simp only [weightedMapCompletion, weightedMap_comp hφ hψ hT hS hR hTS' hSR']
  exact UniformSpace.Completion.mapRingHom_comp _ _

/-- **The isomorphism `A⟨X⟩_T ≃+* B⟨X⟩_S` induced by a bicontinuous ring isomorphism.** On the
canonical image of `A⟨X⟩_T` it acts coefficientwise, by
`TauCeti.Huber.weightedMapCompletion_coe`; on a general element of the completion it is the
induced map and nothing more.

Continuity of `e` and of `e.symm` are separate hypotheses: a `RingEquiv` is not assumed to be a
homeomorphism, so continuity of `e.symm` does not follow from continuity of `e`. Both are then
consumed, because `TauCeti.Huber.weightedMapCompletion` goes through
`UniformSpace.Completion.mapRingHom`, which induces nothing from a discontinuous map.

This is the `RingEquiv` packaging of `TauCeti.Huber.weightedMapCompletion`: the two induced maps
are mutually inverse by `TauCeti.Huber.weightedMapCompletion_comp` and
`TauCeti.Huber.weightedMapCompletion_id`. -/
noncomputable def weightedMapCompletionEquiv (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i) :
    UniformSpace.Completion (weightedRestrictedSubring T hT) ≃+*
      UniformSpace.Completion (weightedRestrictedSubring S hS) :=
  RingEquiv.ofRingHom
    (weightedMapCompletion (φ := (e : A →+* B)) he hT hS hTS)
    (weightedMapCompletion (φ := (e.symm : B →+* A)) he' hS hT hST)
    (by
      rw [weightedMapCompletion_comp he' he hS hT hS
        (fun i ↦ Set.image_subset_iff.mp (hST i)) (fun i ↦ Set.image_subset_iff.mp (hTS i))]
      simp)
    (by
      rw [weightedMapCompletion_comp he he' hT hS hT
        (fun i ↦ Set.image_subset_iff.mp (hTS i)) (fun i ↦ Set.image_subset_iff.mp (hST i))]
      simp)

/-- **The forward direction of `TauCeti.Huber.weightedMapCompletionEquiv`** is the induced map
`TauCeti.Huber.weightedMapCompletion`; combined with
`TauCeti.Huber.weightedMapCompletion_coe` this describes its action on canonical images of
`A⟨X⟩_T`. -/
@[simp]
theorem weightedMapCompletionEquiv_apply (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i)
    (x : UniformSpace.Completion (weightedRestrictedSubring T hT)) :
    weightedMapCompletionEquiv e he he' hT hS hTS hST x
      = weightedMapCompletion (φ := (e : A →+* B)) he hT hS hTS x := by
  simp only [weightedMapCompletionEquiv, RingEquiv.ofRingHom_apply]

/-- **The inverse direction of `TauCeti.Huber.weightedMapCompletionEquiv`** is the map induced by
`e.symm`. -/
@[simp]
theorem weightedMapCompletionEquiv_symm_apply (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i)
    (y : UniformSpace.Completion (weightedRestrictedSubring S hS)) :
    (weightedMapCompletionEquiv e he he' hT hS hTS hST).symm y
      = weightedMapCompletion (φ := (e.symm : B →+* A)) he' hS hT hST y := by
  simp only [weightedMapCompletionEquiv, RingEquiv.ofRingHom_symm_apply]

/-- `TauCeti.Huber.weightedMapCompletionEquiv` is continuous. -/
theorem continuous_weightedMapCompletionEquiv (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i) :
    Continuous (weightedMapCompletionEquiv e he he' hT hS hTS hST) :=
  (continuous_weightedMapCompletion ..).congr fun _ ↦ (weightedMapCompletionEquiv_apply ..).symm

/-- The inverse of `TauCeti.Huber.weightedMapCompletionEquiv` is continuous. -/
theorem continuous_weightedMapCompletionEquiv_symm (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i) :
    Continuous (weightedMapCompletionEquiv e he he' hT hS hTS hST).symm :=
  (continuous_weightedMapCompletion ..).congr fun _ ↦
    (weightedMapCompletionEquiv_symm_apply ..).symm

-- Not `@[simp]`: `weightedMapCompletionEquiv_apply` already simplifies the left-hand side, so
-- `simpNF` rejects the tag (`simp` closes the equation via `weightedMapCompletionEquiv_apply`,
-- `weightedMapCompletion_coe`, and `weightedMap_weightedC`). Stated for explicit `rw` use.
/-- `TauCeti.Huber.weightedMapCompletionEquiv` maps the constant series `a` to the constant
series `e a`. -/
theorem weightedMapCompletionEquiv_coe_weightedC (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i)
    (a : A) :
    weightedMapCompletionEquiv e he he' hT hS hTS hST (weightedC T hT a) =
      weightedC S hS (e a) :=
  (weightedMapCompletionEquiv_apply e he he' hT hS hTS hST _).trans
    ((weightedMapCompletion_coe he hT hS hTS _).trans
      (congrArg ((↑) : weightedRestrictedSubring S hS →
          UniformSpace.Completion (weightedRestrictedSubring S hS))
        (weightedMap_weightedC he hTS a)))

-- Not `@[simp]`: `weightedMapCompletionEquiv_apply` already simplifies the left-hand side, so
-- `simpNF` rejects the tag (`simp` closes the equation via `weightedMapCompletionEquiv_apply`,
-- `weightedMapCompletion_coe`, and `weightedMap_weightedX`). Stated for explicit `rw` use.
/-- `TauCeti.Huber.weightedMapCompletionEquiv` fixes the `i`-th variable. -/
theorem weightedMapCompletionEquiv_coe_weightedX (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, (e : A →+* B) '' T i ⊆ S i) (hST : ∀ i, (e.symm : B →+* A) '' S i ⊆ T i)
    (i : Fin k) :
    weightedMapCompletionEquiv e he he' hT hS hTS hST (weightedX T hT i) =
      weightedX S hS i :=
  (weightedMapCompletionEquiv_apply e he he' hT hS hTS hST _).trans
    ((weightedMapCompletion_coe he hT hS hTS _).trans
      (congrArg ((↑) : weightedRestrictedSubring S hS →
          UniformSpace.Completion (weightedRestrictedSubring S hS))
        (weightedMap_weightedX he hTS i)))

end Functoriality

/-! ### Dense inducing coefficient maps -/

section DenseInducing

open Filter Topology UniformSpace

variable {k} {A}
variable {B : Type*} [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B] {φ : A →+* B}

/-- **An inducing ring map induces an inducing map on restricted power series.** If the topology
of `A` is pulled back from `B` along `φ`, then the topology of the uncompleted ring of restricted
power series over `A` is pulled back from the one over `B` along the coefficientwise map. -/
-- A basic neighbourhood `U⟨X⟩` contains the preimage of `V⟨X⟩` as soon as `φ⁻¹ V ⊆ U`.
theorem _root_.Topology.IsInducing.weightedMap_one_weight (hφ : IsInducing φ) :
    IsInducing (weightedMap (k := k) hφ.continuous isWeightFamily_one_weight
      isWeightFamily_one_weight fun _ ↦ by simp) := by
  set F := weightedMap (k := k) hφ.continuous isWeightFamily_one_weight
    isWeightFamily_one_weight fun _ ↦ by simp
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr <| le_antisymm
    (map_zero F ▸ (continuous_weightedMap ..).tendsto 0).le_comap ?_
  refine (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).ge_iff.mpr
    fun U _ ↦ ?_
  -- `φ` is inducing, so `U` contains `φ⁻¹ V` for an open subgroup `V` of `B`
  have hU : (U : Set A) ∈ comap φ (𝓝 0) := by
    rw [← map_zero φ, ← hφ.nhds_eq_comap]
    exact U.mem_nhds_zero
  obtain ⟨W, hW, hWU⟩ := mem_comap.mp hU
  obtain ⟨V, hVW⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
  refine mem_comap.mpr ⟨_, (hasBasis_nhds_zero_weightedTopology
    isWeightFamily_one_weight).mem_of_mem (i := V) trivial, fun f hf ↦ ?_⟩
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_weightedNhd, weightMul_one_weight,
    OpenAddSubgroup.mem_toAddSubgroup, F, coe_weightedMap, MvPowerSeries.coeff_map] at hf ⊢
  exact fun ν ↦ hWU (hVW (hf ν))

/-- **A ring map with dense range induces a map with dense range on restricted power series**:
the coefficientwise map between the uncompleted rings of restricted power series over `A` and
over `B` has dense range when `φ : A → B` does. -/
-- A restricted series over `B` has only finitely many coefficients outside a given open subgroup
-- `V`; approximating those by values of `φ` gives a polynomial over `A` whose image agrees with
-- the series up to `V⟨X⟩`.
theorem _root_.DenseRange.weightedMap_one_weight (hφ : DenseRange φ) (hφc : Continuous φ) :
    DenseRange (weightedMap (k := k) hφc isWeightFamily_one_weight
      isWeightFamily_one_weight fun _ ↦ by simp) := by
  classical
  intro g
  rw [mem_closure_iff_nhds_basis (by
    simpa only [← nhds_translation_add_neg g] using
      (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).comap (· + -g))]
  intro V _
  -- approximate every coefficient of `g` by a value of `φ`
  have ha (ν : Fin k →₀ ℕ) :
      ∃ a : A, φ a - MvPowerSeries.coeff ν (g : MvPowerSeries (Fin k) B) ∈ V :=
    hφ.exists_mem_open (V.isOpen.preimage (continuous_sub_right _))
      ⟨MvPowerSeries.coeff ν (g : MvPowerSeries (Fin k) B), by simp⟩
  choose a ha using ha
  -- only the finitely many coefficients of `g` outside `V` need correcting
  have hbad : {ν | MvPowerSeries.coeff ν (g : MvPowerSeries (Fin k) B) ∉ V}.Finite := by
    simpa using (mem_weightedRestrictedSubring.mp g.property).finite_coeff_notMem V
  let p : MvPolynomial (Fin k) A := ∑ ν ∈ hbad.toFinset, MvPolynomial.monomial ν (a ν)
  refine ⟨_, ⟨weightedPolynomialHom _ isWeightFamily_one_weight p, rfl⟩, ?_⟩
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_weightedNhd]
  intro ν
  simp only [weightMul_one_weight, OpenAddSubgroup.mem_toAddSubgroup, ← sub_eq_add_neg,
    AddSubgroupClass.coe_sub, map_sub, coe_weightedMap, MvPowerSeries.coeff_map,
    coe_weightedPolynomialHom, MvPolynomial.coeff_coe, p, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hν
  · exact ha ν
  · rw [map_zero, zero_sub, neg_mem_iff]
    by_contra hc
    exact hν (hbad.mem_toFinset.mpr hc)

section Compare

attribute [local instance] AbstractCompletion.uniformStruct

/-- The completion of the uncompleted restricted-series ring over `B`, seen through the
coefficientwise map, is an abstract completion of the one over `A` when `φ` is dense inducing. -/
private noncomputable def restrictedCompletionPkg (hφ : IsDenseInducing φ) :
    AbstractCompletion
      (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) where
  space := restrictedMvPowerSeriesCompletion k B
  coe := (↑) ∘ weightedMap hφ.continuous isWeightFamily_one_weight isWeightFamily_one_weight
    fun _ ↦ by simp
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := (Completion.isUniformInducing_coe _).comp
    (AddMonoidHom.isUniformInducing_of_isInducing hφ.isInducing.weightedMap_one_weight)
  dense := Completion.denseRange_coe.comp (hφ.dense.weightedMap_one_weight hφ.continuous)
    (Completion.continuous_coe _)

/-- The comparison of the two completions of the uncompleted restricted-series ring over `A` is
`weightedMapCompletion`. -/
private theorem coe_compareEquiv_restrictedCompletionPkg (hφ : IsDenseInducing φ) :
    ⇑(Completion.cPkg.compareEquiv (restrictedCompletionPkg (k := k) hφ)) =
      weightedMapCompletion (k := k) hφ.continuous
        isWeightFamily_one_weight isWeightFamily_one_weight
        fun _ ↦ by simp :=
  Completion.ext (Y := restrictedMvPowerSeriesCompletion k B)
    (Completion.cPkg.uniformContinuous_compareEquiv _).continuous
    (continuous_weightedMapCompletion ..) fun f ↦
      (Completion.cPkg.compare_coe _ f).trans (weightedMapCompletion_coe ..).symm

variable (k) in
/-- **A dense inducing ring map `φ : A → B` induces an isomorphism
`A⟨X₁, …, Xₖ⟩ ≃+* B⟨X₁, …, Xₖ⟩`** of completed restricted power-series algebras, acting
coefficientwise (`IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv_apply`).

The main instance is the completion map `A → Â`: a nonarchimedean ring and its separated
completion have the same completed restricted power-series algebras. -/
-- The coefficientwise map `A⟨X⟩ → B⟨X⟩` is again inducing with dense range, so the completion
-- of `B⟨X⟩` is a completion of `A⟨X⟩`, and two completions of the same uniform space agree.
noncomputable def _root_.IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv
    (hφ : IsDenseInducing φ) :
    restrictedMvPowerSeriesCompletion k A ≃+* restrictedMvPowerSeriesCompletion k B where
  __ := (Completion.cPkg.compareEquiv (restrictedCompletionPkg (k := k) hφ)).toEquiv
  map_mul' x y := by
    simp only [Equiv.toFun_as_coe, UniformEquiv.coe_toEquiv,
      coe_compareEquiv_restrictedCompletionPkg, map_mul]
  map_add' x y := by
    simp only [Equiv.toFun_as_coe, UniformEquiv.coe_toEquiv,
      coe_compareEquiv_restrictedCompletionPkg, map_add]

/-- `IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv` is the coefficientwise map
`weightedMapCompletion`. -/
@[simp]
theorem _root_.IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv_apply
    (hφ : IsDenseInducing φ) (x : restrictedMvPowerSeriesCompletion k A) :
    hφ.restrictedMvPowerSeriesCompletionEquiv k x =
      weightedMapCompletion hφ.continuous isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ by simp) x :=
  congrFun (coe_compareEquiv_restrictedCompletionPkg hφ) x

/-- `IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv` is continuous. -/
theorem _root_.IsDenseInducing.continuous_restrictedMvPowerSeriesCompletionEquiv
    (hφ : IsDenseInducing φ) : Continuous (hφ.restrictedMvPowerSeriesCompletionEquiv k) :=
  (continuous_weightedMapCompletion ..).congr fun x ↦
    (hφ.restrictedMvPowerSeriesCompletionEquiv_apply x).symm

/-- The inverse of `IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv` is continuous. -/
theorem _root_.IsDenseInducing.continuous_restrictedMvPowerSeriesCompletionEquiv_symm
    (hφ : IsDenseInducing φ) : Continuous (hφ.restrictedMvPowerSeriesCompletionEquiv k).symm :=
  -- the equivalence is built on `compareEquiv`, so its inverse is the inverse comparison
  (Completion.cPkg.uniformContinuous_compareEquiv_symm (restrictedCompletionPkg hφ)).continuous

end Compare

end DenseInducing

/-! ### Zero variables -/

section ZeroVariables

variable {A}

-- The zero-variable comparison lands in the completion of `A` for the uniform structure of its
-- additive group, which Mathlib leaves to the caller to install.
attribute [local instance] IsTopologicalAddGroup.rightUniformSpace isUniformAddGroup_of_addCommGroup

/-- **`A⟨⟩` is the separated completion of `A`**, as topological rings: the ring isomorphism
between the two completions induced by the zero-variable comparison
`weightedRestrictedSubringFinZeroEquiv`, which is a homeomorphism, through
`UniformSpace.Completion.mapRingEquiv`. -/
noncomputable def restrictedMvPowerSeriesCompletionFinZeroEquiv :
    restrictedMvPowerSeriesCompletion 0 A ≃+* UniformSpace.Completion A :=
  UniformSpace.Completion.mapRingEquiv
    (weightedRestrictedSubringFinZeroEquiv (fun _ : Fin 0 ↦ ({1} : Set A)))
    (continuous_weightedRestrictedSubringFinZeroEquiv _)
    (continuous_weightedRestrictedSubringFinZeroEquiv_symm _)

/-- On the canonical image of a restricted series, the comparison of completions is the
comparison of the rings underneath. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionFinZeroEquiv_coe
    (f : weightedRestrictedSubring (fun _ : Fin 0 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    restrictedMvPowerSeriesCompletionFinZeroEquiv (f : restrictedMvPowerSeriesCompletion 0 A) =
      ((weightedRestrictedSubringFinZeroEquiv (fun _ : Fin 0 ↦ ({1} : Set A)) f : A) :
        UniformSpace.Completion A) := by
  simp only [restrictedMvPowerSeriesCompletionFinZeroEquiv]
  exact UniformSpace.Completion.map_coe (uniformContinuous_addMonoidHom_of_continuous
    (continuous_weightedRestrictedSubringFinZeroEquiv _)) f

/-- On the canonical image of an element of `A`, the inverse comparison is the canonical image of
the inverse ring comparison. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionFinZeroEquiv_symm_coe (a : A) :
    (restrictedMvPowerSeriesCompletionFinZeroEquiv (A := A)).symm (a : UniformSpace.Completion A) =
      ((weightedRestrictedSubringFinZeroEquiv (fun _ : Fin 0 ↦ ({1} : Set A))).symm a :
        restrictedMvPowerSeriesCompletion 0 A) := by
  simp only [restrictedMvPowerSeriesCompletionFinZeroEquiv]
  exact UniformSpace.Completion.map_coe (uniformContinuous_addMonoidHom_of_continuous
    (continuous_weightedRestrictedSubringFinZeroEquiv_symm _)) a

/-- The comparison of completions is continuous. -/
theorem continuous_restrictedMvPowerSeriesCompletionFinZeroEquiv :
    Continuous (restrictedMvPowerSeriesCompletionFinZeroEquiv (A := A)) := by
  simp only [restrictedMvPowerSeriesCompletionFinZeroEquiv]
  exact UniformSpace.Completion.continuous_mapRingEquiv _ _ _

/-- Its inverse is continuous. -/
theorem continuous_restrictedMvPowerSeriesCompletionFinZeroEquiv_symm :
    Continuous (restrictedMvPowerSeriesCompletionFinZeroEquiv (A := A)).symm := by
  simp only [restrictedMvPowerSeriesCompletionFinZeroEquiv]
  exact UniformSpace.Completion.continuous_mapRingEquiv_symm _ _ _

end ZeroVariables

section Subring

open UniformSpace Filter Topology

variable {k A}

/-- A subring of the completion of `A⟨X⟩_T` containing the constants and the variables is dense:
it contains the polynomials, whose image is dense. -/
theorem dense_of_forall_weightedX_mem {T : Fin k → Set A} (hT : IsWeightFamily T)
    {R : Subring (Completion (weightedRestrictedSubring T hT))}
    (hC : ∀ a, algebraMap A (Completion (weightedRestrictedSubring T hT)) a ∈ R)
    (hX : ∀ i, ((weightedX T hT i : weightedRestrictedSubring T hT) :
      Completion (weightedRestrictedSubring T hT)) ∈ R) :
    Dense (R : Set (Completion (weightedRestrictedSubring T hT))) := by
  have hpoly (p : MvPolynomial (Fin k) A) : ((weightedPolynomialHom T hT p :
      weightedRestrictedSubring T hT) : Completion (weightedRestrictedSubring T hT)) ∈ R := by
    -- Write the composite inclusion as polynomial evaluation and apply `eval₂_mem`.
    have h := MvPolynomial.eval₂_mem (p := p) (s := R)
      (f := (Completion.coeRingHom.comp (weightedPolynomialHom T hT)).comp MvPolynomial.C)
      (fun ν _ ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, weightedPolynomialHom_C]
        exact algebraMap_completion_weightedRestrictedSubring_apply _ _ hT (p.coeff ν) ▸
          hC (p.coeff ν))
      (v := Completion.coeRingHom.comp (weightedPolynomialHom T hT) ∘ MvPolynomial.X)
      (fun i ↦ by
        rw [Function.comp_apply, RingHom.comp_apply, weightedPolynomialHom_X]
        exact hX i)
    rwa [← MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eta] at h
  exact Completion.denseRange_coe.dense_of_mapsTo (Completion.continuous_coe _)
    (dense_weightedPolynomials hT) (by
      intro f hf
      obtain ⟨p, hp⟩ := (weightedPolynomialsEquiv hT).surjective ⟨f, hf⟩
      have hp' := congrArg
        (fun z : weightedPolynomials T hT ↦ (z : weightedRestrictedSubring T hT)) hp
      rw [coe_weightedPolynomialsEquiv] at hp'
      simpa only [hp', SetLike.mem_coe] using hpoly p)

/-- A subring of the completion of `A⟨X⟩_T` that is a neighbourhood of zero and contains the
constants and the variables is everything: it is dense by
`TauCeti.Huber.dense_of_forall_weightedX_mem`, and closed, being an open subgroup. -/
theorem mem_of_mem_nhds_of_forall_weightedX_mem {T : Fin k → Set A}
    (hT : IsWeightFamily T)
    {R : Subring (Completion (weightedRestrictedSubring T hT))}
    (hR : (R : Set (Completion (weightedRestrictedSubring T hT))) ∈ 𝓝 0)
    (hC : ∀ a, algebraMap A (Completion (weightedRestrictedSubring T hT)) a ∈ R)
    (hX : ∀ i, ((weightedX T hT i : weightedRestrictedSubring T hT) :
      Completion (weightedRestrictedSubring T hT)) ∈ R)
    (y : Completion (weightedRestrictedSubring T hT)) : y ∈ R :=
  closure_minimal (fun _ hx ↦ hx)
    (R.toAddSubgroup.isClosed_of_isOpen (R.toAddSubgroup.isOpen_of_mem_nhds hR))
    (dense_of_forall_weightedX_mem hT hC hX y)

end Subring

/-! ### The discrete case

Over a discrete nonarchimedean ring `A`, `A⟨X⟩_T` is discrete (hence complete and Hausdorff for its
right additive uniformity) and coincides with the polynomial ring `A[X₁, …, Xₖ]`, so its completion
`Â⟨X⟩_T` is likewise canonically isomorphic to `A[X₁, …, Xₖ]`. -/

section Discrete

open UniformSpace

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [DiscreteTopology A]
  {k : ℕ}

/-- Over a discrete ring `A`, the completed weighted restricted power-series ring `Â⟨X₁, …, Xₖ⟩_T`
is canonically isomorphic to the polynomial ring `A[X₁, …, Xₖ]`. -/
noncomputable def weightedPolynomialCompletionEquivOfDiscrete
    (T : Fin k → Set A) (hT : IsWeightFamily T) :
    MvPolynomial (Fin k) A ≃+* Completion (weightedRestrictedSubring T hT) :=
  have : DiscreteUniformity (weightedRestrictedSubring T hT) :=
    IsRightUniformAddGroup.discreteUniformity
  (weightedPolynomialEquivOfDiscrete T hT).trans
    (Completion.completeRingEquivSelf (weightedRestrictedSubring T hT)).symm

/-- `weightedPolynomialCompletionEquivOfDiscrete` acts by the polynomial inclusion followed by the
canonical map into the completion. -/
@[simp]
theorem weightedPolynomialCompletionEquivOfDiscrete_apply
    {T : Fin k → Set A} {hT : IsWeightFamily T} (p : MvPolynomial (Fin k) A) :
    weightedPolynomialCompletionEquivOfDiscrete T hT p =
      (weightedPolynomialHom T hT p : Completion (weightedRestrictedSubring T hT)) := by
  have : DiscreteUniformity (weightedRestrictedSubring T hT) :=
    IsRightUniformAddGroup.discreteUniformity
  simp [weightedPolynomialCompletionEquivOfDiscrete]

/-- `weightedPolynomialCompletionEquivOfDiscrete` carries a constant polynomial `C a` to
`algebraMap A Â⟨X⟩_T a`. -/
theorem weightedPolynomialCompletionEquivOfDiscrete_C
    {T : Fin k → Set A} {hT : IsWeightFamily T} (a : A) :
    weightedPolynomialCompletionEquivOfDiscrete T hT (MvPolynomial.C a) =
      algebraMap A (Completion (weightedRestrictedSubring T hT)) a := by
  rw [weightedPolynomialCompletionEquivOfDiscrete_apply, weightedPolynomialHom_C,
    algebraMap_completion_weightedRestrictedSubring_apply]

/-- `weightedPolynomialCompletionEquivOfDiscrete` carries each variable `X i` to the completed
weighted variable `weightedX T hT i`. -/
theorem weightedPolynomialCompletionEquivOfDiscrete_X
    {T : Fin k → Set A} {hT : IsWeightFamily T} (i : Fin k) :
    weightedPolynomialCompletionEquivOfDiscrete T hT (MvPolynomial.X i) =
      (weightedX T hT i : Completion (weightedRestrictedSubring T hT)) := by
  rw [weightedPolynomialCompletionEquivOfDiscrete_apply, weightedPolynomialHom_X]

/-- Transport `ψ : A[X] →ₐ[A] B` along `(weightedPolynomialCompletionEquivOfDiscrete T hT).symm`. -/
noncomputable def weightedCompletionQuotientHom {B : Type*} [CommRing B]
    (T : Fin k → Set A) (hT : IsWeightFamily T) {φ : A →+* B}
    (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B) :
    Completion (weightedRestrictedSubring T hT) →+* B :=
  letI : Algebra A B := φ.toAlgebra
  ψ.toRingHom.comp (weightedPolynomialCompletionEquivOfDiscrete T hT).symm.toRingHom

/-- Between discrete rings, a surjective `A[X₁, …, Xₖ] →ₐ[A] B` gives an open quotient map. -/
theorem isOpenQuotientMap_weightedCompletionQuotientHom {B : Type*} [CommRing B]
    [TopologicalSpace B] [DiscreteTopology B] (T : Fin k → Set A) (hT : IsWeightFamily T)
    {φ : A →+* B} (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B)
    (hψ : Function.Surjective ψ) :
    IsOpenQuotientMap (weightedCompletionQuotientHom T hT ψ) := by
  let _ : Algebra A B := φ.toAlgebra
  have : DiscreteUniformity (weightedRestrictedSubring T hT) :=
    IsRightUniformAddGroup.discreteUniformity
  exact ⟨hψ.comp (weightedPolynomialCompletionEquivOfDiscrete T hT).symm.surjective,
    continuous_of_discreteTopology, fun _ _ ↦ isOpen_discrete _⟩

/-- `weightedCompletionQuotientHom` restricts to `φ` on scalars. -/
theorem weightedCompletionQuotientHom_algebraMap {B : Type*} [CommRing B]
    (T : Fin k → Set A) (hT : IsWeightFamily T) {φ : A →+* B}
    (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B) (a : A) :
    weightedCompletionQuotientHom T hT ψ
      (algebraMap A (Completion (weightedRestrictedSubring T hT)) a) = φ a := by
  let _ : Algebra A B := φ.toAlgebra
  simp only [weightedCompletionQuotientHom,
    ← weightedPolynomialCompletionEquivOfDiscrete_C (T := T) (hT := hT),
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    RingHom.algebraMap_toAlgebra]

/-- `weightedCompletionQuotientHom` sends the `i`-th restricted variable `weightedX T hT i` to
`ψ (MvPolynomial.X i)`. -/
theorem weightedCompletionQuotientHom_weightedX {B : Type*} [CommRing B]
    (T : Fin k → Set A) (hT : IsWeightFamily T) {φ : A →+* B}
    (ψ : letI : Algebra A B := φ.toAlgebra; MvPolynomial (Fin k) A →ₐ[A] B) (i : Fin k) :
    weightedCompletionQuotientHom T hT ψ
      (weightedX T hT i : Completion (weightedRestrictedSubring T hT)) =
      ψ (MvPolynomial.X i) := by
  let _ : Algebra A B := φ.toAlgebra
  simp only [weightedCompletionQuotientHom,
    ← weightedPolynomialCompletionEquivOfDiscrete_X (T := T) (hT := hT),
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply]

end Discrete

end TauCeti.Huber
