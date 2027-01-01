/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.RingTheory.Huber.Completion.Basic
public import TauCeti.RingTheory.Huber.Henselian.Basic
public import TauCeti.RingTheory.Huber.Pair.Henselization
import TauCeti.Topology.Algebra.UniformRing

/-!
# Henselization does not change the completion

Let `A` be a Huber ring, `P = (A₀, I)` a pair of definition and `ι : A → Aʰ` the henselization of
`A` along `P` (`TauCeti.Huber.PairOfDefinition.Henselization`). The completion of `ι` is an
isomorphism of topological `A`-algebras `Â ≃ (Aʰ)^`. It carries the completed ring of definition
`Â₀` onto the completed ring of definition of `Aʰ`, and for a Huber pair `(A, A⁺)` it carries the
completed plus ring `Â⁺` onto the completion of the plus ring `(A⁺)ʰ` of the henselized pair
(`TauCeti.Huber.Pair.henselization`). So the completion of `(A, A⁺)ʰ` is `(Â, Â⁺)`.

The isomorphism comes from universal properties alone. Its inverse is the continuous extension to
`(Aʰ)^` of the lift `Aʰ → Â` of the completion map of `A`, which exists because the complete
Hausdorff Huber ring `Â` is henselian (`TauCeti.Huber.isHenselian_of_completeSpace`). Both
composites are the identity on a dense subring: on `A` directly, and on `Aʰ` by uniqueness in the
universal property of the henselization, `(Aʰ)^` being henselian too.

The compatibility with rings of definition uses one further, algebraic, input: the quotients
`A₀ / Iⁿ → A₀ʰ / Iⁿ A₀ʰ` are bijective (`TauCeti.Henselization.quotientPowEquiv`). So every point
of the ring of definition of `Aʰ` is congruent to a point of `A₀` modulo every power of the ideal
of definition, and the image of `A₀` is dense in it
(`TauCeti.Huber.PairOfDefinition.Henselization.pairOfDefinition_ringOfDefinition_subset_closure`).
Injectivity of the same quotient maps shows likewise that the image of `Iⁿ` is dense in `Iⁿ A₀ʰ`
(`TauCeti.Huber.PairOfDefinition.Henselization.pairOfDefinition_idealImage_subset_closure`).

## Main definitions

* `TauCeti.Huber.PairOfDefinition.Henselization.completionEquiv P`: the isomorphism of
  topological `A`-algebras `Â ≃ (Aʰ)^` induced by `ι`.

## Main results

* `TauCeti.Huber.PairOfDefinition.Henselization.completionEquiv_apply`: the isomorphism is the
  completion `Completion.map ι` of `ι`.
* `TauCeti.Huber.PairOfDefinition.Henselization.completionEquiv_coe` and
  `TauCeti.Huber.PairOfDefinition.Henselization.completionEquiv_symm_coe`: the isomorphism restricts
  on `A` to `ι`, and its inverse restricts on `Aʰ` to the lift of the completion map of `A`.
* `TauCeti.Huber.PairOfDefinition.Henselization.isDenseInducing_algebraMap`: `ι` is a dense
  inducing map; the topology of `A` is induced from `Aʰ`, and `A` is dense in `Aʰ`.
* `TauCeti.Huber.Pair.denseRange_henselizationHom`: hence the canonical morphism of Huber pairs
  `(A, A⁺) → (A, A⁺)ʰ` has dense range.
* `TauCeti.Huber.PairOfDefinition.Henselization.map_completionRingOfDefinition_completionEquiv`:
  the isomorphism carries `Â₀` onto the completed ring of definition of `Aʰ`.
* `TauCeti.Huber.PairOfDefinition.Henselization.map_completionIdealImage_completionEquiv`: it
  carries the closure of the image of `Iⁿ` onto that of the `n`-th power of the ideal of definition
  of `Aʰ`, so it identifies the completed pairs of definition.
* `TauCeti.Huber.Pair.map_completionPlus_completionEquiv`: it carries `Â⁺` onto the completion of
  `(A⁺)ʰ`, so the completion of `(A, A⁺)ʰ` is `(Â, Â⁺)`.

## Implementation notes

`Aʰ` carries only a topology; it is given the uniform structure of its additive group
(`IsTopologicalAddGroup.rightUniformSpace`), the only one compatible with its topology that makes
it a uniform additive group.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §3.1, Lemma 3.1.3.ii.
* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Lemma 7.2.5.
-/

public section

open UniformSpace Topology

universe u

namespace TauCeti.Huber.PairOfDefinition.Henselization

/-! ### The uniform structure of the henselization -/

section Uniform

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A)

/-- The uniform structure of `Aʰ`: the uniformity of its topological additive group. -/
noncomputable instance : UniformSpace P.Henselization :=
  IsTopologicalAddGroup.rightUniformSpace _

instance : IsUniformAddGroup P.Henselization :=
  isUniformAddGroup_of_addCommGroup

/-- Multiplication by an element of `A` is uniformly continuous on `Aʰ`; this makes `(Aʰ)^` an
`A`-algebra. -/
instance : UniformContinuousConstSMul A P.Henselization :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _

end Uniform

/-! ### The comparison of completions -/

section Completion

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  (P : PairOfDefinition A)

/-- The canonical map `ι : A → Aʰ` is uniformly continuous, for the uniform structure of the
additive group of `Aʰ`. -/
theorem uniformContinuous_algebraMap :
    UniformContinuous (algebraMap A P.Henselization) :=
  uniformContinuous_addMonoidHom_of_continuous (continuous_algebraMap P)

/-- The continuous extension `Aʰ → Â` of the completion map of `A`. The pair of definition `P`
makes `A`, hence `Â`, a Huber ring, and `Â` is henselian, being complete. -/
private noncomputable abbrev liftCompletion : P.Henselization →+* Completion A :=
  have : IsHuberRing A := ⟨⟨P⟩⟩
  lift P Completion.coeRingHom Completion.continuous_coeRingHom

private theorem continuous_liftCompletion : Continuous (liftCompletion P) :=
  have : IsHuberRing A := ⟨⟨P⟩⟩
  continuous_lift P Completion.continuous_coeRingHom

/-- **Henselization does not change the completion.** The completion of the canonical map
`ι : A → Aʰ` is an isomorphism of topological `A`-algebras `Â ≃ (Aʰ)^`. Its inverse extends the
lift `Aʰ → Â` of the completion map of `A`
(`TauCeti.Huber.PairOfDefinition.Henselization.completionEquiv_symm_coe`). -/
noncomputable def completionEquiv : Completion A ≃A[A] Completion P.Henselization where
  toAlgEquiv := AlgEquiv.ofCommutes
    (RingEquiv.ofRingHom
      (Completion.mapRingHom (algebraMap A P.Henselization) (continuous_algebraMap P))
      (Completion.extensionHom (liftCompletion P) (continuous_liftCompletion P))
      (by
        -- On `Aʰ`, both maps extend the completion map of `A` to a continuous map into the
        -- henselian ring `(Aʰ)^`.
        refine Completion.ringHom_ext_of_continuous (Completion.continuous_map.comp
          Completion.continuous_extension) continuous_id (ringHom_ext P
            ((Completion.continuous_map.comp Completion.continuous_extension).comp
              Completion.continuous_coeRingHom) Completion.continuous_coeRingHom
            (RingHom.ext fun a ↦ ?_))
        simp [Completion.extensionHom_coe, Completion.map_coe (uniformContinuous_algebraMap P)])
      (by
        refine Completion.ringHom_ext_of_continuous (Completion.continuous_extension.comp
          Completion.continuous_map) continuous_id (RingHom.ext fun a ↦ ?_)
        simp [Completion.map_coe (uniformContinuous_algebraMap P), Completion.extensionHom_coe]))
    (fun a ↦ by
      simp [Completion.algebraMap_def, Completion.map_coe (uniformContinuous_algebraMap P)])
  continuous_toFun := Completion.continuous_map
  continuous_invFun := Completion.continuous_extension

/-- `completionEquiv` is the completion `Completion.map ι` of the canonical map `ι : A → Aʰ`. -/
theorem completionEquiv_apply (x : Completion A) :
    completionEquiv P x = Completion.map (algebraMap A P.Henselization) x :=
  (rfl)

/-- On `A`, `completionEquiv` is the canonical map `ι : A → Aʰ`. -/
@[simp]
theorem completionEquiv_coe (a : A) :
    completionEquiv P a = (algebraMap A P.Henselization a : Completion P.Henselization) :=
  Completion.map_coe (uniformContinuous_algebraMap P) a

/-- On `Aʰ`, the inverse of `completionEquiv` is the continuous extension
`TauCeti.Huber.PairOfDefinition.Henselization.lift` of the completion map of `A`. -/
@[simp]
theorem completionEquiv_symm_coe [IsHuberRing A] (x : P.Henselization) :
    (completionEquiv P).symm x =
      lift P Completion.coeRingHom Completion.continuous_coeRingHom x :=
  Completion.extensionHom_coe _ (continuous_liftCompletion P) x

/-! ### Rings and ideals of definition -/

/-- `completionEquiv` carries the closure of the image of `S ⊆ A` onto the closure of the image of
`ι(S)`. -/
private theorem image_closure_coe (S : Set A) :
    completionEquiv P '' closure (((↑) : A → Completion A) '' S) =
      closure (((↑) : P.Henselization → Completion P.Henselization) ''
        (algebraMap A P.Henselization '' S)) := by
  simp [(completionEquiv P).image_closure, Set.image_image]

/-- `completionEquiv` carries the closure of the image of `S ⊆ A` onto the closure of the image of
`T ⊆ Aʰ`, as soon as `ι(S) ⊆ T` and `T` lies in the closure of the image of `ι(S)` in `(Aʰ)^`. -/
private theorem image_closure_coe_eq {S : Set A} {T : Set P.Henselization}
    (h₁ : algebraMap A P.Henselization '' S ⊆ T)
    (h₂ : ((↑) : P.Henselization → Completion P.Henselization) '' T ⊆
      closure ((↑) '' (algebraMap A P.Henselization '' S))) :
    completionEquiv P '' closure (((↑) : A → Completion A) '' S) =
      closure (((↑) : P.Henselization → Completion P.Henselization) '' T) := by
  rw [image_closure_coe]
  exact subset_antisymm (closure_mono (Set.image_mono h₁)) (closure_minimal h₂ isClosed_closure)

/-- **`completionEquiv` identifies the completed ideals of definition.** It carries the closure of
the image of `Iⁿ` onto the closure of the image of the `n`-th power of the ideal of definition of
`Aʰ`; by `TauCeti.Huber.PairOfDefinition.completionIdeal_pow`, these are the `n`-th powers of the
ideals of definition of the completed pairs. -/
theorem map_completionIdealImage_completionEquiv (n : ℕ) :
    (P.completionIdealImage n).map (completionEquiv P : Completion A →+ _) =
      (pairOfDefinition P).completionIdealImage n := by
  refine SetLike.coe_injective ?_
  rw [AddSubgroup.coe_map, coe_completionIdealImage, coe_completionIdealImage,
    AddMonoidHom.coe_ofClass]
  -- `ι(Iⁿ) ⊆ Iⁿ A₀ʰ ⊆ closure ι(Iⁿ)`.
  refine image_closure_coe_eq P ?_ ((Set.image_mono
    (pairOfDefinition_idealImage_subset_closure P n)).trans
      (image_closure_subset_closure_image (Completion.continuous_coe _)))
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (P.mem_idealImage n).mp ha
  exact (algebraMap_mem_idealImage_iff P y n).mpr hy

/-- **`completionEquiv` identifies the completed rings of definition.** It carries the closure
`Â₀` of the image of `A₀` onto the closure of the image of the ring of definition `A₀ʰ` of `Aʰ`.
This is `TauCeti.Huber.PairOfDefinition.Henselization.map_completionIdealImage_completionEquiv`
for `n = 0`. -/
theorem map_completionRingOfDefinition_completionEquiv :
    P.completionRingOfDefinition.map (completionEquiv P : Completion A →+* _) =
      (pairOfDefinition P).completionRingOfDefinition := by
  refine SetLike.coe_injective ?_
  simpa [coe_completionRingOfDefinition, coe_completionIdealImage] using
    congrArg SetLike.coe (map_completionIdealImage_completionEquiv P 0)

end Completion

/-! ### Density -/

/-- **`A → Aʰ` is a dense inducing map.** The topology of `A` is induced from `Aʰ`, and `A` is
dense in `Aʰ`. -/
theorem isDenseInducing_algebraMap {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (P : PairOfDefinition A) :
    IsDenseInducing (algebraMap A P.Henselization) := by
  -- Up to `completionEquiv`, the completion map of `Aʰ` composed with `ι` is the completion map
  -- of `A`, for the uniformity of the additive group of `A`.
  let _ : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have hcomp : ((↑) : P.Henselization → Completion P.Henselization) ∘
      algebraMap A P.Henselization = completionEquiv P ∘ ((↑) : A → Completion A) :=
    (funext (completionEquiv_coe P)).symm
  have hind : IsInducing (completionEquiv P ∘ ((↑) : A → Completion A)) :=
    (completionEquiv P).toHomeomorph.isInducing.comp (Completion.isUniformInducing_coe A).isInducing
  rw [← hcomp] at hind
  have hdense : DenseRange (completionEquiv P ∘ ((↑) : A → Completion A)) :=
    (completionEquiv P).toHomeomorph.surjective.denseRange.comp (Completion.denseRange_coe)
      (completionEquiv P).continuous
  rw [← hcomp, DenseRange, Set.range_comp] at hdense
  exact ⟨IsInducing.of_comp (continuous_algebraMap P) (Completion.continuous_coe _) hind,
    Completion.isDenseInducing_coe.dense_image.mp hdense⟩

end TauCeti.Huber.PairOfDefinition.Henselization

namespace TauCeti.Huber.Pair

open PairOfDefinition.Henselization (completionEquiv completionEquiv_symm_coe)

/-- **The canonical morphism `(A, A⁺) → (A, A⁺)ʰ` has dense range**, since `A → Aʰ` is a dense
inducing map (`TauCeti.Huber.PairOfDefinition.Henselization.isDenseInducing_algebraMap`). -/
theorem denseRange_henselizationHom {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] (S : Pair A) (P : PairOfDefinition A) :
    DenseRange (S.henselizationHom P).toRingHom := by
  rw [Hom.toRingHom_henselizationHom]
  exact (PairOfDefinition.Henselization.isDenseInducing_algebraMap P).dense

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A]

/-- **The completion of the henselization of a Huber pair is its completion.** The isomorphism
`Â ≃ (Aʰ)^` (`TauCeti.Huber.PairOfDefinition.Henselization.completionEquiv`) carries the completed
plus ring `Â⁺` onto the completion of the plus ring `(A⁺)ʰ` of `(A, A⁺)ʰ`. -/
theorem map_completionPlus_completionEquiv (S : Pair A) (P : PairOfDefinition A) :
    (completionPlus S.plus).map (completionEquiv P : Completion A →+* _) =
      completionPlus (S.henselization P).plus := by
  refine SetLike.coe_injective ?_
  simp only [Subring.coe_map, completionPlus_def, Subring.coe_topologicalClosure, RingHom.coe_coe,
    Completion.coe_coeRingHom]
  refine PairOfDefinition.Henselization.image_closure_coe_eq P ?_ ?_
  · -- `ι` maps `A⁺` into `(A⁺)ʰ`.
    rintro _ ⟨a, ha, rfl⟩
    simpa using (S.henselizationHom P).map_mem_plus a ha
  · -- The lift `Aʰ → Â` is a morphism of Huber pairs, so it maps `(A⁺)ʰ` into `Â⁺`.
    rintro _ ⟨x, hx, rfl⟩
    rw [← PairOfDefinition.Henselization.image_closure_coe,
      ← (completionEquiv P).apply_symm_apply (x : Completion P.Henselization),
      completionEquiv_symm_coe]
    refine Set.mem_image_of_mem _ ?_
    simpa [completionPlus_def] using (S.completionHom.henselizationLift P).map_mem_plus x hx

end TauCeti.Huber.Pair
