/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.Deformation.Hull
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Completing an augmented algebra at its augmentation ideal

Let `R` be a `Λ`-algebra with a surjective augmentation `R → k`, an object of
`Over (CommAlgCat.of Λ k)`, and let `J` be the kernel of the augmentation, a maximal ideal. If `R`
is Noetherian, its `J`-adic completion `R̂` is a complete Noetherian local `Λ`-algebra with maximal
ideal `J R̂` and residue field `k`, so it is an object of the complete local coefficient category
`\hat{C}_Λ` (`TauCeti.Deformation.CompleteLocalAlg.completion`).

Morphisms in `\hat{C}_Λ` out of `R̂` are the same as maps `R → A` compatible with the
augmentations (`TauCeti.Deformation.CompleteLocalAlg.completionHomEquiv`): such a map carries `J`
into the maximal ideal of `A`, so it extends uniquely to the completion, as `A` is complete. This
is how a functor represented by a Noetherian augmented algebra, such as the group algebra of a
finitely generated group or a finitely presented matrix-coefficient algebra, becomes represented
in `\hat{C}_Λ`. On Artinian coefficients the functors `h_R` and `h_{R̂}` agree, so `h_R` is
prorepresentable (`TauCeti.Deformation.CompleteLocalAlg.isProrepresentable_prorep`).

## Main definitions

* `TauCeti.Deformation.CompleteLocalAlg.completion R hR`: the completion of `R` at the kernel of its
  augmentation, an object of `\hat{C}_Λ`.
* `TauCeti.Deformation.CompleteLocalAlg.toCompletion R hR`: the canonical map `R → R̂`.
* `TauCeti.Deformation.CompleteLocalAlg.completionLift`: the extension of a map `R → A` to `R̂`.
* `TauCeti.Deformation.CompleteLocalAlg.completionHomEquiv`: `(R̂ ⟶ A) ≃ (R ⟶ A)`.
* `TauCeti.Deformation.CompleteLocalAlg.prorepCompletionIso`: the isomorphism `h_{R̂} ≅ h_R` of
  predeformation functors.

## Main results

* `TauCeti.Deformation.CompleteLocalAlg.maximalIdeal_completion`: the maximal ideal of `R̂` is
  `J R̂`.
* `TauCeti.Deformation.CompleteLocalAlg.completion_hom_ext`: morphisms out of `R̂` agreeing on `R`
  are equal.
* `TauCeti.Deformation.CompleteLocalAlg.isProrepresentable_prorep`: `h_R` is prorepresentable.

## References

* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222, §2.
* [Stacks Project, Tag 06GX](https://stacks.math.columbia.edu/tag/06GX)
-/

public section

open CategoryTheory IsLocalRing

universe u v

namespace TauCeti.Deformation

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

namespace CompleteLocalAlg

variable (R : Over (CommAlgCat.of Λ k))

/-- The augmentation `R̂ → k` of the completion of `R` at the kernel `J` of its augmentation: the
reduction `R̂ → R ⧸ J` followed by the map `R ⧸ J → k` induced by the augmentation of `R`. -/
noncomputable def completionAugmentation :
    AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left →ₐ[Λ] k :=
  (Ideal.Quotient.liftₐ _ R.hom.hom fun _ ↦ RingHom.mem_ker.mp).comp
    ((AdicCompletion.evalOneₐ (RingHom.ker (R.hom.hom : R.left →+* k))).restrictScalars Λ)

/-- The augmentation of the completion extends that of `R`. -/
@[simp]
theorem completionAugmentation_of (x : R.left) :
    completionAugmentation R
        (AdicCompletion.of (RingHom.ker (R.hom.hom : R.left →+* k)) R.left x) = R.hom.hom x :=
  (rfl)

variable {R}

/-- The augmentation of the completion is surjective when that of `R` is. -/
theorem completionAugmentation_surjective (hR : Function.Surjective R.hom.hom) :
    Function.Surjective (completionAugmentation R) := fun c ↦ by
  obtain ⟨x, rfl⟩ := hR c
  exact ⟨_, completionAugmentation_of R x⟩

/-- The completion of a Noetherian augmented algebra at the kernel of its surjective augmentation
is a local ring, as that kernel is a finitely generated maximal ideal. -/
theorem isLocalRing_adicCompletion [IsNoetherianRing R.left] (hR : Function.Surjective R.hom.hom) :
    IsLocalRing (AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left) :=
  have := RingHom.ker_isMaximal_of_surjective (R.hom.hom : R.left →+* k) hR
  AdicCompletion.isLocalRing_of_isMaximal _ (IsNoetherian.noetherian _)

/-- The completion of a Noetherian augmented algebra at the kernel of its surjective augmentation
is complete for its maximal ideal. -/
theorem isAdicComplete_adicCompletion [IsNoetherianRing R.left]
    (hR : Function.Surjective R.hom.hom) :
    haveI := isLocalRing_adicCompletion hR
    IsAdicComplete (maximalIdeal (AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left))
      (AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left) :=
  have := RingHom.ker_isMaximal_of_surjective (R.hom.hom : R.left →+* k) hR
  AdicCompletion.isAdicComplete_maximalIdeal_of_isMaximal _ (IsNoetherian.noetherian _)

variable (R) in
/-- **The completion of an augmented algebra.** For a Noetherian `Λ`-algebra `R` with a surjective
augmentation `R → k` and kernel `J`, the `J`-adic completion `R̂` is an object of `\hat{C}_Λ`, with
the augmentation induced by that of `R`. -/
-- Exposed because the carrier of `completion R hR` is the adic completion of `R` by definitional
-- unfolding.
@[expose] noncomputable def completion [IsNoetherianRing R.left]
    (hR : Function.Surjective R.hom.hom) : CompleteLocalAlg Λ k :=
  have := isLocalRing_adicCompletion hR
  have := isAdicComplete_adicCompletion hR
  mk' (AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left) (completionAugmentation R)
    (completionAugmentation_surjective hR)

variable [IsNoetherianRing R.left] (hR : Function.Surjective R.hom.hom)

/-- The augmentation of the completion is `completionAugmentation`. -/
@[simp]
theorem augmentation_completion :
    (completion R hR).augmentation = completionAugmentation R :=
  have := isLocalRing_adicCompletion hR
  have := isAdicComplete_adicCompletion hR
  augmentation_mk' _ _ (completionAugmentation_surjective hR)

variable (R) in
/-- The canonical map `R → R̂`, a morphism of augmented algebras. -/
noncomputable def toCompletion : R ⟶ (completion R hR).obj :=
  Over.homMk (CommAlgCat.ofHom (IsScalarTower.toAlgHom Λ R.left
    (AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left))) <| CommAlgCat.hom_ext <|
      AlgHom.ext fun x ↦ (DFunLike.congr_fun (augmentation_def (completion R hR)).symm _).trans <|
        (DFunLike.congr_fun (augmentation_completion hR) _).trans (completionAugmentation_of R x)

/-- The canonical map `R → R̂` is `AdicCompletion.of`. -/
@[simp]
theorem toCompletion_left_hom_apply (x : R.left) :
    (toCompletion R hR).left.hom x =
      AdicCompletion.of (RingHom.ker (R.hom.hom : R.left →+* k)) R.left x :=
  (rfl)

/-- The maximal ideal of the completion `R̂` is the extension `J R̂` of the kernel `J` of the
augmentation of `R`. -/
theorem maximalIdeal_completion :
    maximalIdeal (completion R hR).obj.left =
      (RingHom.ker (R.hom.hom : R.left →+* k)).map (toCompletion R hR).left.hom :=
  have := RingHom.ker_isMaximal_of_surjective (R.hom.hom : R.left →+* k) hR
  AdicCompletion.maximalIdeal_eq_map_of_isMaximal _ (IsNoetherian.noetherian _)

variable {A : CompleteLocalAlg Λ k}

omit [IsNoetherianRing R.left] in
/-- An algebra map `χ : R̂ → A'` sending `J` into an ideal `I` of `A'` carries the extension `J R̂`
of the kernel `J` of the augmentation of `R` into `I`. -/
private theorem map_ker_le_comap {A' : Type*} [CommRing A'] [Algebra Λ A'] (I : Ideal A')
    (χ : AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left →ₐ[Λ] A')
    (hχ : ∀ x ∈ RingHom.ker (R.hom.hom : R.left →+* k), χ (AdicCompletion.of _ _ x) ∈ I) :
    (RingHom.ker (R.hom.hom : R.left →+* k)).map
        (algebraMap R.left (AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left)) ≤
      I.comap χ.toRingHom :=
  Ideal.map_le_iff_le_comap.mpr hχ

/-- A morphism `R̂ ⟶ A` of `\hat{C}_Λ` carries the extension `J R̂` of the kernel `J` of the
augmentation of `R` into the maximal ideal of `A`. -/
private theorem map_ker_le_comap_maximalIdeal (χ : completion R hR ⟶ A) :
    (RingHom.ker (R.hom.hom : R.left →+* k)).map
        (algebraMap R.left (AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left)) ≤
      (maximalIdeal A.obj.left).comap (χ.hom.left.hom.toRingHom :
        AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left →+* A.obj.left) :=
  map_ker_le_comap _ χ.hom.left.hom fun x hx ↦ by
    have hχ := augmentation_hom_apply χ ((toCompletion R hR).left.hom x)
    rw [augmentation_completion, toCompletion_left_hom_apply] at hχ
    exact augmentation_eq_zero_iff.mp
      (hχ.trans ((completionAugmentation_of R x).trans (RingHom.mem_ker.mp hx)))

/-- **Morphisms out of the completion are determined on `R`.** -/
theorem completion_hom_ext {φ ψ : completion R hR ⟶ A}
    (h : toCompletion R hR ≫ φ.hom = toCompletion R hR ≫ ψ.hom) : φ = ψ := by
  ext1
  refine AlgHom.toRingHom_injective (AdicCompletion.ringHom_ext (IsNoetherian.noetherian _)
    (map_ker_le_comap_maximalIdeal hR φ) (map_ker_le_comap_maximalIdeal hR ψ)
    (RingHom.ext fun x ↦ ?_))
  exact congr($(h).left.hom x)

omit [IsNoetherianRing R.left] in
/-- A map `R → A` compatible with the augmentations carries the kernel of the augmentation of `R`
into the maximal ideal of `A`. -/
theorem ker_le_comap_maximalIdeal (f : R ⟶ A.obj) :
    RingHom.ker (R.hom.hom : R.left →+* k) ≤ (maximalIdeal A.obj.left).comap f.left.hom :=
    fun x hx ↦ by
  rw [Ideal.mem_comap, RingHom.coe_coe, ← augmentation_eq_zero_iff, augmentation_left_hom_apply]
  exact RingHom.mem_ker.mp hx

/-- The algebra map `R̂ → A` extending a map `R → A` compatible with the augmentations. -/
private noncomputable def completionLiftAlgHom (f : R ⟶ A.obj) :
    AdicCompletion (RingHom.ker (R.hom.hom : R.left →+* k)) R.left →ₐ[Λ] A.obj.left :=
  ((AdicCompletion.ofAlgEquiv (maximalIdeal A.obj.left)).symm.toAlgHom.restrictScalars Λ).comp
    (AdicCompletion.mapₐ f.left.hom (ker_le_comap_maximalIdeal f))

omit [IsNoetherianRing R.left] in
private theorem completionLiftAlgHom_of (f : R ⟶ A.obj) (x : R.left) :
    completionLiftAlgHom f (AdicCompletion.of _ _ x) = f.left.hom x := by
  rw [completionLiftAlgHom, AlgHom.comp_apply, AdicCompletion.mapₐ_of]
  simp

/-- The extension of `f` to `R̂` is compatible with the augmentations: both maps `R̂ → k` kill
`J R̂` and agree on `R`, and `k` is Hausdorff for its zero ideal. -/
private theorem augmentation_comp_completionLiftAlgHom (f : R ⟶ A.obj) :
    A.augmentation.comp (completionLiftAlgHom f) = completionAugmentation R := by
  have hf (x : R.left) : A.augmentation (completionLiftAlgHom f (AdicCompletion.of _ _ x)) =
      R.hom.hom x := by
    rw [completionLiftAlgHom_of, augmentation_left_hom_apply]
  refine AlgHom.toRingHom_injective (AdicCompletion.ringHom_ext (IsNoetherian.noetherian _)
    (map_ker_le_comap ⊥ _ fun x hx ↦ ?_) (map_ker_le_comap ⊥ _ fun x hx ↦ ?_)
    (RingHom.ext fun x ↦ ?_))
  · exact Ideal.mem_bot.mpr
      ((AlgHom.comp_apply _ _ _).trans ((hf x).trans (RingHom.mem_ker.mp hx)))
  · exact Ideal.mem_bot.mpr (RingHom.mem_ker.mp hx)
  · exact (AlgHom.comp_apply _ _ _).trans (hf x)

/-- **The universal property of the completion.** A map `R → A` into an object of `\hat{C}_Λ`,
compatible with the augmentations, extends to a morphism `R̂ ⟶ A` of `\hat{C}_Λ`. -/
noncomputable def completionLift (f : R ⟶ A.obj) : completion R hR ⟶ A :=
  homMk' (completionLiftAlgHom f) <| by
    rw [augmentation_completion]
    exact augmentation_comp_completionLiftAlgHom f

private theorem completionLift_hom_left_hom (f : R ⟶ A.obj) :
    (completionLift hR f).hom.left.hom = completionLiftAlgHom f :=
  homMk'_hom_left_hom _ _

/-- The extension of `f` to the completion sends `AdicCompletion.of x` to `f x`. -/
@[simp]
theorem completionLift_hom_left_hom_of (f : R ⟶ A.obj) (x : R.left) :
    (completionLift hR f).hom.left.hom (AdicCompletion.of _ _ x) = f.left.hom x :=
  (DFunLike.congr_fun (completionLift_hom_left_hom hR f) _).trans (completionLiftAlgHom_of f x)

/-- The extension of `f` to the completion restricts to `f` on `R`. -/
@[simp]
theorem toCompletion_comp_completionLift (f : R ⟶ A.obj) :
    toCompletion R hR ≫ (completionLift hR f).hom = f := by
  ext x
  simp only [Over.comp_left, CommAlgCat.hom_comp, AlgHom.comp_apply, toCompletion_left_hom_apply]
  exact completionLift_hom_left_hom_of hR f x

variable (A) in
/-- **Morphisms out of the completion.** Precomposition with `R → R̂` identifies morphisms
`R̂ ⟶ A` of `\hat{C}_Λ` with maps `R → A` compatible with the augmentations. -/
noncomputable def completionHomEquiv : (completion R hR ⟶ A) ≃ (R ⟶ A.obj) where
  toFun φ := toCompletion R hR ≫ φ.hom
  invFun := completionLift hR
  left_inv _ := completion_hom_ext hR (toCompletion_comp_completionLift hR _)
  right_inv := toCompletion_comp_completionLift hR

/-- `completionHomEquiv` is precomposition with the canonical map `R → R̂`. -/
@[simp]
theorem completionHomEquiv_apply (φ : completion R hR ⟶ A) :
    completionHomEquiv hR A φ = toCompletion R hR ≫ φ.hom :=
  (rfl)

/-- The inverse of `completionHomEquiv` is `completionLift`. -/
@[simp]
theorem completionHomEquiv_symm_apply (f : R ⟶ A.obj) :
    (completionHomEquiv hR A).symm f = completionLift hR f :=
  (rfl)

/-- `completionHomEquiv` is natural in the target. -/
theorem completionHomEquiv_comp {B : CompleteLocalAlg Λ k} (φ : completion R hR ⟶ A)
    (g : A ⟶ B) : completionHomEquiv hR B (φ ≫ g) = completionHomEquiv hR A φ ≫ g.hom := by
  simp [Category.assoc]

variable (R) in
/-- **The functors `h_{R̂}` and `h_R` agree on Artinian coefficients.** Precomposition with
`R → R̂` is an isomorphism of predeformation functors. -/
noncomputable def prorepCompletionIso : prorep (completion R hR).obj ≅ prorep R :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun A ↦ Equiv.toIso ((ObjectProperty.fullyFaithfulι _).homEquiv.symm.trans
      (completionHomEquiv hR ((ArtinLocalAlg.toCompleteLocalAlg Λ k).obj A))))
    -- Naturality is associativity of composition in `Over (CommAlgCat.of Λ k)`, and holds by
    -- `rfl`: both functors act on a morphism of `C_Λ` by postcomposition (`prorep_obj_map_apply`),
    -- `fullyFaithfulι.homEquiv` and `ArtinLocalAlg.toCompleteLocalAlg` leave the underlying
    -- morphism of `Over (CommAlgCat.of Λ k)` unchanged, and `completionHomEquiv` is precomposition
    -- with `toCompletion` (`completionHomEquiv_apply`).
    fun _ ↦ (rfl)

/-- The component of `prorepCompletionIso` at `A` is precomposition with the canonical map
`R → R̂`. -/
@[simp]
theorem prorepCompletionIso_hom_hom_app (A : ArtinLocalAlg Λ k)
    (φ : (prorep (completion R hR).obj).obj.obj A) :
    (prorepCompletionIso R hR).hom.hom.app A φ = toCompletion R hR ≫ φ :=
  (rfl)

include hR in
/-- A Noetherian augmented algebra with surjective augmentation prorepresents its functor `h_R`,
by its completion at the kernel of the augmentation. -/
theorem isProrepresentable_prorep : IsProrepresentable (prorep R) :=
  (isProrepresentable_iff_exists_isIso _).mpr
    ⟨completion R hR, (prorepCompletionIso R hR).hom, inferInstance⟩

end CompleteLocalAlg

end TauCeti.Deformation
