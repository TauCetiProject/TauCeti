/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGlueing.Detection
import TauCeti.RingTheory.FormalGlueing.Lifting

/-!
# The formal glueing complex

`Finset.formalGlueingAugmentation` collects base change and principal localization.
`Finset.formalGlueingDifferential` computes differences on mixed and pairwise overlaps.
`TauCeti.LinearMap.exact_formalGlueing_complex` gives exactness using
`TensorProduct.existsUnique_formalGlueing_lift_of_compatible`
([Stacks Project, Lemma 15.91.9](https://stacks.math.columbia.edu/tag/05EK)).
-/

public section

open TensorProduct Function

namespace Finset

section Augmentation

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The first arrow in the formal glueing complex, sending a module element to its images in
`S ⊗[R] M` and in the principal localizations indexed by `G`. -/
noncomputable def formalGlueingAugmentation (G : Finset R) :
    M →ₗ[R] (S ⊗[R] M) × ((g : G) → Localization.Away g.val ⊗[R] M) :=
  (TensorProduct.mk R S M 1).prod
    (LinearMap.pi fun g ↦ TensorProduct.mk R (Localization.Away g.val) M 1)

/-- The augmentation of `m` has the pure tensor `1 ⊗ₜ m` in every component. -/
@[simp]
theorem formalGlueingAugmentation_apply (G : Finset R) (m : M) :
    formalGlueingAugmentation (S := S) G m =
      (1 ⊗ₜ[R] m, fun _ ↦ 1 ⊗ₜ[R] m) := by
  unfold formalGlueingAugmentation
  refine Prod.ext ?_ (funext fun g ↦ ?_)
  · simp only [LinearMap.prod_apply, Function.prod_apply, TensorProduct.mk_apply]
  · simp only [LinearMap.prod_apply, Function.prod_apply,
      LinearMap.pi_apply, TensorProduct.mk_apply]

end Augmentation

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The second arrow in the formal glueing complex. Its components subtract the two images on
each mixed overlap `S ⊗[R] M_g` and each pairwise overlap `R_g ⊗[R] M_h`. -/
noncomputable def formalGlueingDifferential (G : Finset R) :
    ((S ⊗[R] M) × ((g : G) → Localization.Away g.val ⊗[R] M)) →ₗ[R]
      ((g : G) → S ⊗[R] (Localization.Away g.val ⊗[R] M)) ×
      ((g h : G) → Localization.Away g.val ⊗[R] (Localization.Away h.val ⊗[R] M)) :=
  let base := LinearMap.fst R (S ⊗[R] M) ((g : G) → Localization.Away g.val ⊗[R] M)
  let loc := LinearMap.snd R (S ⊗[R] M) ((g : G) → Localization.Away g.val ⊗[R] M)
  (LinearMap.pi fun g ↦
    ((TensorProduct.mk R (Localization.Away g.val) M 1).lTensor S).comp base -
      (TensorProduct.mk R S _ 1).comp ((LinearMap.proj g).comp loc)).prod
    (LinearMap.pi fun g ↦ LinearMap.pi fun h ↦
      ((TensorProduct.mk R (Localization.Away h.val) M 1).lTensor (Localization.Away g.val)).comp
        ((LinearMap.proj g).comp loc) -
      (TensorProduct.mk R (Localization.Away g.val) _ 1).comp ((LinearMap.proj h).comp loc))

/-- The mixed component of the differential compares `y` and `z g` over `S ⊗[R] M_g`. -/
@[simp]
theorem formalGlueingDifferential_fst_apply (G : Finset R)
    (y : S ⊗[R] M) (z : (g : G) → Localization.Away g.val ⊗[R] M) (g : G) :
    (formalGlueingDifferential G (y, z)).1 g =
      (TensorProduct.mk R (Localization.Away g.val) M 1).lTensor S y - (1 : S) ⊗ₜ[R] z g := by
  unfold formalGlueingDifferential
  simp only [LinearMap.prod_apply, Function.prod_apply,
    LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.proj_apply, TensorProduct.mk_apply]

/-- The pairwise component of the differential compares `z g` and `z h` over
`R_g ⊗[R] M_h`. -/
@[simp]
theorem formalGlueingDifferential_snd_apply (G : Finset R)
    (y : S ⊗[R] M) (z : (g : G) → Localization.Away g.val ⊗[R] M) (g h : G) :
    (formalGlueingDifferential G (y, z)).2 g h =
      (TensorProduct.mk R (Localization.Away h.val) M 1).lTensor (Localization.Away g.val) (z g) -
        (1 : Localization.Away g.val) ⊗ₜ[R] z h := by
  unfold formalGlueingDifferential
  simp only [LinearMap.prod_apply, Function.prod_apply,
    LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.snd_apply, LinearMap.proj_apply, TensorProduct.mk_apply]

/-- The overlap differential vanishes on the image of the augmentation. -/
theorem formalGlueingDifferential_comp_augmentation (G : Finset R) :
    (formalGlueingDifferential G).comp (formalGlueingAugmentation (S := S) (M := M) G) = 0 := by
  apply LinearMap.ext
  intro m
  rw [LinearMap.comp_apply, LinearMap.zero_apply, formalGlueingAugmentation_apply]
  refine Prod.ext (funext fun g ↦ ?_) (funext fun g ↦ funext fun h ↦ ?_)
  · simp only [formalGlueingDifferential_fst_apply, LinearMap.lTensor_tmul,
      TensorProduct.mk_apply, sub_self, Prod.fst_zero, Pi.zero_apply]
  · simp only [formalGlueingDifferential_snd_apply, LinearMap.lTensor_tmul,
      TensorProduct.mk_apply, sub_self, Prod.snd_zero, Pi.zero_apply]

end Finset
namespace TauCeti.LinearMap

open Finset

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- For a flat map `R → S` inducing an isomorphism `R/(G) ≅ S/(G)S`, the formal glueing
augmentation is injective and its range is the kernel of the overlap differential. -/
@[stacks 05EK]
theorem exact_formalGlueing_complex [Module.Flat R S] {G : Finset R}
    (hI : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Injective (formalGlueingAugmentation (S := S) (M := M) G) ∧
      Exact (formalGlueingAugmentation (S := S) (M := M) G)
        (formalGlueingDifferential G) := by
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩
  · intro m hm
    rw [formalGlueingAugmentation_apply] at hm
    refine eq_zero_of_one_tmul_eq_zero_of_localized hI m (congrArg Prod.fst hm) ?_
    intro g hg
    apply (LocalizedModule.equivTensorProduct (.powers g) M).injective
    simpa only [LocalizedModule.mkLinearMap_apply, LocalizedModule.equivTensorProduct_apply_mk,
      Localization.mk_one, map_zero, Prod.snd_zero, Pi.zero_apply] using
      congrFun (congrArg Prod.snd hm) ⟨g, hg⟩
  · rintro ⟨y, z⟩
    constructor
    · intro hp
      have hS (g : G) : (TensorProduct.mk R (Localization.Away g.val) M 1).lTensor S y =
          1 ⊗ₜ[R] z g := by
        simpa only [formalGlueingDifferential_fst_apply, Prod.fst_zero, Pi.zero_apply,
          sub_eq_zero] using
          congrFun (congrArg Prod.fst hp) g
      have hoverlap (g h : G) :
          (TensorProduct.mk R (Localization.Away h.val) M 1).lTensor (Localization.Away g.val)
            (z g) =
            1 ⊗ₜ[R] z h := by
        simpa only [formalGlueingDifferential_snd_apply, Prod.snd_zero, Pi.zero_apply,
          sub_eq_zero] using
          congrFun (congrFun (congrArg Prod.snd hp) g) h
      obtain ⟨m, hm, _⟩ :=
        TensorProduct.existsUnique_formalGlueing_lift_of_compatible y z hI hS hoverlap
      exact ⟨m, (formalGlueingAugmentation_apply G m).trans (Prod.ext hm.1 (funext hm.2))⟩
    · rintro ⟨m, hm⟩
      rw [← hm]
      exact LinearMap.congr_fun (formalGlueingDifferential_comp_augmentation G) m

end TauCeti.LinearMap
