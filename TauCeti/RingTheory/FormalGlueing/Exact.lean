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

`Set.formalGlueingAugmentation` collects base change and principal localization.
`Set.formalGlueingDifferential` computes differences on mixed and pairwise overlaps.
This complex describes compatibility for formal glueing of modules along `G`. Its injectivity input
is `TauCeti.injective_mk_prod_pi_mkLinearMap`, and its compatible-lifting input is
`TensorProduct.existsUnique_formalGlueing_lift_of_compatible`. The latter expresses localized-module
compatibility in tensor-product coordinates through canonical localization equivalences.

For a finite set `G` and a flat map `R → S` inducing an isomorphism
`R/(G) ≅ S/(G)S`, `Finset.formalGlueingAugmentation_injective_and_exact` states that the
augmentation is injective and its range equals the kernel of the overlap differential
([Stacks Project, Lemma 15.91.9](https://stacks.math.columbia.edu/tag/05EK)).
-/

public section

open TensorProduct Function

namespace Set

section Augmentation

variable {R S M : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The first arrow in the formal glueing complex, sending a module element to its images in
`S ⊗[R] M` and in the principal localizations indexed by `G`. -/
noncomputable def formalGlueingAugmentation (G : Set R) :
    M →ₗ[R] (S ⊗[R] M) × ((g : G) → Localization.Away g.val ⊗[R] M) :=
  (TensorProduct.mk R S M 1).prod
    (LinearMap.pi fun g ↦ TensorProduct.mk R (Localization.Away g.val) M 1)

/-- The augmentation of `m` has the pure tensor `1 ⊗ₜ m` in every component. -/
@[simp]
theorem formalGlueingAugmentation_apply (G : Set R) (m : M) :
    formalGlueingAugmentation (S := S) G m =
      (1 ⊗ₜ[R] m, fun _ ↦ 1 ⊗ₜ[R] m) := by
  rfl

end Augmentation

variable {R S M : Type*} [CommRing R] [Ring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The second arrow in the formal glueing complex. Its components subtract the two images on
each mixed overlap `S ⊗[R] M_g` and each pairwise overlap `R_g ⊗[R] M_h`. -/
noncomputable def formalGlueingDifferential (G : Set R) :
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
theorem formalGlueingDifferential_fst_apply (G : Set R)
    (y : S ⊗[R] M) (z : (g : G) → Localization.Away g.val ⊗[R] M) (g : G) :
    (formalGlueingDifferential G (y, z)).1 g =
      (TensorProduct.mk R (Localization.Away g.val) M 1).lTensor S y - (1 : S) ⊗ₜ[R] z g := by
  rfl

/-- The pairwise component of the differential compares `z g` and `z h` over
`R_g ⊗[R] M_h`. -/
@[simp]
theorem formalGlueingDifferential_snd_apply (G : Set R)
    (y : S ⊗[R] M) (z : (g : G) → Localization.Away g.val ⊗[R] M) (g h : G) :
    (formalGlueingDifferential G (y, z)).2 g h =
      (TensorProduct.mk R (Localization.Away h.val) M 1).lTensor (Localization.Away g.val) (z g) -
        (1 : Localization.Away g.val) ⊗ₜ[R] z h := by
  rfl

/-- The overlap differential vanishes exactly when the inputs agree on every mixed and pairwise
overlap. -/
@[simp]
theorem formalGlueingDifferential_apply_eq_zero_iff (G : Set R)
    (y : S ⊗[R] M) (z : (g : G) → Localization.Away g.val ⊗[R] M) :
    formalGlueingDifferential G (y, z) = 0 ↔
      (∀ g : G, (TensorProduct.mk R (Localization.Away g.val) M 1).lTensor S y =
        (1 : S) ⊗ₜ[R] z g) ∧
      (∀ g h : G, (TensorProduct.mk R (Localization.Away h.val) M 1).lTensor
        (Localization.Away g.val) (z g) = (1 : Localization.Away g.val) ⊗ₜ[R] z h) := by
  simp only [Prod.ext_iff, funext_iff, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    formalGlueingDifferential_fst_apply, formalGlueingDifferential_snd_apply, sub_eq_zero]

/-- The overlap differential vanishes on the image of the augmentation. -/
@[simp]
theorem formalGlueingDifferential_comp_augmentation (G : Set R) :
    (formalGlueingDifferential G).comp (formalGlueingAugmentation (S := S) (M := M) G) = 0 := by
  apply LinearMap.ext
  intro m
  rw [LinearMap.comp_apply, LinearMap.zero_apply, formalGlueingAugmentation_apply]
  simp only [formalGlueingDifferential_apply_eq_zero_iff, LinearMap.lTensor_tmul,
    TensorProduct.mk_apply, implies_true, and_self]

end Set

namespace Finset

open Set

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- For a flat map `R → S` inducing an isomorphism `R/(G) ≅ S/(G)S`, the formal glueing
augmentation is injective and its range is the kernel of the overlap differential. -/
@[stacks 05EK]
theorem formalGlueingAugmentation_injective_and_exact [Module.Flat R S] (G : Finset R)
    (hI : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Injective (formalGlueingAugmentation (S := S) (M := M) (G : Set R)) ∧
      Exact (formalGlueingAugmentation (S := S) (M := M) (G : Set R))
        (formalGlueingDifferential (G : Set R)) := by
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  constructor
  · intro m n hmn
    apply TauCeti.injective_mk_prod_pi_mkLinearMap hI
    simp only [formalGlueingAugmentation_apply] at hmn
    have hbase : (1 : S) ⊗ₜ[R] m = 1 ⊗ₜ[R] n := congrArg Prod.fst hmn
    refine Prod.ext hbase (funext fun g ↦ ?_)
    apply (LocalizedModule.equivTensorProduct (.powers g.val) M).injective
    simpa only [LinearMap.prod_apply, Function.prod_apply, LinearMap.pi_apply,
      LocalizedModule.mkLinearMap_apply, LocalizedModule.equivTensorProduct_apply_mk,
      Localization.mk_one] using
      congrFun (congrArg Prod.snd hmn) (g : (G : Set R))
  · refine LinearMap.exact_of_comp_of_mem_range
      (formalGlueingDifferential_comp_augmentation (G : Set R)) ?_
    rintro ⟨y, z⟩ hp
    obtain ⟨hS, hoverlap⟩ := (formalGlueingDifferential_apply_eq_zero_iff (G : Set R) y z).mp hp
    obtain ⟨m, hm, _⟩ :=
      TensorProduct.existsUnique_formalGlueing_lift_of_compatible y z hI hS hoverlap
    exact ⟨m, (formalGlueingAugmentation_apply (G : Set R) m).trans (Prod.ext hm.1 (funext hm.2))⟩

end Finset
