/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.Deformation.CompleteLocalAlg
public import TauCeti.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic

/-!
# Power series rings as complete local coefficient algebras

Let `Λ` be a complete Noetherian local ring with residue field `k`. For a finite type `σ`, the power
series ring `Λ⟦X_i | i ∈ σ⟧` is an object of the complete local coefficient category `\hat{C}_Λ`,
with augmentation the residue of the constant coefficient. A morphism from it to an object `A` is
the choice of the images of the variables, which are arbitrary elements of the maximal ideal: the
power series ring corepresents the functor `A ↦ (σ → 𝔪_A)`.

Hence a functor on `\hat{C}_Λ` whose values are parametrised, naturally in `A`, by `d` free elements
of `𝔪_A` has universal ring `Λ⟦X₁, …, X_d⟧`. This is how a framed deformation ring is shown to be a
power series ring from explicit coordinates on the lifts.

## Main definitions and results

* `TauCeti.Deformation.CompleteLocalAlg.mvPowerSeries`: the object `Λ⟦X_i⟧` of `\hat{C}_Λ`.
* `TauCeti.Deformation.maximalIdealFunctor`: the functor `A ↦ (σ → 𝔪_A)`.
* `TauCeti.Deformation.mvPowerSeriesCorepresentableBy`: `Λ⟦X_i⟧` corepresents this functor, by
  evaluation at the variables.

## References

* [Stacks Project, Tag 06GW](https://stacks.math.columbia.edu/tag/06GW)
* M. Schlessinger, *Functors of Artin rings*, Trans. AMS 130 (1968), §2.
-/

public section

open CategoryTheory IsLocalRing

universe u v w

namespace TauCeti.Deformation

section Functor

variable (Λ : Type u) [CommRing Λ] (k : Type v) [Field k] [Algebra Λ k] (σ : Type w)

/-- The functor `\hat{C}_Λ ⥤ Type` sending `A` to the families of elements of `𝔪_A` indexed by `σ`,
and a morphism to entrywise application. -/
-- Exposed so that `(maximalIdealFunctor Λ k σ).obj A` unfolds to `σ → 𝔪_A` in statements.
@[expose] def maximalIdealFunctor : CompleteLocalAlg Λ k ⥤ Type (max v w) where
  obj A := σ → maximalIdeal A.obj.left
  map f := TypeCat.ofHom fun x i ↦ ⟨f.hom.left.hom (x i), by
    simpa using CompleteLocalAlg.map_mem_maximalIdeal_pow f (le_refl 0) (by simp)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {Λ k σ}

/-- `maximalIdealFunctor` applies a morphism to each member of a family. -/
@[simp]
theorem coe_maximalIdealFunctor_map_apply {A B : CompleteLocalAlg Λ k} (f : A ⟶ B)
    (x : σ → maximalIdeal A.obj.left) (i : σ) :
    (((maximalIdealFunctor Λ k σ).map f x : σ → maximalIdeal B.obj.left) i : B.obj.left) =
      f.hom.left.hom (x i) :=
  (rfl)

end Functor

namespace CompleteLocalAlg

section Evaluation

variable {Λ k S σ : Type*} [CommRing Λ] [Field k] [Algebra Λ k] [CommRing S] [Algebra Λ S]
  {A : CompleteLocalAlg Λ k} {π : S →ₐ[Λ] k}

/-- A power series map compatible with the augmentation on constant coefficients sends
each variable into the maximal ideal. -/
theorem map_X_mem_of_augmentation_comp {φ : MvPowerSeries σ S →ₐ[Λ] A.obj.left}
    (hφ : A.augmentation.comp φ = π.comp (MvPowerSeries.constantCoeffAlgHom Λ)) (i : σ) :
    φ (MvPowerSeries.X i) ∈ maximalIdeal A.obj.left := by
  rw [← augmentation_eq_zero_iff, ← AlgHom.comp_apply, hφ]
  simp

/-- Extend an augmented coefficient map to a power series map by prescribing arbitrary
images in the maximal ideal for the variables. -/
theorem exists_mvPowerSeries_algHom [Finite σ] (f : S →ₐ[Λ] A.obj.left)
    (hf : A.augmentation.comp f = π) (x : σ → maximalIdeal A.obj.left) :
    ∃ ψ : MvPowerSeries σ S →ₐ[Λ] A.obj.left, (∀ r, ψ (MvPowerSeries.C r) = f r) ∧
      (∀ i, ψ (MvPowerSeries.X i) = x i) ∧
      A.augmentation.comp ψ = π.comp (MvPowerSeries.constantCoeffAlgHom Λ) := by
  obtain ⟨φ, hC, hX⟩ := MvPowerSeries.exists_ringHom_of_isAdicComplete
    (I := maximalIdeal A.obj.left) f.toRingHom fun i ↦ (x i).property
  have hc (r : S) : φ (MvPowerSeries.C r) = f r :=
    DFunLike.congr_fun hC r
  let ψ : MvPowerSeries σ S →ₐ[Λ] A.obj.left :=
    { toRingHom := φ
      commutes' r := by rw [RingHom.toFun_eq_coe, MvPowerSeries.algebraMap_apply, hc,
        AlgHom.commutes] }
  have hzero (i : σ) : A.augmentation (φ (MvPowerSeries.X i)) = 0 := by
    rw [hX, augmentation_eq_zero_iff]
    exact (x i).property
  -- The two maps to the residue field agree on constants and kill all variables.
  refine ⟨ψ, hc, hX, ?_⟩
  rw [← hf]
  apply AlgHom.toRingHom_injective
  refine MvPowerSeries.ringHom_ext_of_mem (J := (⊥ : Ideal k))
    (RingHom.ext fun r ↦ ?_) (fun i ↦ ?_) (fun i ↦ Ideal.mem_bot.mpr (hzero i))
  · simp [ψ, hc]
  · simp [ψ, hzero]

end Evaluation

end CompleteLocalAlg

section PowerSeries

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] {k : Type (max u w)} [Field k] [Algebra Λ k]
  (σ : Type w) [Finite σ]

/-- The power series ring `Λ⟦X_i | i ∈ σ⟧` in finitely many variables over a complete Noetherian
local ring `Λ` with residue field `k`, as an object of `\hat{C}_Λ`: the augmentation is the residue
of the constant coefficient. -/
-- Exposed because the carrier of `mvPowerSeries Λ σ hk` is `MvPowerSeries σ Λ` by definitional
-- unfolding.
@[expose] noncomputable def CompleteLocalAlg.mvPowerSeries
    (hk : Function.Surjective (algebraMap Λ k)) : CompleteLocalAlg Λ k :=
  CompleteLocalAlg.mk' (MvPowerSeries σ Λ)
    ((Algebra.ofId Λ k).comp (MvPowerSeries.constantCoeffAlgHom Λ)) fun c ↦ by
      obtain ⟨r, rfl⟩ := hk c
      exact ⟨MvPowerSeries.C r, by simp [Algebra.ofId_apply]⟩

namespace CompleteLocalAlg

variable {Λ σ} (hk : Function.Surjective (algebraMap Λ k)) {A : CompleteLocalAlg Λ k}

/-- The variable `X_i`, as an element of the object `Λ⟦X_i⟧` of `\hat{C}_Λ`. -/
noncomputable def mvPowerSeriesX (i : σ) : (mvPowerSeries Λ σ hk).obj.left :=
  (MvPowerSeries.X i : MvPowerSeries σ Λ)

/-- The element `mvPowerSeriesX hk i` is the variable `MvPowerSeries.X i`. -/
theorem mvPowerSeriesX_def (i : σ) :
    mvPowerSeriesX hk i = (MvPowerSeries.X i : MvPowerSeries σ Λ) :=
  (rfl)

/-- The augmentation of `Λ⟦X_i⟧` is the residue of the constant coefficient. -/
theorem augmentation_mvPowerSeries :
    (mvPowerSeries Λ σ hk).augmentation =
      (Algebra.ofId Λ k).comp (MvPowerSeries.constantCoeffAlgHom Λ) :=
  augmentation_mk' _ _ _

/-- The augmentation of `Λ⟦X_i⟧` sends a series to the residue of its constant coefficient. This is
the elementwise form of `augmentation_mvPowerSeries`. -/
@[simp]
theorem augmentation_mvPowerSeries_apply (f : MvPowerSeries σ Λ) :
    (mvPowerSeries Λ σ hk).augmentation f = algebraMap Λ k (MvPowerSeries.constantCoeff f) := by
  have h : (Algebra.ofId Λ k).comp (MvPowerSeries.constantCoeffAlgHom Λ) f =
      algebraMap Λ k (MvPowerSeries.constantCoeff f) := by simp [Algebra.ofId_apply]
  rw [augmentation_mvPowerSeries]
  -- The carrier of `mvPowerSeries Λ σ hk` is `MvPowerSeries σ Λ` by definition.
  exact h

/-- The augmentation of `Λ⟦X_i⟧` kills the variables. -/
@[simp]
theorem augmentation_mvPowerSeriesX (i : σ) :
    (mvPowerSeries Λ σ hk).augmentation (mvPowerSeriesX hk i) = 0 := by
  rw [mvPowerSeriesX_def, augmentation_mvPowerSeries_apply, MvPowerSeries.constantCoeff_X, map_zero]

/-- A morphism of `\hat{C}_Λ` out of `Λ⟦X_i⟧` sends the variables into the maximal ideal. -/
theorem map_mvPowerSeriesX_mem (φ : mvPowerSeries Λ σ hk ⟶ A) (i : σ) :
    φ.hom.left.hom (mvPowerSeriesX hk i) ∈ maximalIdeal A.obj.left := by
  rw [mvPowerSeriesX_def]
  exact map_X_mem_of_augmentation_comp
    ((augmentation_comp φ).trans (augmentation_mvPowerSeries hk)) i

/-- Morphisms of `\hat{C}_Λ` out of `Λ⟦X_i⟧` are determined by the images of the variables. -/
@[ext]
theorem mvPowerSeries_hom_ext {φ ψ : mvPowerSeries Λ σ hk ⟶ A}
    (h : ∀ i, φ.hom.left.hom (mvPowerSeriesX hk i) = ψ.hom.left.hom (mvPowerSeriesX hk i)) :
    φ = ψ := by
  have hX := map_mvPowerSeriesX_mem hk φ
  simp only [mvPowerSeriesX_def] at h hX
  exact CompleteLocalAlg.hom_ext (MvPowerSeries.algHom_ext_of_mem h hX)

/-- Every family of elements of `𝔪_A` is the image of the variables under a morphism from
`Λ⟦X_i⟧`. -/
theorem exists_map_mvPowerSeriesX_eq (x : σ → maximalIdeal A.obj.left) :
    ∃ φ : mvPowerSeries Λ σ hk ⟶ A, ∀ i, φ.hom.left.hom (mvPowerSeriesX hk i) = x i := by
  obtain ⟨ψ, _, hψX, hπ⟩ := exists_mvPowerSeries_algHom (π := Algebra.ofId Λ k)
    (Algebra.ofId Λ A.obj.left) (Subsingleton.elim _ _) x
  refine ⟨homMk' ψ (hπ.trans (augmentation_mvPowerSeries hk).symm), fun i ↦ ?_⟩
  rw [mvPowerSeriesX_def]
  -- The carrier of `mvPowerSeries Λ σ hk` is `MvPowerSeries σ Λ` by definition.
  exact (DFunLike.congr_fun (homMk'_hom_left_hom (A := mvPowerSeries Λ σ hk) ψ _) _).trans (hψX i)

end CompleteLocalAlg

variable {Λ σ} (hk : Function.Surjective (algebraMap Λ k)) {A : CompleteLocalAlg Λ k}

open CompleteLocalAlg in
/-- **`Λ⟦X_i⟧` corepresents `A ↦ (σ → 𝔪_A)`.** Morphisms `Λ⟦X_i⟧ ⟶ A` of `\hat{C}_Λ` correspond,
naturally in `A`, to families of elements of `𝔪_A`, by evaluation at the variables. -/
noncomputable def mvPowerSeriesCorepresentableBy :
    (maximalIdealFunctor Λ k σ).CorepresentableBy (mvPowerSeries Λ σ hk) where
  homEquiv {A} := Equiv.ofBijective (β := σ → maximalIdeal A.obj.left)
    (fun φ i ↦ ⟨φ.hom.left.hom (mvPowerSeriesX hk i), map_mvPowerSeriesX_mem hk φ i⟩)
    ⟨fun _ _ h ↦ mvPowerSeries_hom_ext hk fun i ↦ congrArg Subtype.val (congrFun h i), fun x ↦ by
      obtain ⟨φ, hφ⟩ := exists_map_mvPowerSeriesX_eq hk x
      exact ⟨φ, funext fun i ↦ Subtype.ext (hφ i)⟩⟩
  homEquiv_comp _ _ := rfl

/-- The family attached to a morphism `φ : Λ⟦X_i⟧ ⟶ A` consists of the images of the variables. -/
@[simp]
theorem coe_mvPowerSeriesCorepresentableBy_homEquiv_apply
    (φ : CompleteLocalAlg.mvPowerSeries Λ σ hk ⟶ A) (i : σ) :
    (((mvPowerSeriesCorepresentableBy hk).homEquiv φ :
      (maximalIdealFunctor Λ k σ).obj A) i).val =
      φ.hom.left.hom (CompleteLocalAlg.mvPowerSeriesX hk i) :=
  (rfl)

/-- The morphism `Λ⟦X_i⟧ ⟶ A` attached to a family `x` of elements of `𝔪_A` sends `X_i` to `x i`. -/
@[simp]
theorem mvPowerSeriesCorepresentableBy_homEquiv_symm_apply_X
    (x : (maximalIdealFunctor Λ k σ).obj A) (i : σ) :
    ((mvPowerSeriesCorepresentableBy hk).homEquiv.symm x).hom.left.hom
      (CompleteLocalAlg.mvPowerSeriesX hk i) = (x i).val := by
  rw [← coe_mvPowerSeriesCorepresentableBy_homEquiv_apply, Equiv.apply_symm_apply]

end PowerSeries

end TauCeti.Deformation
