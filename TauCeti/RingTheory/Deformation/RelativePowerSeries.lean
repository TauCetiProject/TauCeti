/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.PowerSeries
import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic

/-!
# Relative power series rings in the complete coefficient category

Given a complete coefficient algebra `R`, adjoining finitely many formal variables
adds free parameters in the maximal ideal to the functor corepresented by `R`.
This is the relative version of `TauCeti.Deformation.mvPowerSeriesCorepresentableBy`.
The coefficient map can vary, as it must when adjoining frame coordinates to a
universal deformation ring.

The universal property uses `MvPowerSeries.exists_ringHom_of_isAdicComplete` and
`MvPowerSeries.ringHom_ext_of_mem`.
-/

public section

open CategoryTheory IsLocalRing

universe u v

namespace TauCeti.Deformation.CompleteLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  (R : CompleteLocalAlg Λ k) (σ : Type v) [Finite σ]

/-- The power series algebra over `R`, retaining the original base ring `Λ`. -/
-- Expose the carrier to allow the ordinary power series operations in statements.
@[expose] noncomputable def relativePowerSeries : CompleteLocalAlg Λ k :=
  mk' (MvPowerSeries σ R.obj.left)
    (R.augmentation.comp (MvPowerSeries.constantCoeffAlgHom Λ)) fun c ↦ by
      obtain ⟨r, rfl⟩ := R.augmentation_surjective c
      exact ⟨MvPowerSeries.C r, by simp⟩

theorem augmentation_relativePowerSeries :
    (R.relativePowerSeries σ).augmentation =
      R.augmentation.comp (MvPowerSeries.constantCoeffAlgHom Λ) :=
  augmentation_mk' _ _ _

@[simp]
theorem augmentation_relativePowerSeries_apply (p : MvPowerSeries σ R.obj.left) :
    (R.relativePowerSeries σ).augmentation p = R.augmentation (MvPowerSeries.constantCoeff p) := by
  exact (DFunLike.congr_fun (R.augmentation_relativePowerSeries σ) p).trans
    (congrArg R.augmentation (MvPowerSeries.constantCoeffAlgHom_apply p))

/-- The inclusion of the coefficient algebra as constant series. -/
noncomputable def relativePowerSeriesC : R ⟶ R.relativePowerSeries σ :=
  homMk' (IsScalarTower.toAlgHom Λ R.obj.left (MvPowerSeries σ R.obj.left)) (by
    apply AlgHom.ext
    intro r
    exact (R.augmentation_relativePowerSeries_apply σ (MvPowerSeries.C r)).trans
      (congrArg R.augmentation (MvPowerSeries.constantCoeff_C r)))

@[simp]
theorem relativePowerSeriesC_apply (r : R.obj.left) :
    (R.relativePowerSeriesC σ).hom.left.hom r = MvPowerSeries.C r := by
  unfold relativePowerSeriesC
  rw [homMk'_hom_left_hom (A := R) (B := R.relativePowerSeries σ)
    (IsScalarTower.toAlgHom Λ R.obj.left (MvPowerSeries σ R.obj.left))]
  exact congrArg (fun f : R.obj.left →+* MvPowerSeries σ R.obj.left ↦ f r)
    MvPowerSeries.c_eq_algebraMap.symm

variable {R σ} {A B : CompleteLocalAlg Λ k}

theorem map_X_mem_maximalIdeal (f : R.relativePowerSeries σ ⟶ A) (i : σ) :
    f.hom.left.hom (MvPowerSeries.X i) ∈ maximalIdeal A.obj.left := by
  rw [← augmentation_eq_zero_iff, augmentation_hom_apply f (MvPowerSeries.X i),
    augmentation_relativePowerSeries_apply]
  simp

/-- A morphism out of the relative power series ring is determined by its restriction
to `R` and the images of all variables. -/
theorem relativePowerSeries_hom_ext {f g : R.relativePowerSeries σ ⟶ A}
    (hC : R.relativePowerSeriesC σ ≫ f = R.relativePowerSeriesC σ ≫ g)
    (hX : ∀ i : σ, f.hom.left.hom (MvPowerSeries.X i) = g.hom.left.hom (MvPowerSeries.X i)) :
    f = g := by
  apply hom_ext
  apply AlgHom.toRingHom_injective
  refine MvPowerSeries.ringHom_ext_of_mem (RingHom.ext fun r ↦ ?_) hX
    (map_X_mem_maximalIdeal f)
  have h := congrArg (fun h : R ⟶ A ↦ h.hom.left.hom r) hC
  simp only [comp_hom_left_hom_apply, relativePowerSeriesC_apply] at h
  exact h

private theorem exists_relativePowerSeries_hom (f : R ⟶ A) (x : σ → maximalIdeal A.obj.left) :
    ∃ g : R.relativePowerSeries σ ⟶ A, R.relativePowerSeriesC σ ≫ g = f ∧
      ∀ i, g.hom.left.hom (MvPowerSeries.X i) = x i := by
  obtain ⟨φ, hC, hX⟩ := MvPowerSeries.exists_ringHom_of_isAdicComplete
    (I := maximalIdeal A.obj.left) f.hom.left.hom.toRingHom fun i ↦ (x i).property
  have hc (r : R.obj.left) : φ (MvPowerSeries.C r) = f.hom.left.hom r :=
    DFunLike.congr_fun hC r
  let ψ : MvPowerSeries σ R.obj.left →ₐ[Λ] A.obj.left :=
    { toRingHom := φ
      commutes' r := by rw [RingHom.toFun_eq_coe, MvPowerSeries.algebraMap_apply, hc,
        AlgHom.commutes] }
  have hzero (i : σ) : A.augmentation (φ (MvPowerSeries.X i)) = 0 := by
    rw [hX, augmentation_eq_zero_iff]
    exact (x i).property
  -- The two maps to the residue field agree on constants and kill all variables.
  have hπ : A.augmentation.comp ψ = (R.relativePowerSeries σ).augmentation := by
    rw [augmentation_relativePowerSeries]
    apply AlgHom.toRingHom_injective
    refine MvPowerSeries.ringHom_ext_of_mem (J := (⊥ : Ideal k))
      (RingHom.ext fun r ↦ ?_) (fun i ↦ ?_) (fun i ↦ Ideal.mem_bot.mpr (hzero i))
    · simp [ψ, hc]
    · simp [ψ, hzero]
  have hψ := homMk'_hom_left_hom (A := R.relativePowerSeries σ) (B := A) ψ hπ
  refine ⟨homMk' ψ hπ, hom_ext (AlgHom.ext fun r ↦ ?_), fun i ↦ ?_⟩
  · rw [comp_hom_left_hom_apply, hψ, relativePowerSeriesC_apply]
    exact hc r
  · rw [hψ]
    exact hX i

/-- Maps from `R⟦X_i⟧` correspond to a coefficient map and arbitrary elements of the
maximal ideal, naturally in the target. -/
noncomputable def relativePowerSeriesHomEquiv :
    (R.relativePowerSeries σ ⟶ A) ≃ (R ⟶ A) × (σ → maximalIdeal A.obj.left) :=
  Equiv.ofBijective
    (fun f ↦ (R.relativePowerSeriesC σ ≫ f,
      fun i ↦ ⟨f.hom.left.hom (MvPowerSeries.X i), map_X_mem_maximalIdeal f i⟩))
    ⟨fun _ _ h ↦ relativePowerSeries_hom_ext (congrArg Prod.fst h)
      fun i ↦ congrArg (fun p ↦ (p.2 i).val) h, by
      rintro ⟨f, x⟩
      obtain ⟨g, hg, hX⟩ := exists_relativePowerSeries_hom f x
      exact ⟨g, Prod.ext hg (funext fun i ↦ Subtype.ext (hX i))⟩⟩

@[simp]
theorem relativePowerSeriesHomEquiv_fst (f : R.relativePowerSeries σ ⟶ A) :
    (relativePowerSeriesHomEquiv f).1 = R.relativePowerSeriesC σ ≫ f := (rfl)

@[simp]
theorem coe_relativePowerSeriesHomEquiv_snd_apply (f : R.relativePowerSeries σ ⟶ A) (i : σ) :
    ((relativePowerSeriesHomEquiv f).2 i).val = f.hom.left.hom (MvPowerSeries.X i) := (rfl)

@[simp]
theorem relativePowerSeriesC_comp_relativePowerSeriesHomEquiv_symm
    (p : (R ⟶ A) × (σ → maximalIdeal A.obj.left)) :
    R.relativePowerSeriesC σ ≫ relativePowerSeriesHomEquiv.symm p = p.1 := by
  rw [← relativePowerSeriesHomEquiv_fst, Equiv.apply_symm_apply]

@[simp]
theorem relativePowerSeriesHomEquiv_symm_apply_X
    (p : (R ⟶ A) × (σ → maximalIdeal A.obj.left)) (i : σ) :
    (relativePowerSeriesHomEquiv.symm p).hom.left.hom (MvPowerSeries.X i) = (p.2 i).val := by
  rw [← coe_relativePowerSeriesHomEquiv_snd_apply, Equiv.apply_symm_apply]

theorem relativePowerSeriesHomEquiv_comp (f : R.relativePowerSeries σ ⟶ A) (g : A ⟶ B) :
    relativePowerSeriesHomEquiv (f ≫ g) =
      ((relativePowerSeriesHomEquiv f).1 ≫ g,
        (maximalIdealFunctor Λ k σ).map g (relativePowerSeriesHomEquiv f).2) :=
  Prod.ext (Category.assoc _ _ _).symm rfl

end TauCeti.Deformation.CompleteLocalAlg
