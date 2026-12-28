/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.ActionOnSplittings
public import TauCeti.RepresentationTheory.Langlands.RealNormOneTorus.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.CrossedCocycle.Splitting

/-!
# Restriction of real norm-one torus parameters

Restriction to the complex Weil group separates dual-torus conjugacy classes of
splittings of the Weil form of the L-group. The only coordinate left to match is the
value over the quaternionic generator, where conjugation acts by a square.
The image consists precisely of characters trivial on the real units. The square of
every lift of `jz` has trivial dual coordinate, forcing triviality on negative reals
and hence on all real units. Conversely, sending `j` to its canonical lift suffices.
Both results apply to abstract splittings, without continuity.
-/

public section

open SemidirectProduct
open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilGroupReal

namespace TauCeti.Langlands.RealNormOneTorus

variable (φ ψ : (toGroupExtension (galoisAction.comp toGalois.toMonoidHom)).Splitting)

/-- A prescribed dual-torus element conjugates two splittings exactly when their
restricted characters agree and its square accounts for the discrepancy at `j`. -/
theorem inl_smul_eq_iff
    (a : ℂˣ) :
    (toGroupExtension (galoisAction.comp toGalois.toMonoidHom)).inl a • φ = ψ ↔
      (∀ z, (φ (includeComplex z)).left = (ψ (includeComplex z)).left) ∧
        a ^ 2 = (ψ j).left / (φ j).left := by
  have hc (z : WeilGroupComplex) :
      inl a * φ (includeComplex z) * (inl a)⁻¹ = φ (includeComplex z) :=
    ((commute_inl_iff _ a).mpr (.inl ⟨z, (right_splitting φ _).symm⟩)).symm.mul_inv_cancel
  have hj : (inl a * φ j * (inl a)⁻¹).left = a ^ 2 * (φ j).left := by
    rw [← map_inv]
    simp [right_splitting, sq, mul_assoc, mul_comm]
  let χ := (toGroupExtension (galoisAction.comp toGalois.toMonoidHom)).inl a • φ
  have hχ (w : WeilGroupReal) : χ w = inl a * φ w * (inl a)⁻¹ := by
    dsimp only [χ]
    rw [GroupExtension.Splitting.inl_smul_apply, toGroupExtension_inl]
  constructor
  · intro heq
    have h (w : WeilGroupReal) : inl a * φ w * (inl a)⁻¹ = ψ w :=
      (hχ w).symm.trans (DFunLike.congr_fun heq w)
    refine ⟨fun z ↦ congrArg left ((hc z).symm.trans (h _)), eq_div_iff_mul_eq'.mpr ?_⟩
    rw [← hj, h]
  · rintro ⟨h, ha⟩
    suffices (χ : WeilGroupReal →* WeilLGroup) = (ψ : WeilGroupReal →* WeilLGroup) from
      DFunLike.ext _ _ fun w ↦ by
        simpa only [MonoidHom.coe_ofClass] using DFunLike.congr_fun this w
    apply WeilGroupReal.hom_ext
    · apply MonoidHom.ext
      intro z
      simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, hχ, hc]
      exact SemidirectProduct.ext (h z) (by simp [right_splitting])
    · simp only [MonoidHom.coe_ofClass, hχ]
      exact SemidirectProduct.ext (hj.trans (eq_div_iff_mul_eq'.mp ha)) (by simp [right_splitting])

/-- Restriction to the complex Weil group detects dual-torus conjugacy of real
norm-one torus parameters. -/
theorem isConj_iff_restriction_eq :
    (toGroupExtension (galoisAction.comp toGalois.toMonoidHom)).IsConj ψ φ ↔
      ∀ z, (φ (includeComplex z)).left = (ψ (includeComplex z)).left := by
  rw [GroupExtension.Splitting.isConj_iff_exists_inl_smul_eq]
  simp_rw [inl_smul_eq_iff φ ψ]
  obtain ⟨a, ha⟩ := TauCeti.IsAlgClosed.exists_sq_eq_units ((ψ j).left / (φ j).left)
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨a, h, ha⟩⟩

/-- A character of the complex Weil group extends to a parameter for the real norm-one
torus exactly when it is trivial on the real units. This describes the image of restriction
for abstract splittings, without imposing continuity. -/
theorem exists_splitting_iff (χ : ℂˣ →* ℂˣ) :
    (∃ σ : (toGroupExtension (galoisAction.comp toGalois.toMonoidHom)).Splitting,
      ∀ z, (σ (includeComplex z)).left = χ z) ↔
      ∀ r : ℝˣ, χ (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) r) = 1 := by
  let ι := Units.map (algebraMap ℝ ℂ : ℝ →* ℂ)
  have hneg : ι (-1) = -1 := Units.map_neg_one (algebraMap ℝ ℂ)
  have hn (z : ℂˣ) : ι (norm (includeComplex z)) = star z * z := by
    ext
    simp [ι, Complex.normSq_eq_conj_mul_self]
  constructor
  · rintro ⟨σ, hσ⟩ r
    have hs (z : ℂˣ) : χ (-1 * star z * z) = 1 := by
      rw [← hσ, ← j_mul_includeComplex_mul_j_mul_includeComplex, map_mul]
      simp [right_splitting]
    have hm : χ (-1) = 1 := by simpa using hs 1
    obtain ⟨w, rfl⟩ := norm_surjective r
    change χ (ι (norm w)) = 1
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
    · rw [hn]
      simpa only [map_mul, hm, one_mul] using hs z
    · rw [map_mul, norm_j, map_mul, hneg, hn, ← mul_assoc]
      exact hs z
  · intro h
    have hm : χ (-1) = 1 := by rw [← hneg]; exact h _
    have hc (z : ℂˣ) : χ (star z) = (χ z)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, ← hn]
      exact h _
    let f := TauCeti.CrossedCocycle.toSemidirectHom
      (β := galoisAction.comp toGalois.toMonoidHom) (η := includeComplex)
      (.ofMonoidHom χ (by intros; simp))
    have hj : (inr j : WeilLGroup) ^ 2 = f (-1) := by
      rw [← map_pow, j_sq]
      apply SemidirectProduct.ext <;> simp [f, hm]
    have hcomm (z : ℂˣ) : inr j * f z = f (star z) * inr j := by
      apply SemidirectProduct.ext <;> simp [f, hc]
    let σ := WeilGroupReal.lift f (inr j) hj hcomm
    have hr : Function.RightInverse σ
        (toGroupExtension (galoisAction.comp toGalois.toMonoidHom)).rightHom := by
      intro w
      rw [toGroupExtension_rightHom, rightHom_eq_right]
      obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w <;> simp [σ, f]
    refine ⟨⟨σ, hr⟩, fun z ↦ ?_⟩
    simp [σ, f]

end TauCeti.Langlands.RealNormOneTorus
