/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.RepresentationTheory.Langlands.RealNormOneTorus
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Restriction of real norm-one torus parameters

Restriction to the complex Weil group separates dual-torus conjugacy classes of
splittings of the Weil form of the L-group. The only coordinate left to match is the
value over the quaternionic generator, where conjugation acts by a square.
This argument applies even to abstract splittings, without continuity.
-/

public section

open SemidirectProduct
open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilGroupReal

namespace TauCeti.Langlands.RealNormOneTorus

variable (φ ψ : (toGroupExtension (galoisAction.comp toGalois.toMonoidHom)).Splitting)

/-- A prescribed dual-torus element conjugates two splittings exactly when their
restricted characters agree and its square accounts for the discrepancy at `j`. -/
theorem conj_splitting_eq_iff
    (a : ℂˣ) :
    (∀ w, inl a * φ w * (inl a)⁻¹ = ψ w) ↔
      (∀ z, (φ (includeComplex z)).left = (ψ (includeComplex z)).left) ∧
        a ^ 2 = (ψ j).left / (φ j).left := by
  have hc (z : WeilGroupComplex) :
      inl a * φ (includeComplex z) * (inl a)⁻¹ = φ (includeComplex z) :=
    ((commute_inl_iff _ a).mpr (.inl ⟨z, (right_splitting φ _).symm⟩)).symm.mul_inv_cancel
  have hj : (inl a * φ j * (inl a)⁻¹).left = a ^ 2 * (φ j).left := by
    rw [← map_inv]
    simp [right_splitting, sq, mul_assoc, mul_comm]
  constructor
  · intro h
    refine ⟨fun z ↦ congrArg left ((hc z).symm.trans (h _)), eq_div_iff_mul_eq'.mpr ?_⟩
    rw [← hj, h]
  · rintro ⟨h, ha⟩
    suffices (MulAut.conj (inl a : WeilLGroup)).toMonoidHom.comp
        (φ : WeilGroupReal →* WeilLGroup) = (ψ : WeilGroupReal →* WeilLGroup) by
      intro w
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        MonoidHom.coe_ofClass] using DFunLike.congr_fun this w
    apply WeilGroupReal.hom_ext
    · apply MonoidHom.ext
      intro z
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        MonoidHom.coe_ofClass, hc]
      exact SemidirectProduct.ext (h z) (by simp [right_splitting])
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        MonoidHom.coe_ofClass]
      exact SemidirectProduct.ext (hj.trans (eq_div_iff_mul_eq'.mp ha)) (by simp [right_splitting])

/-- Restriction to the complex Weil group detects dual-torus conjugacy of real
norm-one torus parameters. -/
theorem isConj_iff_restriction_eq :
    (toGroupExtension (galoisAction.comp toGalois.toMonoidHom)).IsConj ψ φ ↔
      ∀ z, (φ (includeComplex z)).left = (ψ (includeComplex z)).left := by
  simp only [GroupExtension.IsConj, toGroupExtension_inl]
  simp_rw [funext_iff, @eq_comm WeilLGroup (ψ _) _, conj_splitting_eq_iff φ ψ]
  obtain ⟨a, ha⟩ := Units.isSquare_coe_iff.mp
    (IsAlgClosed.isSquare (((ψ j).left / (φ j).left : ℂˣ) : ℂ))
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨a, h, (sq a).trans ha.symm⟩⟩

end TauCeti.Langlands.RealNormOneTorus
