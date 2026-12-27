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

/-- A splitting restricts trivially to the real units. Each negative real unit is the
square of an element of the other Weil coset, whose lift acts by inversion. -/
theorem left_includeComplex_real (x : ℝˣ) :
    (φ (includeComplex (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) x))).left = 1 := by
  let ι := Units.map (algebraMap ℝ ℂ : ℝ →* ℂ)
  have neg (y : ℝˣ) (hy : (y : ℝ) < 0) : (φ (includeComplex (ι y))).left = 1 := by
    obtain ⟨w, rfl⟩ := norm_surjective y
    rw [← sq_eq_norm_of_notMem_range_includeComplex (coe_norm_neg_iff.mp hy), map_pow, sq]
    simp [right_splitting, toGalois_eq_conjAe_iff.mpr hy]
  rcases lt_or_gt_of_ne x.ne_zero with hx | hx
  · exact neg x hx
  have h := neg (-x) (by simpa using hx)
  rw [show -x = (-1 : ℝˣ) * x by simp, map_mul, map_mul, map_mul, mul_left,
    neg (-1) (by simp), right_splitting] at h
  simpa [ι] using h

/-- A complex Weil character occurs as the restriction of a continuous splitting of
the real norm-one torus L-group exactly when it is continuous and trivial on real units.
The extension can be normalized to have trivial dual coordinate at the generator. -/
theorem exists_continuous_splitting_iff (χ : WeilGroupComplex →* ℂˣ) :
    (∃ ψ : (toGroupExtension (galoisAction.comp toGalois.toMonoidHom)).Splitting,
      Continuous ψ ∧ ∀ z, (ψ (includeComplex z)).left = χ z) ↔
    Continuous χ ∧ ∀ x : ℝˣ, χ (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) x) = 1 := by
  constructor
  · rintro ⟨ψ, hc, he⟩
    refine ⟨?_, fun x ↦ (he _).symm.trans (left_includeComplex_real ψ x)⟩
    exact (continuous_left.comp (hc.comp isOpenEmbedding_includeComplex.continuous)).congr he
  rintro ⟨hc, hr⟩
  have hs (z : WeilGroupComplex) : χ (star z) = (χ z)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← map_mul]
    convert hr (norm (includeComplex z)) using 2
    ext
    simp [Complex.normSq_eq_conj_mul_self]
  have hm : χ (-1) = 1 := by simpa using hr (-1)
  let f : WeilGroupComplex →* WeilLGroup :=
    { toFun := fun z ↦ ⟨χ z, includeComplex z⟩
      map_one' := by ext <;> simp
      map_mul' := by intros; apply SemidirectProduct.ext <;> simp }
  have hj : (inr j : WeilLGroup) ^ 2 = f (-1) := by
    apply SemidirectProduct.ext <;> simp [f, sq, hm, j_mul_j]
  have hswap (z : WeilGroupComplex) : (inr j : WeilLGroup) * f z = f (star z) * inr j := by
    apply SemidirectProduct.ext <;> simp [f, hs, includeComplex_mul_j]
  let g := WeilGroupReal.lift f (inr j) hj hswap
  have hg : rightHom.comp g = MonoidHom.id _ := by
    apply WeilGroupReal.hom_ext
    · apply MonoidHom.ext
      intro z
      simp [g, f]
    · simp [g]
  refine ⟨{ toMonoidHom := g, rightInverse_rightHom := DFunLike.congr_fun hg }, ?_, ?_⟩
  · change Continuous g
    rw [continuous_iff_continuous_comp_includeComplex, show g.comp includeComplex = f from
      lift_comp_includeComplex]
    exact hc.semidirectProduct_mk isOpenEmbedding_includeComplex.continuous
  · intro z
    change (g (includeComplex z)).left = χ z
    simp [g, f]

end TauCeti.Langlands.RealNormOneTorus
