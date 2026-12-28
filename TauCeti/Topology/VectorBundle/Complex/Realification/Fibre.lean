/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complexification
public import TauCeti.Topology.VectorBundle.Conjugate
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Complexification of the underlying real bundle

The complexification of a complex vector space, regarded as a real vector space, is the
direct sum of that space and its conjugate. We use the native tensor complexification topology.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974),
  Lemma 15.4, pp. 176–177.
-/

public section

noncomputable section

open Bundle ComplexConjugate
open scoped TensorProduct

namespace TauCeti

open Conjugate

/-- Derive the real normed structure from the compatible complex one. -/
local instance realificationRealNormedSpace (W : Type*) [SeminormedAddCommGroup W]
    [NormedSpace ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W] : NormedSpace ℝ W :=
  { ‹Module ℝ W› with
    norm_smul_le := fun r v ↦ by
      rw [← algebraMap_smul ℂ r v]
      simpa using norm_smul_le (algebraMap ℝ ℂ r) v }

section HalfCoordinates

variable (W : Type*) [AddCommGroup W] [Module ℂ W] [Module ℝ W]

/-- The two half-coordinate tensors recover the original tensor. -/
private theorem realification_half_coordinates_left (u : ℂ ⊗[ℝ] W) :
    1 ⊗ₜ[ℝ] ((1 / 2 : ℂ) • ((realPart W u + Complex.I • imaginaryPart W u) +
      ofConj (toConj (realPart W u - Complex.I • imaginaryPart W u)))) +
      Complex.I ⊗ₜ[ℝ] ((-Complex.I / 2) •
        ((realPart W u + Complex.I • imaginaryPart W u) -
          ofConj (toConj (realPart W u - Complex.I • imaginaryPart W u)))) = u := by
  apply complexification_ext
  · simp only [map_add, realPart_tmul, Complex.one_re, Complex.I_re, one_smul,
      zero_smul, add_zero, ofConj_toConj]
    module
  · simp only [map_add, imaginaryPart_tmul, Complex.one_im, Complex.I_im, zero_smul,
      one_smul, zero_add, ofConj_toConj]
    match_scalars <;> ring_nf
    norm_num [Complex.I_sq]

/-- The realification coordinates recover the prescribed pair. -/
private theorem realification_half_coordinates_right (p : W × Conjugate W) :
    let u := 1 ⊗ₜ[ℝ] ((1 / 2 : ℂ) • (p.1 + ofConj p.2)) +
      Complex.I ⊗ₜ[ℝ] ((-Complex.I / 2) • (p.1 - ofConj p.2))
    (realPart W u + Complex.I • imaginaryPart W u,
      toConj (realPart W u - Complex.I • imaginaryPart W u)) = p := by
  apply Prod.ext
  · simp only [map_add, realPart_tmul, imaginaryPart_tmul, Complex.one_re, Complex.I_re,
      Complex.one_im, Complex.I_im, one_smul, zero_smul, add_zero, zero_add]
    match_scalars <;> ring_nf
    all_goals norm_num [Complex.I_sq]
  · apply ofConj.injective
    simp only [ofConj_toConj, map_add, realPart_tmul, imaginaryPart_tmul, Complex.one_re,
      Complex.I_re, Complex.one_im, Complex.I_im, one_smul, zero_smul, add_zero, zero_add]
    match_scalars <;> ring_nf
    all_goals norm_num [Complex.I_sq]

end HalfCoordinates

section AlgebraicEquivalence

variable (W : Type*) [AddCommGroup W] [Module ℂ W] [Module ℝ W]
  [IsScalarTower ℝ ℂ W]

/-- The algebraic two-entry realification equivalence, independent of tensor topology. -/
@[expose] def complexificationRealificationLinearEquiv : ℂ ⊗[ℝ] W ≃ₗ[ℂ] W × Conjugate W where
  toFun u := (realPart W u + Complex.I • imaginaryPart W u,
    toConj (realPart W u - Complex.I • imaginaryPart W u))
  invFun p := 1 ⊗ₜ[ℝ] ((1 / 2 : ℂ) • (p.1 + ofConj p.2)) +
    Complex.I ⊗ₜ[ℝ] ((-Complex.I / 2) • (p.1 - ofConj p.2))
  left_inv u := private realification_half_coordinates_left W u
  right_inv p := private realification_half_coordinates_right W p
  map_add' u v := by
    apply Prod.ext
    · simp only [Prod.fst_add, map_add, smul_add]; abel
    · simp only [Prod.snd_add, map_add, smul_add, toConj_add, toConj_sub]; abel
  map_smul' c u := by
    apply Prod.ext
    · change realPart W (c • u) + Complex.I • imaginaryPart W (c • u) =
        c • (realPart W u + Complex.I • imaginaryPart W u)
      simp only [realPart_smul, imaginaryPart_smul]
      match_scalars <;> apply Complex.ext <;> simp
    · apply ofConj.injective
      change realPart W (c • u) - Complex.I • imaginaryPart W (c • u) =
        conj c • (realPart W u - Complex.I • imaginaryPart W u)
      simp only [realPart_smul, imaginaryPart_smul]
      match_scalars <;> apply Complex.ext <;> simp

end AlgebraicEquivalence

variable (W : Type*) [AddCommGroup W] [Module ℂ W] [Module ℝ W]
  [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousConstSMul ℂ W]
  [IsScalarTower ℝ ℂ W]
  [TopologicalSpace (ℂ ⊗[ℝ] W)] [IsComplexificationTopology W]

/-- The native complexification of the underlying real space is the sum with its conjugate. -/
@[expose] def complexificationRealificationEquiv : ℂ ⊗[ℝ] W ≃L[ℂ] W × Conjugate W :=
  { complexificationRealificationLinearEquiv W with
  continuous_toFun := by
    simpa only [complexificationRealificationLinearEquiv, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Function.comp_apply,
      realPartCLM_apply, imaginaryPartCLM_apply] using
      ((realPartCLM W).continuous.add ((imaginaryPartCLM W).continuous.const_smul Complex.I)).prodMk
      (continuous_toConj.comp ((realPartCLM W).continuous.sub
        ((imaginaryPartCLM W).continuous.const_smul Complex.I)))
  continuous_invFun := continuous_complexification_iff.mpr ⟨by
    exact ((continuous_fst.add (continuous_ofConj.comp continuous_snd)).const_smul
      (1 / 2 : ℂ)).congr fun p ↦ by
         simp [complexificationRealificationLinearEquiv, Pi.add_apply, Pi.smul_apply, smul_add]
    , by
    exact ((continuous_fst.sub (continuous_ofConj.comp continuous_snd)).const_smul
      (-Complex.I / 2)).congr fun p ↦ by
         simp [complexificationRealificationLinearEquiv, Pi.sub_apply, Pi.smul_apply]⟩ }

/-- The equivalence in the native real and imaginary coordinates. -/
theorem complexificationRealificationEquiv_apply (u : ℂ ⊗[ℝ] W) :
    complexificationRealificationEquiv W u =
      (realPart W u + Complex.I • imaginaryPart W u,
        toConj (realPart W u - Complex.I • imaginaryPart W u)) := rfl

/-- On a decomposable tensor the two components use the original and conjugated actions. -/
@[simp] theorem complexificationRealificationEquiv_tmul (c : ℂ) (w : W) :
    complexificationRealificationEquiv W (c ⊗ₜ[ℝ] w) = (c • w, c • toConj w) := by
  rw [complexificationRealificationEquiv_apply, realPart_tmul, imaginaryPart_tmul]
  apply Prod.ext
  · match_scalars; apply Complex.ext <;> simp
  · apply ofConj.injective
    simp only [ofConj_toConj, ofConj_smul]
    match_scalars; apply Complex.ext <;> simp

/-- The inverse retains the two real coordinates and the factor of one half. -/
theorem complexificationRealificationEquiv_symm_apply (p : W × Conjugate W) :
    (complexificationRealificationEquiv W).symm p =
      1 ⊗ₜ[ℝ] ((1 / 2 : ℂ) • (p.1 + ofConj p.2)) +
        Complex.I ⊗ₜ[ℝ] ((-Complex.I / 2) • (p.1 - ofConj p.2)) := rfl

variable {W} {W' : Type*} [AddCommGroup W'] [Module ℂ W'] [Module ℝ W']
  [TopologicalSpace W'] [IsTopologicalAddGroup W'] [ContinuousConstSMul ℂ W']
  [IsScalarTower ℝ ℂ W']
  [TopologicalSpace (ℂ ⊗[ℝ] W')] [IsComplexificationTopology W']

/-- Changing complex-linear frames commutes with the native realification equivalence. -/
theorem complexificationRealificationEquiv_map (T : W →L[ℂ] W') (u : ℂ ⊗[ℝ] W) :
    complexificationRealificationEquiv W'
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (T.toLinearMap.restrictScalars ℝ) u) =
      (T (complexificationRealificationEquiv W u).1,
        T.conjugate (complexificationRealificationEquiv W u).2) := by
  induction u using TensorProduct.inductionOn with
  | tmul c w => simp
  | add u v hu hv =>
    simp only [map_add, hu, hv, Prod.fst_add, Prod.snd_add]
    exact Prod.ext rfl rfl

end TauCeti
