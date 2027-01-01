/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Reciprocity
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic

import TauCeti.LinearAlgebra.Matrix.Transvection.Invariant
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary

/-!
# An L-homomorphism along which nothing has a weak lift

Let `L/K` be a finite Galois extension of number fields with relative Weil group `W_{L/K}`, and let
`‖·‖` be its norm, which is `N(v)` at the elements whose image in the idele class group is the class
of a uniformizer at the finite place `v`. The homomorphism

`r : W_{L/K} → GL₂(ℂ)`, `w ↦ !![1, log ‖w‖; 0, 1]`

defines an L-homomorphism from the L-group of `GL_n` to that of `GL₂`. Its value at a Frobenius
element at `v` is the transvection with entry `log N(v) ≠ 0`, which is not semisimple, while Satake
parameters are semisimple by definition. So this L-homomorphism is not admissible, and no
representation of `GL_n(𝔸ᶠ)` has a weak lift along it, automorphic or not. This is why the
functoriality conjecture is restricted to admissible L-homomorphisms.

## Main results

* `TauCeti.Langlands.LHom.exists_apply_eq_transvectionUnit_log_relativeGlobalWeilAbsNorm`: the
  homomorphism `r` exists.
* `TauCeti.Langlands.LHom.isSemisimple_apply_iff_of_apply_eq_transvectionUnit_log`: `r(w)` is
  semisimple exactly if `‖w‖ = 1`.
* `TauCeti.Langlands.LHom.not_isAdmissible_of_apply_eq_transvectionUnit_log`: its L-homomorphism is
  not admissible.
* `TauCeti.Langlands.LHom.not_isWeakLift_of_apply_eq_transvectionUnit_log`: there is no weak lift
  along it.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

open Filter IsDedekindDomain Matrix NumberField TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.Langlands.LHom

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {n : ℕ} {r : RelativeGlobalWeilGroup K L →ₜ* GL (Fin 2) ℂ}

variable (K L) in
/-- There is a continuous homomorphism `W_{L/K} → GL₂(ℂ)` that sends `w` to
`!![1, log ‖w‖; 0, 1]`. -/
theorem exists_apply_eq_transvectionUnit_log_relativeGlobalWeilAbsNorm :
    ∃ r : RelativeGlobalWeilGroup K L →ₜ* GL (Fin 2) ℂ, ∀ w, r w =
      transvectionUnit (zero_ne_one' (Fin 2))
        (Real.log ((relativeGlobalWeilAbsNorm K L w : ℝ≥0) : ℝ) : ℂ) := by
  have hpos (w : RelativeGlobalWeilGroup K L) :
      ((relativeGlobalWeilAbsNorm K L w : ℝ≥0) : ℝ) ≠ 0 := by simp
  refine ⟨⟨MonoidHom.mk' (fun w ↦ transvectionUnit (zero_ne_one' (Fin 2))
    (Real.log ((relativeGlobalWeilAbsNorm K L w : ℝ≥0) : ℝ) : ℂ)) fun w w' ↦ ?_, ?_⟩, fun w ↦ rfl⟩
  · rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul (hpos w) (hpos w'),
      Complex.ofReal_add, transvectionUnit_add]
  · exact (continuous_transvectionUnit _).comp <| Complex.continuous_ofReal.comp <|
      Continuous.log (NNReal.continuous_coe.comp <| Units.continuous_val.comp <|
        continuous_relativeGlobalWeilAbsNorm K L) hpos

/-- The matrix `!![1, log ‖w‖; 0, 1]` is semisimple exactly when `w` has norm `1`. -/
theorem isSemisimple_apply_iff_of_apply_eq_transvectionUnit_log
    (hr : ∀ w, r w = transvectionUnit (zero_ne_one' (Fin 2))
      (Real.log ((relativeGlobalWeilAbsNorm K L w : ℝ≥0) : ℝ) : ℂ))
    (w : RelativeGlobalWeilGroup K L) :
    Module.End.IsSemisimple (r w).val.mulVecLin ↔ relativeGlobalWeilAbsNorm K L w = 1 := by
  rw [hr, coe_transvectionUnit, isSemisimple_mulVecLin_transvection_iff zero_ne_one,
    Complex.ofReal_eq_zero]
  refine ⟨fun h ↦ Units.ext <| NNReal.coe_injective ?_, fun h ↦ by simp [h]⟩
  exact Real.eq_one_of_pos_of_log_eq_zero (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))) h

/-- **The L-homomorphism of `w ↦ !![1, log ‖w‖; 0, 1]` is not admissible.** -/
theorem not_isAdmissible_of_apply_eq_transvectionUnit_log
    (hr : ∀ w, r w = transvectionUnit (zero_ne_one' (Fin 2))
      (Real.log ((relativeGlobalWeilAbsNorm K L w : ℝ≥0) : ℝ) : ℂ)) :
    ¬ (ofContinuousMonoidHom n r).IsAdmissible := by
  obtain ⟨w, hw⟩ := relativeGlobalWeilAbsNorm_surjective K L (Units.mk0 2 two_ne_zero)
  rw [isAdmissible_ofContinuousMonoidHom_iff]
  intro h
  have h1 := (isSemisimple_apply_iff_of_apply_eq_transvectionUnit_log hr w).1 (h w)
  simp [hw, Units.ext_iff] at h1

/-- **No representation has a weak lift along the L-homomorphism of `w ↦ !![1, log ‖w‖; 0, 1]`.**
Suppose that for almost all places `v` the image in `C_K` of every element of `Φ v` is the class of
a uniformizer at `v`, and that infinitely many of the sets `Φ v` are nonempty. Then no `P` is a weak
lift of any `π`. -/
theorem not_isWeakLift_of_apply_eq_transvectionUnit_log
    (hr : ∀ w, r w = transvectionUnit (zero_ne_one' (Fin 2))
      (Real.log ((relativeGlobalWeilAbsNorm K L w : ℝ≥0) : ℝ) : ℂ))
    {Φ : HeightOneSpectrum (𝓞 K) → Set (RelativeGlobalWeilGroup K L)}
    (hΦ : ∀ᶠ v in cofinite, ∀ w ∈ Φ v, ∃ ϖ : (v.adicCompletion K)ˣ,
      Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1) ∧
        relativeGlobalWeilToIdeleClass K L w = IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ)
    (hne : ∃ᶠ v in cofinite, (Φ v).Nonempty)
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V)
    (P : Representation ℂ (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) V') :
    ¬ (ofContinuousMonoidHom n r).IsWeakLift Φ π P := by
  intro h
  obtain ⟨v, ⟨w, hw⟩, hv, ⟨t, ht⟩, hs⟩ := (hne.and_eventually <| hΦ.and <|
    (isWeakLift_iff_forall.1 h).1.and h.eventually_isSemisimple).exists
  obtain ⟨ϖ, hϖ, hϖw⟩ := hv w hw
  have hN := coe_relativeGlobalWeilAbsNorm_of_transfer_eq_ofAdicCompletion v hϖ
    (hϖw ▸ (ideleClassExtension_relativeGlobalWeilToIdeleClass w).symm)
  have hs' := hs t ht w hw
  rw [generalLinearHom_ofContinuousMonoidHom_apply,
    isSemisimple_apply_iff_of_apply_eq_transvectionUnit_log hr] at hs'
  rw [hs', Units.val_one, NNReal.coe_one] at hN
  exact (Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top).ne (mod_cast hN)

end TauCeti.Langlands.LHom
