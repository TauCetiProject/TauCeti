/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Extend
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM.PrecompSMul

/-!
# Complex-linear extensions of real functionals under compact convergence

Let `W` be a complex topological module. A continuous real functional `T : W →L_c[ℝ] ℝ` is the real
part of exactly one complex-linear functional, `T_ℂ w = T w - i T (i w)`
(`CompactConvergenceCLM.extendComplexCLM`, `CompactConvergenceCLM.eq_extendComplexCLM`). This is
Mathlib's `StrongDual.extendRCLike`
(`CompactConvergenceCLM.extendComplexCLM_apply_eq_extendRCLike`), here as a continuous linear map
`T ↦ T_ℂ` for the topologies of uniform convergence on compact sets and with values in the
real-linear maps `W →L_c[ℝ] ℂ`. It turns the multiples `w ↦ T (c w)` of `T` into complex multiples
of `T_ℂ` (`CompactConvergenceCLM.extendComplexCLM_precompSMulCLM`).
-/

public section

noncomputable section

open scoped CompactConvergenceCLM

open Complex ContinuousLinearMap

namespace CompactConvergenceCLM

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [Module ℂ W]
  [IsScalarTower ℝ ℂ W] [ContinuousConstSMul ℂ W]

/-- **The complex-linear functional with real part `T`.** For a continuous real functional `T` on a
complex topological module, this is the functional `T_ℂ w = T w - i T (i w)`. It is complex-linear
(`CompactConvergenceCLM.extendComplexCLM_smul`), and the only complex-linear functional with real
part `T` (`CompactConvergenceCLM.eq_extendComplexCLM`). It is `StrongDual.extendRCLike T`, read as a
real-linear map and continuous in `T` for compact convergence. -/
def extendComplexCLM : (W →L_c[ℝ] ℝ) →L[ℝ] W →L_c[ℝ] ℂ :=
  ofRealCLM.postcompCompactConvergenceCLM W -
    Complex.I • (ofRealCLM.postcompCompactConvergenceCLM W ∘L
      precompSMulCLM (RingHom.id ℝ) ℝ Complex.I)

@[simp]
theorem extendComplexCLM_apply (T : W →L_c[ℝ] ℝ) (w : W) :
    extendComplexCLM T w = T w - Complex.I * T (Complex.I • w) := by
  rw [extendComplexCLM, _root_.sub_apply, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, postcompCompactConvergenceCLM_apply_apply,
    postcompCompactConvergenceCLM_apply_apply, precompSMulCLM_apply, smul_eq_mul,
    ofRealCLM_apply, ofRealCLM_apply]

/-- The functional `T_ℂ` is Mathlib's extension `StrongDual.extendRCLike` of `T`. -/
theorem extendComplexCLM_apply_eq_extendRCLike (T : W →L_c[ℝ] ℝ) (w : W) :
    extendComplexCLM T w = StrongDual.extendRCLike (𝕜 := ℂ) (F := W) T w :=
  extendComplexCLM_apply _ _

/-- The functional `T_ℂ` is complex-linear: `T_ℂ (c w) = c T_ℂ w`. -/
theorem extendComplexCLM_smul (T : W →L_c[ℝ] ℝ) (c : ℂ) (w : W) :
    extendComplexCLM T (c • w) = c * extendComplexCLM T w := by
  rw [extendComplexCLM_apply_eq_extendRCLike, extendComplexCLM_apply_eq_extendRCLike, map_smul,
    smul_eq_mul]

/-- The real part of `T_ℂ` is `T`. -/
theorem re_postcomp_extendComplexCLM (T : W →L_c[ℝ] ℝ) :
    reCLM.postcompCompactConvergenceCLM _ (extendComplexCLM T) = T := by
  ext w
  rw [postcompCompactConvergenceCLM_apply_apply, extendComplexCLM_apply]
  simp

/-- The imaginary part of `T_ℂ` is `w ↦ T (-i w)`. -/
theorem im_postcomp_extendComplexCLM (T : W →L_c[ℝ] ℝ) :
    imCLM.postcompCompactConvergenceCLM _ (extendComplexCLM T) =
      precompSMulCLM (RingHom.id ℝ) ℝ (-Complex.I) T := by
  ext w
  rw [postcompCompactConvergenceCLM_apply_apply, extendComplexCLM_apply, precompSMulCLM_apply]
  simp

/-- A real functional is determined by its complex-linear extension. -/
theorem extendComplexCLM_injective :
    Function.Injective (extendComplexCLM : (W →L_c[ℝ] ℝ) →L[ℝ] W →L_c[ℝ] ℂ) :=
  Function.LeftInverse.injective re_postcomp_extendComplexCLM

/-- **Uniqueness of the complex-linear extension.** A real-linear functional `S` with
`S (i w) = i S w` is `T_ℂ` for its real part `T`. -/
theorem eq_extendComplexCLM {S : W →L_c[ℝ] ℂ} (hS : ∀ w, S (Complex.I • w) = Complex.I * S w) :
    S = extendComplexCLM (reCLM.postcompCompactConvergenceCLM _ S) := by
  ext w
  rw [extendComplexCLM_apply, postcompCompactConvergenceCLM_apply_apply,
    postcompCompactConvergenceCLM_apply_apply, hS]
  apply Complex.ext <;> simp

/-- The passage from `T` to `T_ℂ` is complex-linear: the extension of `w ↦ T (c w)` is `c T_ℂ`. -/
@[simp]
theorem extendComplexCLM_precompSMulCLM (c : ℂ) (T : W →L_c[ℝ] ℝ) :
    extendComplexCLM (precompSMulCLM (RingHom.id ℝ) ℝ c T) = c • extendComplexCLM T := by
  ext w
  rw [_root_.smul_apply, smul_eq_mul, ← extendComplexCLM_smul]
  simp only [extendComplexCLM_apply, precompSMulCLM_apply, smul_comm c Complex.I w]

end CompactConvergenceCLM
