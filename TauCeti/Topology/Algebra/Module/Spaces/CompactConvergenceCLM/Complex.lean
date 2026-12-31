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
# Complex functionals under compact convergence

For a real topological module `W`, a continuous real-linear functional `T : W →L_c[ℝ] ℂ` has real
and imaginary parts `Re T` and `Im T`, obtained by postcomposition with `Complex.reCLM` and
`Complex.imCLM`. Read as a complex functional, the real part is `(T + conj T) / 2`
(`CompactConvergenceCLM.algebraMap_postcomp_re_postcomp`), and the imaginary part is the real part
of `-i T` (`CompactConvergenceCLM.im_postcomp_eq_re_postcomp_neg_I_smul`).

If `W` is moreover a complex topological module, a continuous real functional `T : W →L_c[ℝ] ℝ` is
the real part of exactly one complex-linear functional, `T_ℂ w = T w - i T (i w)`
(`CompactConvergenceCLM.extendComplexCLM`, `CompactConvergenceCLM.eq_extendComplexCLM`). This is
Mathlib's `StrongDual.extendRCLike`
(`CompactConvergenceCLM.extendComplexCLM_apply_eq_extendRCLike`), here as a continuous linear map
`T ↦ T_ℂ` for the topologies of uniform convergence on compact sets and with values in the
real-linear maps `W →L_c[ℝ] ℂ`. It turns the multiples `w ↦ T (c w)` of `T` into complex multiples
of `T_ℂ` (`CompactConvergenceCLM.extendComplexCLM_precompSMulCLM`). The functionals `T_ℂ` are those
`S` with `S (i w) = i S w` (`CompactConvergenceCLM.mem_range_extendComplexCLM_iff`), and likewise
for any complex structure on `W` (`CompactConvergenceCLM.mem_range_extendComplexCLMOf_iff`).
-/

public section

noncomputable section

open scoped CompactConvergenceCLM

open Complex ContinuousLinearMap

namespace CompactConvergenceCLM

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- **The real part as a complex functional**: the real part of a complex functional `T`, read as
a complex functional, is `(T + conj T) / 2`. -/
theorem algebraMap_postcomp_re_postcomp (T : W →L_c[ℝ] ℂ) :
    ((algebraMapCLM ℝ ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _
        (reCLM.postcompCompactConvergenceCLM _ T) =
      (2⁻¹ : ℂ) • (T + conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) := by
  ext s
  simp only [postcompCompactConvergenceCLM_apply_apply, coe_restrictScalars', algebraMapCLM_apply,
    Complex.coe_algebraMap, reCLM_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, smul_eq_mul]
  rw [re_eq_add_conj, div_eq_inv_mul]

/-- **The imaginary part as a real part**: the imaginary part of a complex functional `T` is the
real part of `-i T`. -/
theorem im_postcomp_eq_re_postcomp_neg_I_smul (T : W →L_c[ℝ] ℂ) :
    imCLM.postcompCompactConvergenceCLM _ T =
      reCLM.postcompCompactConvergenceCLM _ (-Complex.I • T) := by
  ext s
  rw [postcompCompactConvergenceCLM_apply_apply, postcompCompactConvergenceCLM_apply_apply,
    imCLM_apply, reCLM_apply, _root_.smul_apply, smul_eq_mul]
  simp

section ComplexStructure

variable (J : W →L[ℝ] W)

/-- **The complex-linear functional with real part `T`, for a complex structure `J`.** For a
continuous real-linear map `J` on `W`, this is the functional `T_ℂ w = T w - i T (J w)`. Its real
part is `T` (`CompactConvergenceCLM.re_postcomp_extendComplexCLMOf`). If `J` is a complex
structure, `T_ℂ (J w) = i T_ℂ w` (`CompactConvergenceCLM.extendComplexCLMOf_apply_J`), and `T_ℂ` is
the only functional with real part `T` and this property
(`CompactConvergenceCLM.eq_extendComplexCLMOf`). For multiplication by `i` on a complex module
this is `CompactConvergenceCLM.extendComplexCLM`. -/
def extendComplexCLMOf : (W →L_c[ℝ] ℝ) →L[ℝ] W →L_c[ℝ] ℂ :=
  ofRealCLM.postcompCompactConvergenceCLM W -
    Complex.I • (ofRealCLM.postcompCompactConvergenceCLM W ∘L J.precompCompactConvergenceCLM ℝ)

@[simp]
theorem extendComplexCLMOf_apply (T : W →L_c[ℝ] ℝ) (w : W) :
    extendComplexCLMOf J T w = T w - Complex.I * T (J w) := by
  simp only [extendComplexCLMOf, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, postcompCompactConvergenceCLM_apply_apply,
    precompCompactConvergenceCLM_apply_apply, smul_eq_mul, ofRealCLM_apply]

/-- The real part of `T_ℂ` is `T`. -/
theorem re_postcomp_extendComplexCLMOf (T : W →L_c[ℝ] ℝ) :
    reCLM.postcompCompactConvergenceCLM _ (extendComplexCLMOf J T) = T := by
  ext w
  rw [postcompCompactConvergenceCLM_apply_apply, extendComplexCLMOf_apply]
  simp

/-- The imaginary part of `T_ℂ` is `w ↦ -T (J w)`. -/
theorem im_postcomp_extendComplexCLMOf (T : W →L_c[ℝ] ℝ) :
    imCLM.postcompCompactConvergenceCLM _ (extendComplexCLMOf J T) =
      -J.precompCompactConvergenceCLM ℝ T := by
  ext w
  rw [postcompCompactConvergenceCLM_apply_apply, extendComplexCLMOf_apply, _root_.neg_apply,
    precompCompactConvergenceCLM_apply_apply]
  simp

variable {J} in
/-- If `J` is a complex structure, `J ∘ J = -id`, then `T_ℂ` is complex-linear for it:
`T_ℂ (J w) = i T_ℂ w`. -/
theorem extendComplexCLMOf_apply_J (hJ : ∀ w, J (J w) = -w) (T : W →L_c[ℝ] ℝ) (w : W) :
    extendComplexCLMOf J T (J w) = Complex.I * extendComplexCLMOf J T w := by
  rw [extendComplexCLMOf_apply, extendComplexCLMOf_apply, hJ, map_neg, mul_sub, ← mul_assoc,
    Complex.I_mul_I]
  push_cast
  ring

/-- A real functional is determined by its complex-linear extension. -/
theorem extendComplexCLMOf_injective : Function.Injective (extendComplexCLMOf J) :=
  Function.LeftInverse.injective (re_postcomp_extendComplexCLMOf J)

variable {J} in
/-- **Uniqueness of the complex-linear extension.** A real-linear functional `S` with
`S (J w) = i S w` is `T_ℂ` for its real part `T`. -/
theorem eq_extendComplexCLMOf {S : W →L_c[ℝ] ℂ} (hS : ∀ w, S (J w) = Complex.I * S w) :
    S = extendComplexCLMOf J (reCLM.postcompCompactConvergenceCLM _ S) := by
  ext w
  rw [extendComplexCLMOf_apply, postcompCompactConvergenceCLM_apply_apply,
    postcompCompactConvergenceCLM_apply_apply, hS]
  apply Complex.ext <;> simp

variable {J} in
/-- **The complex-linear functionals are the `T_ℂ`.** If `J` is a complex structure, `J ∘ J = -id`,
a real-linear functional `S` with values in `ℂ` is the complex-linear extension of some real
functional exactly when `w ↦ S (J w)` is `i S`. -/
theorem mem_range_extendComplexCLMOf_iff (hJ : ∀ w, J (J w) = -w) {S : W →L_c[ℝ] ℂ} :
    S ∈ Set.range (extendComplexCLMOf J) ↔
      J.precompCompactConvergenceCLM ℂ S = Complex.I • S := by
  refine ⟨?_, fun h ↦ ⟨_, (eq_extendComplexCLMOf fun w ↦ ?_).symm⟩⟩
  · rintro ⟨T, rfl⟩
    ext w
    rw [precompCompactConvergenceCLM_apply_apply, extendComplexCLMOf_apply_J hJ,
      _root_.smul_apply, smul_eq_mul]
  · have hw := DFunLike.congr_fun h w
    rwa [precompCompactConvergenceCLM_apply_apply, _root_.smul_apply, smul_eq_mul] at hw

end ComplexStructure

section ComplexModule

variable [Module ℂ W] [IsScalarTower ℝ ℂ W] [ContinuousConstSMul ℂ W]

/-- **The complex-linear functional with real part `T`.** For a continuous real functional `T` on a
complex topological module, this is the functional `T_ℂ w = T w - i T (i w)`. It is complex-linear
(`CompactConvergenceCLM.extendComplexCLM_smul`), and the only complex-linear functional with real
part `T` (`CompactConvergenceCLM.eq_extendComplexCLM`). It is `StrongDual.extendRCLike T`, read as a
real-linear map and continuous in `T` for compact convergence. It is the extension
`CompactConvergenceCLM.extendComplexCLMOf` for the complex structure `w ↦ i • w`. -/
def extendComplexCLM : (W →L_c[ℝ] ℝ) →L[ℝ] W →L_c[ℝ] ℂ :=
  extendComplexCLMOf (Complex.I • ContinuousLinearMap.id ℝ W)

@[simp]
theorem extendComplexCLM_apply (T : W →L_c[ℝ] ℝ) (w : W) :
    extendComplexCLM T w = T w - Complex.I * T (Complex.I • w) := by
  rw [extendComplexCLM, extendComplexCLMOf_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply]

/-- The functional `T_ℂ` is Mathlib's extension `StrongDual.extendRCLike` of `T`. -/
theorem extendComplexCLM_apply_eq_extendRCLike (T : W →L_c[ℝ] ℝ) (w : W) :
    extendComplexCLM T w = StrongDual.extendRCLike (𝕜 := ℂ) (F := W) T w := by
  rw [StrongDual.extendRCLike_apply (𝕜 := ℂ) (F := W) T w, RCLike.I_to_complex,
    RCLike.ofReal_eq_complex_ofReal, extendComplexCLM_apply]
  -- The two sides now differ only in how `T` is applied: through the coercion of its type
  -- `W →L_c[ℝ] ℝ` on the left, and through that of `StrongDual ℝ W`, of which it is a type
  -- synonym, on the right.
  rfl

/-- The functional `T_ℂ` is complex-linear: `T_ℂ (c w) = c T_ℂ w`. -/
theorem extendComplexCLM_smul (T : W →L_c[ℝ] ℝ) (c : ℂ) (w : W) :
    extendComplexCLM T (c • w) = c * extendComplexCLM T w := by
  rw [extendComplexCLM_apply_eq_extendRCLike, extendComplexCLM_apply_eq_extendRCLike, map_smul,
    smul_eq_mul]

/-- The real part of `T_ℂ` is `T`. -/
theorem re_postcomp_extendComplexCLM (T : W →L_c[ℝ] ℝ) :
    reCLM.postcompCompactConvergenceCLM _ (extendComplexCLM T) = T :=
  re_postcomp_extendComplexCLMOf _ T

/-- The imaginary part of `T_ℂ` is `w ↦ T (-i w)`. -/
theorem im_postcomp_extendComplexCLM (T : W →L_c[ℝ] ℝ) :
    imCLM.postcompCompactConvergenceCLM _ (extendComplexCLM T) =
      precompSMulCLM (RingHom.id ℝ) ℝ (-Complex.I) T := by
  rw [extendComplexCLM, im_postcomp_extendComplexCLMOf]
  ext w
  rw [_root_.neg_apply, precompCompactConvergenceCLM_apply_apply, precompSMulCLM_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, neg_smul, map_neg]

/-- A real functional is determined by its complex-linear extension. -/
theorem extendComplexCLM_injective :
    Function.Injective (extendComplexCLM : (W →L_c[ℝ] ℝ) →L[ℝ] W →L_c[ℝ] ℂ) :=
  extendComplexCLMOf_injective _

/-- **Uniqueness of the complex-linear extension.** A real-linear functional `S` with
`S (i w) = i S w` is `T_ℂ` for its real part `T`. -/
theorem eq_extendComplexCLM {S : W →L_c[ℝ] ℂ} (hS : ∀ w, S (Complex.I • w) = Complex.I * S w) :
    S = extendComplexCLM (reCLM.postcompCompactConvergenceCLM _ S) :=
  eq_extendComplexCLMOf fun w ↦ by
    rw [_root_.smul_apply, ContinuousLinearMap.id_apply, hS]

/-- The passage from `T` to `T_ℂ` is complex-linear: the extension of `w ↦ T (c w)` is `c T_ℂ`. -/
@[simp]
theorem extendComplexCLM_precompSMulCLM (c : ℂ) (T : W →L_c[ℝ] ℝ) :
    extendComplexCLM (precompSMulCLM (RingHom.id ℝ) ℝ c T) = c • extendComplexCLM T := by
  ext w
  rw [_root_.smul_apply, smul_eq_mul, ← extendComplexCLM_smul]
  simp only [extendComplexCLM_apply, precompSMulCLM_apply, smul_comm c Complex.I w]

/-- **The complex-linear functionals are the `T_ℂ`.** A real-linear functional `S` with values in
`ℂ` is the complex-linear extension of some real functional exactly when `w ↦ S (i w)` is `i S`. -/
theorem mem_range_extendComplexCLM_iff {S : W →L_c[ℝ] ℂ} :
    S ∈ Set.range (extendComplexCLM : (W →L_c[ℝ] ℝ) →L[ℝ] W →L_c[ℝ] ℂ) ↔
      precompSMulCLM (RingHom.id ℝ) ℂ Complex.I S = Complex.I • S := by
  have h : precompSMulCLM (RingHom.id ℝ) ℂ Complex.I S =
      (Complex.I • ContinuousLinearMap.id ℝ W).precompCompactConvergenceCLM ℂ S := by
    ext w
    rw [precompSMulCLM_apply, precompCompactConvergenceCLM_apply_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply]
  rw [h]
  exact mem_range_extendComplexCLMOf_iff fun w ↦ by simp [smul_smul]

end ComplexModule

end CompactConvergenceCLM
