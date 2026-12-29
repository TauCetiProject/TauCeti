/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

/-!
# Real and imaginary parts of complex functionals under compact convergence

For a real topological module `W`, a continuous real-linear functional `T : W →L_c[ℝ] ℂ` has real
and imaginary parts `Re T` and `Im T`, obtained by postcomposition with `Complex.reCLM` and
`Complex.imCLM`. Read as a complex functional, the real part is `(T + conj T) / 2`
(`CompactConvergenceCLM.algebraMap_postcomp_re_postcomp`), and the imaginary part is the real part
of `-i T` (`CompactConvergenceCLM.im_postcomp_eq_re_postcomp_neg_I_smul`).
-/

public section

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

end CompactConvergenceCLM
