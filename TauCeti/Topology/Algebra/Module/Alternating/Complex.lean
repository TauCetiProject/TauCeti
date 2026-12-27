/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
import TauCeti.LinearAlgebra.Complex.Conjugation
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Real and imaginary parts of complex-valued continuous alternating maps

A real-valued continuous alternating map `c : M [⋀^ι]→L[ℝ] ℝ` is viewed as complex-valued by
composing with `Complex.ofRealCLM`. Its real part, the composition with `Complex.reCLM`, is `c`
again, and its imaginary part, the composition with `Complex.imCLM`, is zero.

## Main results

* `Complex.reCLM_compContinuousAlternatingMap_ofRealCLM`: the real part of a real-valued map.
* `Complex.imCLM_compContinuousAlternatingMap_ofRealCLM`: the imaginary part of a real-valued
  map.
* `ContinuousAlternatingMap.ext_reCLM_imCLM`: complex-valued maps with the same real and imaginary
  parts are equal.
* `ContinuousAlternatingMap.complexificationEquiv`: complex-valued maps are the complexification
  `ℂ ⊗[ℝ] (M [⋀^ι]→L[ℝ] ℝ)` of the real-valued ones; `z ⊗ c` is sent to `z c`
  (`ContinuousAlternatingMap.complexificationEquiv_tmul`), and `f` comes from `1 ⊗ Re f + i ⊗ Im f`
  (`ContinuousAlternatingMap.complexificationEquiv_symm_apply`).
-/

public section

namespace Complex

variable {M ι : Type*} [TopologicalSpace M] [AddCommGroup M] [Module ℝ M]

/-- The real part of a real-valued alternating map, viewed as complex-valued, is itself. -/
@[simp]
theorem reCLM_compContinuousAlternatingMap_ofRealCLM (c : M [⋀^ι]→L[ℝ] ℝ) :
    reCLM.compContinuousAlternatingMap (ofRealCLM.compContinuousAlternatingMap c) = c := by
  ext v
  simp

/-- The imaginary part of a real-valued alternating map, viewed as complex-valued, is zero. -/
@[simp]
theorem imCLM_compContinuousAlternatingMap_ofRealCLM (c : M [⋀^ι]→L[ℝ] ℝ) :
    imCLM.compContinuousAlternatingMap (ofRealCLM.compContinuousAlternatingMap c) = 0 := by
  ext v
  simp

end Complex

namespace ContinuousAlternatingMap

open scoped TensorProduct

variable {M ι : Type*} [TopologicalSpace M] [AddCommGroup M] [Module ℝ M]

/-- Complex-valued continuous alternating maps with the same real and imaginary parts are
equal. -/
theorem ext_reCLM_imCLM {f g : M [⋀^ι]→L[ℝ] ℂ}
    (hre : Complex.reCLM.compContinuousAlternatingMap f =
      Complex.reCLM.compContinuousAlternatingMap g)
    (him : Complex.imCLM.compContinuousAlternatingMap f =
      Complex.imCLM.compContinuousAlternatingMap g) : f = g := by
  ext v
  exact Complex.ext congr($hre v) congr($him v)

/-- A complex-valued continuous alternating map is the sum of its real part and `i` times its
imaginary part, both viewed as complex-valued. -/
theorem ofRealCLM_reCLM_add_I_smul_ofRealCLM_imCLM (f : M [⋀^ι]→L[ℝ] ℂ) :
    Complex.ofRealCLM.compContinuousAlternatingMap (Complex.reCLM.compContinuousAlternatingMap f) +
        Complex.I • Complex.ofRealCLM.compContinuousAlternatingMap
          (Complex.imCLM.compContinuousAlternatingMap f) = f := by
  ext v
  simpa [mul_comm] using Complex.re_add_im (f v)

/-- Complex-valued continuous alternating maps are the complexification of the real-valued ones:
the complex-linear equivalence `ℂ ⊗[ℝ] (M [⋀^ι]→L[ℝ] ℝ) ≃ₗ[ℂ] M [⋀^ι]→L[ℝ] ℂ` sending `z ⊗ c` to
`z c`. -/
noncomputable def complexificationEquiv :
    ℂ ⊗[ℝ] (M [⋀^ι]→L[ℝ] ℝ) ≃ₗ[ℂ] M [⋀^ι]→L[ℝ] ℂ :=
  LinearEquiv.ofBijective
    ((Complex.ofRealCLM.compContinuousAlternatingMapSemilinear (σ := RingHom.id ℝ)
      fun c x ↦ map_smul Complex.ofRealCLM c x).liftBaseChange ℂ) <| by
  -- Recording the type as `Function.Bijective` lets `LinearEquiv.ofBijective_apply` rewrite below.
  refine show Function.Bijective _ from ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    obtain ⟨a, b, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
    have hv (v : ι → M) : (a v : ℂ) + Complex.I * b v = 0 := by
      simpa using congr($(LinearMap.mem_ker.1 hu) v)
    have ha : a = 0 := ext fun v ↦ by simpa using congrArg Complex.re (hv v)
    have hb : b = 0 := ext fun v ↦ by simpa using congrArg Complex.im (hv v)
    simp [ha, hb]
  · intro f
    refine ⟨1 ⊗ₜ Complex.reCLM.compContinuousAlternatingMap f +
      Complex.I ⊗ₜ Complex.imCLM.compContinuousAlternatingMap f, ?_⟩
    simpa using ofRealCLM_reCLM_add_I_smul_ofRealCLM_imCLM f

/-- The complexification equivalence sends `z ⊗ c` to `z c`. -/
theorem complexificationEquiv_tmul (z : ℂ) (c : M [⋀^ι]→L[ℝ] ℝ) :
    complexificationEquiv (z ⊗ₜ[ℝ] c) = z • Complex.ofRealCLM.compContinuousAlternatingMap c := by
  rw [complexificationEquiv, LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul,
    ContinuousLinearMap.compContinuousAlternatingMapSemilinear_apply]

/-- The complexification equivalence sends `z ⊗ c` to `z c`, evaluated on a tuple of vectors. -/
@[simp]
theorem complexificationEquiv_tmul_apply (z : ℂ) (c : M [⋀^ι]→L[ℝ] ℝ) (v : ι → M) :
    complexificationEquiv (z ⊗ₜ[ℝ] c) v = z * c v := by
  simp [complexificationEquiv_tmul]

/-- The element of `ℂ ⊗[ℝ] (M [⋀^ι]→L[ℝ] ℝ)` representing a complex-valued map `f` is
`1 ⊗ Re f + i ⊗ Im f`. -/
@[simp]
theorem complexificationEquiv_symm_apply (f : M [⋀^ι]→L[ℝ] ℂ) :
    complexificationEquiv.symm f = 1 ⊗ₜ Complex.reCLM.compContinuousAlternatingMap f +
      Complex.I ⊗ₜ Complex.imCLM.compContinuousAlternatingMap f := by
  rw [LinearEquiv.symm_apply_eq, map_add, complexificationEquiv_tmul, complexificationEquiv_tmul,
    one_smul, ofRealCLM_reCLM_add_I_smul_ofRealCLM_imCLM]

end ContinuousAlternatingMap
