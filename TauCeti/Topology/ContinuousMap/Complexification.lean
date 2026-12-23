/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Module.Complexification
public import TauCeti.Analysis.Normed.Order.Lattice.Power
import TauCeti.Topology.ContinuousMap.Ordered

/-!
# The complexification of `C(K, ℝ)`

For a compact space `K`, the complexification of the real Banach space `C(K, ℝ)` with its Taylor
norm `‖x + i y‖ = sup_θ ‖cos θ • x - sin θ • y‖` is isometric to `C(K, ℂ)` with the uniform norm,
via `x + i y ↦ (t ↦ x t + i y t)`. This identifies continuous complex-valued functions with the
complexification of a real Banach lattice, so that complex operators on `C(K, ℂ)` arise as
complexifications of real operators on `C(K, ℝ)`.

The isometry comes from interchanging two suprema. When the seminorm of a real space `X` is the
supremum of `|φ t x|` over a family of real functionals `φ t`, the Taylor seminorm of `x + i y`
is the supremum of the moduli `|φ t x + i φ t y|`
(`TauCeti.Complexification.norm_le_iff_of_norm_le_iff`). For `C(K, ℝ)` the functionals are the
point evaluations.

In the real Banach lattice `C(K, ℝ)` the lattice `ℓ²` sum `(|x|² + |y|²) ^ (1 / 2)` of the two
coordinates is the pointwise modulus of the complex function `x + i y`, so on `C(K, ℝ)` the
Taylor norm of `x + i y` equals the norm of this lattice modulus. On a general real Banach
lattice the two norms are only equivalent.

## Main declarations

* `TauCeti.Complexification.equivContinuousMap`: the complex-linear isometric equivalence between
  the complexification of `C(K, ℝ)` and `C(K, ℂ)`.
* `TauCeti.Complexification.latticePower_re_im_iff`: the lattice `ℓ²` sum of the real and
  imaginary parts is the pointwise complex modulus, for any topological space `K`.
* `TauCeti.Complexification.norm_eq_norm_of_latticePower`: on `C(K, ℝ)` the Taylor norm equals
  the norm of the lattice modulus.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume II,
  Appendix F.
-/

public section

noncomputable section

namespace TauCeti

namespace Complexification

section Supremum

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real functional applied to the real part of a rotation `w • z` is the real part of the
rotated complex number `w * (φ (re z) + i φ (im z))`. -/
private theorem apply_smul_re (φ : Module.Dual ℝ X) (w : ℂ) (z : Complexification X) :
    φ (w • z).re = (w * ⟨φ z.re, φ z.im⟩).re := by
  simp [smul_re, Complex.mul_re]

/-- **The Taylor seminorm of a supremum seminorm.** If the seminorm of `X` is the supremum of
`|φ t x|` over a family of real functionals, then the Taylor seminorm of `z = x + i y` is the
supremum of the moduli `|φ t x + i φ t y|`. Both suprema are stated as least nonnegative upper
bounds. -/
theorem norm_le_iff_of_norm_le_iff {ι : Type*} (φ : ι → Module.Dual ℝ X)
    (hφ : ∀ x : X, ∀ r, 0 ≤ r → (‖x‖ ≤ r ↔ ∀ t, |φ t x| ≤ r)) (z : Complexification X) {r : ℝ}
    (hr : 0 ≤ r) : ‖z‖ ≤ r ↔ ∀ t, ‖(⟨φ t z.re, φ t z.im⟩ : ℂ)‖ ≤ r := by
  refine ⟨fun hz t ↦ ?_, fun h ↦ norm_le_iff.2 fun w ↦ (hφ _ r hr).2 fun t ↦ ?_⟩
  · -- Rotate `c = φ t z.re + i φ t z.im` onto the positive real axis.
    set c : ℂ := ⟨φ t z.re, φ t z.im⟩
    rcases eq_or_ne c 0 with hc | hc
    · rw [hc, norm_zero]
      exact hr
    let w : Circle := ⟨(starRingEnd ℂ) c / ‖c‖, by
      simp [Submonoid.unitSphere, hc]⟩
    have hwc : ((w : ℂ) * c).re = ‖c‖ := by
      have h : (w : ℂ) * c = ‖c‖ := by
        simp only [w, div_mul_eq_mul_div, Complex.conj_mul', pow_two]
        field_simp [norm_ne_zero_iff.2 hc]
      rw [h, Complex.ofReal_re]
    calc ‖c‖ = φ t ((w : ℂ) • z).re := by rw [apply_smul_re, hwc]
      _ ≤ |φ t ((w : ℂ) • z).re| := le_abs_self _
      _ ≤ ‖((w : ℂ) • z).re‖ := (hφ _ _ (norm_nonneg _)).1 le_rfl t
      _ ≤ r := (norm_circle_smul_re_le w z).trans hz
  · rw [apply_smul_re]
    calc |((w : ℂ) * ⟨φ t z.re, φ t z.im⟩).re| ≤ ‖(w : ℂ) * ⟨φ t z.re, φ t z.im⟩‖ :=
          Complex.abs_re_le_norm _
      _ = ‖(⟨φ t z.re, φ t z.im⟩ : ℂ)‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
      _ ≤ r := h t

end Supremum

section ContinuousMap

variable {K : Type*} [TopologicalSpace K]

/-- The pointwise complex function `t ↦ x t + i y t` of `z = x + i y` is continuous. -/
private theorem continuous_mk_re_im (z : Complexification C(K, ℝ)) :
    Continuous fun t ↦ (⟨z.re t, z.im t⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (z.re.continuous.prodMk z.im.continuous)
    |>.congr fun t ↦ by apply Complex.ext <;> simp

/-- **The lattice modulus in `C(K, ℝ)`.** The lattice `ℓ²` sum of the real and imaginary parts of
`z = x + i y` in the real lattice `C(K, ℝ)` is the pointwise modulus `t ↦ |x t + i y t|`. -/
theorem latticePower_re_im_iff {z : Complexification C(K, ℝ)} {u : C(K, ℝ)} :
    LatticePower 2 ![z.re, z.im] u ↔ ∀ t, u t = ‖(⟨z.re t, z.im t⟩ : ℂ)‖ := by
  let g : C(K, ℝ) := ⟨fun t ↦ ‖(⟨z.re t, z.im t⟩ : ℂ)‖, (continuous_mk_re_im z).norm⟩
  have hg : LatticePower 2 ![z.re, z.im] g :=
    continuousMap_latticePower (by norm_num) LinearMap.id (fun _ ↦ rfl) ![z.re, z.im] g fun t ↦ by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp [g, Complex.norm_def, Complex.normSq_apply, ← sq]
  refine ⟨fun h t ↦ by rw [h.unique hg]; rfl, fun h ↦ ?_⟩
  rwa [show u = g from ContinuousMap.ext h]

variable [CompactSpace K]

/-- The uniform norm of `t ↦ x t + i y t` is the Taylor norm of `x + i y`: the point evaluations
realize the uniform norm of `C(K, ℝ)` as a supremum. -/
private theorem norm_mk_re_im (z : Complexification C(K, ℝ)) :
    ‖(⟨fun t ↦ ⟨z.re t, z.im t⟩, continuous_mk_re_im z⟩ : C(K, ℂ))‖ = ‖z‖ := by
  have key (r : ℝ) (hr : 0 ≤ r) :=
    norm_le_iff_of_norm_le_iff (fun t ↦ (ContinuousMap.evalCLM ℝ t).toLinearMap)
      (fun x r hr ↦ by simpa using ContinuousMap.norm_le x hr) z hr
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg z)).2 fun t ↦ ?_)
    ((key _ (norm_nonneg _)).2 fun t ↦ ?_)
  · simpa using (key _ (norm_nonneg z)).1 le_rfl t
  · simpa using ContinuousMap.norm_coe_le_norm
      (⟨fun t ↦ ⟨z.re t, z.im t⟩, continuous_mk_re_im z⟩ : C(K, ℂ)) t

variable (K) in
/-- **The complexification of `C(K, ℝ)`.** For compact `K`, the complexification of `C(K, ℝ)`
with its Taylor norm is complex-linearly isometric to `C(K, ℂ)` with the uniform norm, by sending
`x + i y` to the function `t ↦ x t + i y t`. -/
def equivContinuousMap : Complexification C(K, ℝ) ≃ₗᵢ[ℂ] C(K, ℂ) where
  toFun z := ⟨fun t ↦ ⟨z.re t, z.im t⟩, continuous_mk_re_im z⟩
  invFun f := ⟨⟨fun t ↦ (f t).re, Complex.continuous_re.comp f.continuous⟩,
    ⟨fun t ↦ (f t).im, Complex.continuous_im.comp f.continuous⟩⟩
  map_add' _ _ := (rfl)
  map_smul' c z := by
    ext t
    apply Complex.ext
    · simp [smul_re, Complex.mul_re]
    · simp [Complex.mul_im]
      ring
  left_inv _ := (rfl)
  right_inv _ := (rfl)
  norm_map' := norm_mk_re_im

@[simp]
theorem equivContinuousMap_apply (z : Complexification C(K, ℝ)) (t : K) :
    equivContinuousMap K z t = ⟨z.re t, z.im t⟩ := (rfl)

@[simp]
theorem equivContinuousMap_symm_apply_re (f : C(K, ℂ)) (t : K) :
    ((equivContinuousMap K).symm f).re t = (f t).re := (rfl)

@[simp]
theorem equivContinuousMap_symm_apply_im (f : C(K, ℂ)) (t : K) :
    ((equivContinuousMap K).symm f).im t = (f t).im := (rfl)

/-- A real function, viewed in the complexification, is sent to the same function with complex
values. -/
theorem equivContinuousMap_ofReal (f : C(K, ℝ)) (t : K) :
    equivContinuousMap K (ofReal f) t = f t := by
  apply Complex.ext <;> simp

/-- **The Taylor and lattice norms agree on `C(K, ℝ)`.** The Taylor norm of `z = x + i y` in the
complexification of `C(K, ℝ)` equals the uniform norm of the lattice modulus
`(|x|² + |y|²) ^ (1 / 2)`. -/
theorem norm_eq_norm_of_latticePower {z : Complexification C(K, ℝ)} {u : C(K, ℝ)}
    (h : LatticePower 2 ![z.re, z.im] u) : ‖z‖ = ‖u‖ := by
  rw [← (equivContinuousMap K).norm_map, ContinuousMap.norm_eq_iSup_norm,
    ContinuousMap.norm_eq_iSup_norm]
  simp [latticePower_re_im_iff.1 h]

end ContinuousMap

end Complexification

end TauCeti
