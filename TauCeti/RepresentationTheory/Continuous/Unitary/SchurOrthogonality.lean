/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearMap
public import TauCeti.RepresentationTheory.Continuous.Unitary.FormalDegree
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Coefficient maps and Schur orthogonality for a representation with a formal degree

Let `π` be a representation of a group `G` on a Hilbert space `V`, strongly continuous
(`g ↦ π g v` is continuous for every `v`), with a formal degree `d` for a measure `μ` on `G`
(`ContRepresentation.HasFormalDegree π μ d`): `∫ |⟪π(g) v, w⟫|² dμ(g) = ‖v‖² ‖w‖² / d`. Then every
matrix coefficient lies in `L²(μ)`, and:

* for fixed `v`, the **coefficient map** `w ↦ ⟪π(·) v, w⟫ : V → L²(μ)`
  (`ContRepresentation.HasFormalDegree.coeffLp`) is linear with
  `‖⟪π(·) v, w⟫‖₂ = ‖v‖ ‖w‖ / √d`; for a unit vector `v`, the **normalized coefficient map**
  `w ↦ √d ⟪π(·) v, w⟫` is a linear isometry
  (`ContRepresentation.HasFormalDegree.normalizedCoeffLp`);
* the **Schur orthogonality relations** hold in each pair of vectors separately:
  `∫ conj ⟪π(g) v, w₁⟫ ⟪π(g) v, w₂⟫ dμ = ‖v‖² ⟪w₁, w₂⟫ / d`
  (`ContRepresentation.HasFormalDegree.integral_conj_inner_mul_inner_right`) and
  `∫ conj ⟪π(g) v₁, w⟫ ⟪π(g) v₂, w⟫ dμ = ⟪v₂, v₁⟫ ‖w‖² / d`
  (`ContRepresentation.HasFormalDegree.integral_conj_inner_mul_inner_left`), by polarization of
  the defining identity;
* over `ℂ`, the full relations
  `∫ conj ⟪π(g) v₁, w₁⟫ ⟪π(g) v₂, w₂⟫ dμ = ⟪v₂, v₁⟫ ⟪w₁, w₂⟫ / d`
  (`ContRepresentation.HasFormalDegree.integral_conj_inner_mul_inner`), by a second polarization:
  for fixed `v₁, v₂` both sides are sesquilinear in `(w₁, w₂)` and agree on the diagonal.

The full relations need complex scalars: the rotation representation of `SO(2)` on `ℝ²` satisfies
the defining identity with `d = 2` for normalized Haar measure, while
`∫ ⟪R_θ e₁, e₁⟫ ⟪R_θ e₂, e₂⟫ dθ = ∫ cos² θ dθ = 1/2` although `⟪e₁, e₂⟫ = 0`.

For a square-integrable irreducible unitary representation of a unimodular locally compact group
the existence of a formal degree is Schur orthogonality itself; this file derives the coefficient
maps and the polarized relations from it.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and their formal degrees).
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ContRepresentation

section RCLike

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {μ : Measure G} {d : ℝ}

namespace HasFormalDegree

variable (h : HasFormalDegree π μ d) (hπ : ∀ v, Continuous fun g ↦ π g v)
include h hπ

/-- The `L²` norm of a matrix coefficient of a representation with formal degree `d` is
`‖v‖ ‖w‖ / √d`. -/
theorem eLpNorm_inner (v w : V) :
    eLpNorm (fun g ↦ ⟪π g v, w⟫_𝕜) 2 μ = ENNReal.ofReal (‖v‖ * ‖w‖ / √d) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    ((hπ v).inner continuous_const).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [h.lintegral_enorm_inner_sq, ENNReal.ofReal_rpow_of_nonneg (by have := h.pos; positivity)
    (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div' _ h.pos.le, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg w)]

/-- The matrix coefficients of a strongly continuous representation with a formal degree are
square integrable. -/
theorem memLp_inner (v w : V) : MemLp (fun g ↦ ⟪π g v, w⟫_𝕜) 2 μ :=
  memLp_iff.2 (by
    rw [h.eLpNorm_inner hπ]
    exact ENNReal.ofReal_lt_top)

/-- The **coefficient map** of `v`: `w ↦ ⟪π(·) v, w⟫` as a linear map into `L²(μ)`. -/
noncomputable def coeffLp (v : V) : V →ₗ[𝕜] Lp 𝕜 2 μ where
  toFun w := (h.memLp_inner hπ v w).toLp _
  map_add' w₁ w₂ := by
    simp only [inner_add_right]
    exact MemLp.toLp_add (h.memLp_inner hπ v w₁) (h.memLp_inner hπ v w₂)
  map_smul' c w := by
    simp only [inner_smul_right, RingHom.id_apply]
    exact MemLp.toLp_const_smul c (h.memLp_inner hπ v w)

/-- `h.coeffLp hπ v w` is `g ↦ ⟪π g v, w⟫` as an element of `L²(μ)`. -/
theorem coeffLp_apply (v w : V) : h.coeffLp hπ v w = (h.memLp_inner hπ v w).toLp _ :=
  (rfl)

/-- `h.coeffLp hπ v w` is the class of `g ↦ ⟪π g v, w⟫`. -/
theorem coeFn_coeffLp (v w : V) : h.coeffLp hπ v w =ᵐ[μ] fun g ↦ ⟪π g v, w⟫_𝕜 :=
  MemLp.coeFn_toLp (h.memLp_inner hπ v w)

/-- The coefficient map multiplies norms by `‖v‖ / √d`. -/
@[simp]
theorem norm_coeffLp (v w : V) : ‖h.coeffLp hπ v w‖ = ‖v‖ * ‖w‖ / √d := by
  rw [coeffLp_apply, Lp.norm_toLp, h.eLpNorm_inner hπ,
    ENNReal.toReal_ofReal (by have := h.pos; positivity)]

/-- The `L²` inner product of two coefficient classes is the integral of the product of the
conjugate of the first coefficient with the second. -/
theorem inner_coeffLp_coeffLp_eq_integral (v₁ v₂ w₁ w₂ : V) :
    ⟪h.coeffLp hπ v₁ w₁, h.coeffLp hπ v₂ w₂⟫_𝕜 =
      ∫ g, conj ⟪π g v₁, w₁⟫_𝕜 * ⟪π g v₂, w₂⟫_𝕜 ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_coeffLp hπ v₁ w₁, h.coeFn_coeffLp hπ v₂ w₂] with g h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, mul_comm]

/-- **Schur orthogonality in the second vectors**, `L²` form:
`⟪⟪π(·) v, w₁⟫, ⟪π(·) v, w₂⟫⟫ = (‖v‖² / d) ⟪w₁, w₂⟫`. -/
theorem inner_coeffLp_coeffLp_right (v w₁ w₂ : V) :
    ⟪h.coeffLp hπ v w₁, h.coeffLp hπ v w₂⟫_𝕜 = ((‖v‖ ^ 2 / d : ℝ) : 𝕜) * ⟪w₁, w₂⟫_𝕜 := by
  rw [LinearMap.inner_map_map_of_norm_map_eq_mul (h.coeffLp hπ v) (c := ‖v‖ / √d)
    (fun w ↦ by rw [h.norm_coeffLp hπ]; ring), div_pow, Real.sq_sqrt h.pos.le]

/-- **Schur orthogonality in the second vectors**:
`∫ conj ⟪π(g) v, w₁⟫ ⟪π(g) v, w₂⟫ dμ = ‖v‖² ⟪w₁, w₂⟫ / d`. -/
theorem integral_conj_inner_mul_inner_right (v w₁ w₂ : V) :
    ∫ g, conj ⟪π g v, w₁⟫_𝕜 * ⟪π g v, w₂⟫_𝕜 ∂μ = ((‖v‖ ^ 2 / d : ℝ) : 𝕜) * ⟪w₁, w₂⟫_𝕜 := by
  rw [← h.inner_coeffLp_coeffLp_eq_integral hπ, h.inner_coeffLp_coeffLp_right hπ]

/-- The **normalized coefficient map** of a unit vector `v`, `w ↦ √d ⟪π(·) v, w⟫`, is a linear
isometry into `L²(μ)`. -/
noncomputable def normalizedCoeffLp (v : V) (hv : ‖v‖ = 1) : V →ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toLinearMap := ((√d : ℝ) : 𝕜) • h.coeffLp hπ v
  norm_map' w := by
    rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, h.norm_coeffLp hπ, hv,
      abs_of_nonneg (Real.sqrt_nonneg d)]
    field_simp [(Real.sqrt_pos.2 h.pos).ne']

/-- The normalized coefficient map is `√d` times the coefficient map. -/
@[simp]
theorem normalizedCoeffLp_apply (v : V) (hv : ‖v‖ = 1) (w : V) :
    h.normalizedCoeffLp hπ v hv w = ((√d : ℝ) : 𝕜) • h.coeffLp hπ v w :=
  (rfl)

/-- `h.normalizedCoeffLp hπ v hv w` is the class of `g ↦ √d ⟪π g v, w⟫`. -/
theorem coeFn_normalizedCoeffLp (v : V) (hv : ‖v‖ = 1) (w : V) :
    h.normalizedCoeffLp hπ v hv w =ᵐ[μ] fun g ↦ ((√d : ℝ) : 𝕜) * ⟪π g v, w⟫_𝕜 := by
  rw [normalizedCoeffLp_apply]
  filter_upwards [Lp.coeFn_smul ((√d : ℝ) : 𝕜) (h.coeffLp hπ v w), h.coeFn_coeffLp hπ v w]
    with g h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]

/-- The `L²` norm of the conjugate `g ↦ ⟪w, π g v⟫` of a matrix coefficient is
`‖v‖ ‖w‖ / √d`. -/
theorem eLpNorm_inner_left (v w : V) :
    eLpNorm (fun g ↦ ⟪w, π g v⟫_𝕜) 2 μ = ENNReal.ofReal (‖v‖ * ‖w‖ / √d) := by
  have hstar : (fun g ↦ ⟪w, π g v⟫_𝕜) = star fun g ↦ ⟪π g v, w⟫_𝕜 :=
    funext fun g ↦ (inner_conj_symm w (π g v)).symm
  rw [hstar, eLpNorm_star, h.eLpNorm_inner hπ]

/-- The square integrable function `g ↦ ⟪w, π g v⟫`, the conjugate of a matrix coefficient. -/
theorem memLp_inner_left (v w : V) : MemLp (fun g ↦ ⟪w, π g v⟫_𝕜) 2 μ :=
  memLp_iff.2 (by
    rw [h.eLpNorm_inner_left hπ]
    exact ENNReal.ofReal_lt_top)

/-- The coefficient map in the first vector, `v ↦ ⟪w, π(·) v⟫`, the conjugate of the matrix
coefficient, as a linear map into `L²(μ)`. -/
noncomputable def coeffLpLeft (w : V) : V →ₗ[𝕜] Lp 𝕜 2 μ where
  toFun v := (h.memLp_inner_left hπ v w).toLp _
  map_add' v₁ v₂ := by
    simp only [map_add, inner_add_right]
    exact MemLp.toLp_add (h.memLp_inner_left hπ v₁ w) (h.memLp_inner_left hπ v₂ w)
  map_smul' c v := by
    simp only [map_smul, inner_smul_right, RingHom.id_apply]
    exact MemLp.toLp_const_smul c (h.memLp_inner_left hπ v w)

/-- `h.coeffLpLeft hπ w v` is `g ↦ ⟪w, π g v⟫` as an element of `L²(μ)`. -/
theorem coeffLpLeft_apply (w v : V) :
    h.coeffLpLeft hπ w v = (h.memLp_inner_left hπ v w).toLp _ :=
  (rfl)

/-- `h.coeffLpLeft hπ w v` is the class of `g ↦ ⟪w, π g v⟫`. -/
theorem coeFn_coeffLpLeft (w v : V) : h.coeffLpLeft hπ w v =ᵐ[μ] fun g ↦ ⟪w, π g v⟫_𝕜 :=
  MemLp.coeFn_toLp (h.memLp_inner_left hπ v w)

/-- The coefficient map in the first vector multiplies norms by `‖w‖ / √d`. -/
@[simp]
theorem norm_coeffLpLeft (w v : V) : ‖h.coeffLpLeft hπ w v‖ = ‖v‖ * ‖w‖ / √d := by
  rw [coeffLpLeft_apply, Lp.norm_toLp, h.eLpNorm_inner_left hπ,
    ENNReal.toReal_ofReal (by have := h.pos; positivity)]

/-- **Schur orthogonality in the first vectors**:
`∫ conj ⟪π(g) v₁, w⟫ ⟪π(g) v₂, w⟫ dμ = ⟪v₂, v₁⟫ ‖w‖² / d`. -/
theorem integral_conj_inner_mul_inner_left (v₁ v₂ w : V) :
    ∫ g, conj ⟪π g v₁, w⟫_𝕜 * ⟪π g v₂, w⟫_𝕜 ∂μ = ((‖w‖ ^ 2 / d : ℝ) : 𝕜) * ⟪v₂, v₁⟫_𝕜 := by
  have hinner := LinearMap.inner_map_map_of_norm_map_eq_mul (h.coeffLpLeft hπ w) (c := ‖w‖ / √d)
    (fun v ↦ by rw [h.norm_coeffLpLeft hπ]; ring) v₂ v₁
  rw [div_pow, Real.sq_sqrt h.pos.le, L2.inner_def] at hinner
  rw [← hinner]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_coeffLpLeft hπ w v₁, h.coeFn_coeffLpLeft hπ w v₂] with g h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, inner_conj_symm (π g v₂) w, inner_conj_symm w (π g v₁)]

end HasFormalDegree

end RCLike

section Complex

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : ContRepresentation ℂ G V} {μ : Measure G} {d : ℝ}

namespace HasFormalDegree

variable (h : HasFormalDegree π μ d) (hπ : ∀ v, Continuous fun g ↦ π g v)
include h hπ

/-- **Schur orthogonality**, `L²` form, over `ℂ`:
`⟪⟪π(·) v₁, w₁⟫, ⟪π(·) v₂, w₂⟫⟫ = ⟪v₂, v₁⟫ ⟪w₁, w₂⟫ / d`. -/
theorem inner_coeffLp_coeffLp (v₁ v₂ w₁ w₂ : V) :
    ⟪h.coeffLp hπ v₁ w₁, h.coeffLp hπ v₂ w₂⟫_ℂ = ⟪v₂, v₁⟫_ℂ * ⟪w₁, w₂⟫_ℂ / d := by
  have hdiag (w : V) :
      ⟪h.coeffLp hπ v₁ w, h.coeffLp hπ v₂ w⟫_ℂ = ⟪v₂, v₁⟫_ℂ * ⟪w, w⟫_ℂ / d := by
    rw [h.inner_coeffLp_coeffLp_eq_integral hπ, h.integral_conj_inner_mul_inner_left hπ,
      inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring
  have h₁ := hdiag (w₁ + w₂)
  have h₂ := hdiag (w₁ - w₂)
  have h₃ := hdiag (w₁ + Complex.I • w₂)
  have h₄ := hdiag (w₁ - Complex.I • w₂)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I] at h₁ h₂ h₃ h₄
  -- `ring` treats `I` as an atom: the polarization combination leaves `I² + 1` times half the
  -- difference of the cross terms, which the `Complex.I_sq` summand cancels.
  linear_combination (h₁ - h₂ - Complex.I * h₃ + Complex.I * h₄) / 4 +
    ((⟪h.coeffLp hπ v₁ w₁, h.coeffLp hπ v₂ w₂⟫_ℂ - ⟪h.coeffLp hπ v₁ w₂, h.coeffLp hπ v₂ w₁⟫_ℂ) -
      (⟪v₂, v₁⟫_ℂ * ⟪w₁, w₂⟫_ℂ / d - ⟪v₂, v₁⟫_ℂ * ⟪w₂, w₁⟫_ℂ / d)) / 2 * Complex.I_sq

/-- **Schur orthogonality** over `ℂ`:
`∫ conj ⟪π(g) v₁, w₁⟫ ⟪π(g) v₂, w₂⟫ dμ = ⟪v₂, v₁⟫ ⟪w₁, w₂⟫ / d`. -/
theorem integral_conj_inner_mul_inner (v₁ v₂ w₁ w₂ : V) :
    ∫ g, conj ⟪π g v₁, w₁⟫_ℂ * ⟪π g v₂, w₂⟫_ℂ ∂μ = ⟪v₂, v₁⟫_ℂ * ⟪w₁, w₂⟫_ℂ / d := by
  rw [← h.inner_coeffLp_coeffLp_eq_integral hπ, h.inner_coeffLp_coeffLp hπ]

end HasFormalDegree

end Complex

end ContRepresentation
