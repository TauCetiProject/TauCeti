/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearMap
public import TauCeti.RepresentationTheory.Continuous.Unitary.FormalDegree
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Coefficient maps and Schur orthogonality for a representation with a formal degree

Let `π` be a representation of a group `G` on a Hilbert space `V`, strongly continuous
(`g ↦ π g v` is continuous for every `v`), with a formal degree `d` for a measure `μ` on `G`
(`ContRepresentation.HasFormalDegree π μ d`): `∫ |⟪π(g) v, w⟫|² dμ(g) = ‖v‖² ‖w‖² / d`. Then every
matrix coefficient lies in `L²(μ)`, and:

* for fixed `v`, the **coefficient map** `w ↦ ⟪π(·) v, w⟫ : V → L²(μ)`
  (`ContRepresentation.HasFormalDegree.matrixCoeffLp`) is linear with
  `‖⟪π(·) v, w⟫‖₂ = ‖v‖ ‖w‖ / √d`; for a unit vector `v`, the **normalized coefficient map**
  `w ↦ √d ⟪π(·) v, w⟫` is a linear isometry
  (`ContRepresentation.HasFormalDegree.normalizedMatrixCoeffLp`);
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
the existence of a formal degree is Schur orthogonality itself
(`ContRepresentation.IsTopologicallyIrreducible.exists_hasFormalDegree` in
`TauCeti/RepresentationTheory/Continuous/Unitary/SquareIntegrable.lean`); this file derives the
coefficient maps and the polarized relations from it.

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
    (by norm_num)]
  congr 1
  -- `√(‖v‖² ‖w‖² / d) = ‖v‖ ‖w‖ / √d`
  rw [← Real.sqrt_eq_rpow, ← mul_pow, Real.sqrt_div' _ h.pos.le, Real.sqrt_sq (by positivity)]

/-- The matrix coefficients of a strongly continuous representation with a formal degree are
square integrable. -/
theorem memLp_inner (v w : V) : MemLp (fun g ↦ ⟪π g v, w⟫_𝕜) 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (by
    rw [h.eLpNorm_inner hπ]
    exact ENNReal.ofReal_lt_top)

/-- Every vector of a strongly continuous representation with a formal degree is square
integrable. -/
theorem mem_squareIntegrableVectors (v : V) : v ∈ π.squareIntegrableVectors μ :=
  ContRepresentation.mem_squareIntegrableVectors.2 (h.memLp_inner hπ v)

/-- The **coefficient map** of `v`: `w ↦ ⟪π(·) v, w⟫` as a linear map into `L²(μ)`, the
coefficient map `ContRepresentation.coeffLp` of the square-integrable vector `v`. -/
noncomputable def matrixCoeffLp (v : V) : V →ₗ[𝕜] Lp 𝕜 2 μ :=
  coeffLp (h.mem_squareIntegrableVectors hπ v)

/-- The coefficient map of `v` is the coefficient map `ContRepresentation.coeffLp` of `v` as a
square-integrable vector, so the `coeffLp` API applies to it. -/
theorem matrixCoeffLp_eq_coeffLp (v : V) :
    h.matrixCoeffLp hπ v = coeffLp (h.mem_squareIntegrableVectors hπ v) :=
  (rfl)

/-- `h.matrixCoeffLp hπ v w` is `g ↦ ⟪π g v, w⟫` as an element of `L²(μ)`. -/
theorem matrixCoeffLp_apply (v w : V) :
    h.matrixCoeffLp hπ v w = (h.memLp_inner hπ v w).toLp _ := by
  rw [matrixCoeffLp_eq_coeffLp, coeffLp_apply]

/-- `h.matrixCoeffLp hπ v w` is the class of `g ↦ ⟪π g v, w⟫`. -/
theorem coeFn_matrixCoeffLp (v w : V) : h.matrixCoeffLp hπ v w =ᵐ[μ] fun g ↦ ⟪π g v, w⟫_𝕜 := by
  rw [matrixCoeffLp_eq_coeffLp]
  exact coeFn_coeffLp _ w

/-- The coefficient map multiplies norms by `‖v‖ / √d`. -/
@[simp]
theorem norm_matrixCoeffLp (v w : V) : ‖h.matrixCoeffLp hπ v w‖ = ‖v‖ * ‖w‖ / √d := by
  rw [matrixCoeffLp_apply, Lp.norm_toLp, h.eLpNorm_inner hπ,
    ENNReal.toReal_ofReal (by have := h.pos; positivity)]

/-- The `L²` inner product of two coefficient classes is the integral of the product of the
conjugate of the first coefficient with the second. -/
theorem inner_matrixCoeffLp_matrixCoeffLp_eq_integral (v₁ v₂ w₁ w₂ : V) :
    ⟪h.matrixCoeffLp hπ v₁ w₁, h.matrixCoeffLp hπ v₂ w₂⟫_𝕜 =
      ∫ g, conj ⟪π g v₁, w₁⟫_𝕜 * ⟪π g v₂, w₂⟫_𝕜 ∂μ := by
  rw [matrixCoeffLp_eq_coeffLp, matrixCoeffLp_eq_coeffLp]
  exact inner_coeffLp_coeffLp_eq_integral _ _ w₁ w₂

/-- **Schur orthogonality in the second vectors**, `L²` form:
`⟪⟪π(·) v, w₁⟫, ⟪π(·) v, w₂⟫⟫ = (‖v‖² / d) ⟪w₁, w₂⟫`. -/
theorem inner_matrixCoeffLp_matrixCoeffLp_right (v w₁ w₂ : V) :
    ⟪h.matrixCoeffLp hπ v w₁, h.matrixCoeffLp hπ v w₂⟫_𝕜 =
      ((‖v‖ ^ 2 / d : ℝ) : 𝕜) * ⟪w₁, w₂⟫_𝕜 := by
  rw [LinearMap.inner_map_map_of_norm_map_eq_mul (h.matrixCoeffLp hπ v) (c := ‖v‖ / √d)
    (fun w ↦ by rw [h.norm_matrixCoeffLp hπ]; ring), div_pow, Real.sq_sqrt h.pos.le]

/-- **Schur orthogonality in the second vectors**:
`∫ conj ⟪π(g) v, w₁⟫ ⟪π(g) v, w₂⟫ dμ = ‖v‖² ⟪w₁, w₂⟫ / d`. -/
theorem integral_conj_inner_mul_inner_right (v w₁ w₂ : V) :
    ∫ g, conj ⟪π g v, w₁⟫_𝕜 * ⟪π g v, w₂⟫_𝕜 ∂μ = ((‖v‖ ^ 2 / d : ℝ) : 𝕜) * ⟪w₁, w₂⟫_𝕜 := by
  rw [← h.inner_matrixCoeffLp_matrixCoeffLp_eq_integral hπ,
    h.inner_matrixCoeffLp_matrixCoeffLp_right hπ]

/-- The **normalized coefficient map** of a unit vector `v`, `w ↦ √d ⟪π(·) v, w⟫`, is a linear
isometry into `L²(μ)`. -/
noncomputable def normalizedMatrixCoeffLp (v : V) (hv : ‖v‖ = 1) : V →ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toLinearMap := ((√d : ℝ) : 𝕜) • h.matrixCoeffLp hπ v
  norm_map' w := by
    rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, h.norm_matrixCoeffLp hπ, hv,
      abs_of_nonneg (Real.sqrt_nonneg d)]
    field_simp [(Real.sqrt_pos.2 h.pos).ne']

/-- The normalized coefficient map is `√d` times the coefficient map. -/
@[simp]
theorem normalizedMatrixCoeffLp_apply (v : V) (hv : ‖v‖ = 1) (w : V) :
    h.normalizedMatrixCoeffLp hπ v hv w = ((√d : ℝ) : 𝕜) • h.matrixCoeffLp hπ v w :=
  (rfl)

/-- `h.normalizedMatrixCoeffLp hπ v hv w` is the class of `g ↦ √d ⟪π g v, w⟫`. -/
theorem coeFn_normalizedMatrixCoeffLp (v : V) (hv : ‖v‖ = 1) (w : V) :
    h.normalizedMatrixCoeffLp hπ v hv w =ᵐ[μ] fun g ↦ ((√d : ℝ) : 𝕜) * ⟪π g v, w⟫_𝕜 := by
  rw [normalizedMatrixCoeffLp_apply]
  filter_upwards [Lp.coeFn_smul ((√d : ℝ) : 𝕜) (h.matrixCoeffLp hπ v w),
    h.coeFn_matrixCoeffLp hπ v w] with g h₁ h₂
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
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (by
    rw [h.eLpNorm_inner_left hπ]
    exact ENNReal.ofReal_lt_top)

/-- The coefficient map in the first vector, `v ↦ ⟪w, π(·) v⟫`, the conjugate of the matrix
coefficient, as a linear map into `L²(μ)`. -/
noncomputable def matrixCoeffLpLeft (w : V) : V →ₗ[𝕜] Lp 𝕜 2 μ where
  toFun v := (h.memLp_inner_left hπ v w).toLp _
  map_add' v₁ v₂ := by
    simp only [map_add, inner_add_right]
    exact MemLp.toLp_add (h.memLp_inner_left hπ v₁ w) (h.memLp_inner_left hπ v₂ w)
  map_smul' c v := by
    simp only [map_smul, inner_smul_right, RingHom.id_apply]
    exact MemLp.toLp_const_smul c (h.memLp_inner_left hπ v w)

/-- `h.matrixCoeffLpLeft hπ w v` is `g ↦ ⟪w, π g v⟫` as an element of `L²(μ)`. -/
theorem matrixCoeffLpLeft_apply (w v : V) :
    h.matrixCoeffLpLeft hπ w v = (h.memLp_inner_left hπ v w).toLp _ :=
  (rfl)

/-- `h.matrixCoeffLpLeft hπ w v` is the class of `g ↦ ⟪w, π g v⟫`. -/
theorem coeFn_matrixCoeffLpLeft (w v : V) :
    h.matrixCoeffLpLeft hπ w v =ᵐ[μ] fun g ↦ ⟪w, π g v⟫_𝕜 :=
  MemLp.coeFn_toLp (h.memLp_inner_left hπ v w)

/-- The coefficient map in the first vector multiplies norms by `‖w‖ / √d`. -/
@[simp]
theorem norm_matrixCoeffLpLeft (w v : V) : ‖h.matrixCoeffLpLeft hπ w v‖ = ‖v‖ * ‖w‖ / √d := by
  rw [matrixCoeffLpLeft_apply, Lp.norm_toLp, h.eLpNorm_inner_left hπ,
    ENNReal.toReal_ofReal (by have := h.pos; positivity)]

/-- The `L²` inner product of two classes `⟪w₁, π(·) v₁⟫`, `⟪w₂, π(·) v₂⟫` is the integral of the
product of the conjugate of the first with the second. -/
theorem inner_matrixCoeffLpLeft_matrixCoeffLpLeft_eq_integral (w₁ w₂ v₁ v₂ : V) :
    ⟪h.matrixCoeffLpLeft hπ w₁ v₁, h.matrixCoeffLpLeft hπ w₂ v₂⟫_𝕜 =
      ∫ g, conj ⟪w₁, π g v₁⟫_𝕜 * ⟪w₂, π g v₂⟫_𝕜 ∂μ := by
  rw [matrixCoeffLpLeft_apply, L2.toLp_inner_of_ae_eq _ (h.coeFn_matrixCoeffLpLeft hπ w₂ v₂)]
  simp only [RCLike.inner_apply']

/-- **Schur orthogonality in the first vectors**, `L²` form:
`⟪⟪w, π(·) v₁⟫, ⟪w, π(·) v₂⟫⟫ = (‖w‖² / d) ⟪v₁, v₂⟫`. -/
theorem inner_matrixCoeffLpLeft_matrixCoeffLpLeft (w v₁ v₂ : V) :
    ⟪h.matrixCoeffLpLeft hπ w v₁, h.matrixCoeffLpLeft hπ w v₂⟫_𝕜 =
      ((‖w‖ ^ 2 / d : ℝ) : 𝕜) * ⟪v₁, v₂⟫_𝕜 := by
  rw [LinearMap.inner_map_map_of_norm_map_eq_mul (h.matrixCoeffLpLeft hπ w) (c := ‖w‖ / √d)
    (fun v ↦ by rw [h.norm_matrixCoeffLpLeft hπ]; ring), div_pow, Real.sq_sqrt h.pos.le]

/-- **Schur orthogonality in the first vectors**:
`∫ conj ⟪π(g) v₁, w⟫ ⟪π(g) v₂, w⟫ dμ = ⟪v₂, v₁⟫ ‖w‖² / d`. -/
theorem integral_conj_inner_mul_inner_left (v₁ v₂ w : V) :
    ∫ g, conj ⟪π g v₁, w⟫_𝕜 * ⟪π g v₂, w⟫_𝕜 ∂μ = ((‖w‖ ^ 2 / d : ℝ) : 𝕜) * ⟪v₂, v₁⟫_𝕜 := by
  rw [← h.inner_matrixCoeffLpLeft_matrixCoeffLpLeft hπ,
    h.inner_matrixCoeffLpLeft_matrixCoeffLpLeft_eq_integral hπ]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [inner_conj_symm]
  ring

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
theorem inner_matrixCoeffLp_matrixCoeffLp (v₁ v₂ w₁ w₂ : V) :
    ⟪h.matrixCoeffLp hπ v₁ w₁, h.matrixCoeffLp hπ v₂ w₂⟫_ℂ = ⟪v₂, v₁⟫_ℂ * ⟪w₁, w₂⟫_ℂ / d := by
  have hdiag (w : V) :
      ⟪h.matrixCoeffLp hπ v₁ w, h.matrixCoeffLp hπ v₂ w⟫_ℂ = ⟪v₂, v₁⟫_ℂ * ⟪w, w⟫_ℂ / d := by
    rw [h.inner_matrixCoeffLp_matrixCoeffLp_eq_integral hπ,
      h.integral_conj_inner_mul_inner_left hπ, inner_self_eq_norm_sq_to_K]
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
    ((⟪h.matrixCoeffLp hπ v₁ w₁, h.matrixCoeffLp hπ v₂ w₂⟫_ℂ -
        ⟪h.matrixCoeffLp hπ v₁ w₂, h.matrixCoeffLp hπ v₂ w₁⟫_ℂ) -
      (⟪v₂, v₁⟫_ℂ * ⟪w₁, w₂⟫_ℂ / d - ⟪v₂, v₁⟫_ℂ * ⟪w₂, w₁⟫_ℂ / d)) / 2 * Complex.I_sq

/-- **Schur orthogonality** over `ℂ`:
`∫ conj ⟪π(g) v₁, w₁⟫ ⟪π(g) v₂, w₂⟫ dμ = ⟪v₂, v₁⟫ ⟪w₁, w₂⟫ / d`. -/
theorem integral_conj_inner_mul_inner (v₁ v₂ w₁ w₂ : V) :
    ∫ g, conj ⟪π g v₁, w₁⟫_ℂ * ⟪π g v₂, w₂⟫_ℂ ∂μ = ⟪v₂, v₁⟫_ℂ * ⟪w₁, w₂⟫_ℂ / d := by
  rw [← h.inner_matrixCoeffLp_matrixCoeffLp_eq_integral hπ, h.inner_matrixCoeffLp_matrixCoeffLp hπ]

end HasFormalDegree

end Complex

end ContRepresentation
