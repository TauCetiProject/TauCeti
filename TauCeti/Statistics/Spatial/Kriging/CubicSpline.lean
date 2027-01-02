/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.Cubic.Basic
public import TauCeti.Statistics.Spatial.Kriging.Universal
import TauCeti.Analysis.Matrix.PosSemidef.EqualityConstrained
import TauCeti.Analysis.Spline.Cubic.AbsCube
import TauCeti.Analysis.Spline.Cubic.Existence
import TauCeti.NumericalAnalysis.KernelInterpolation.Multiquadric
import TauCeti.Statistics.Spatial.Kriging.Dual

/-!
# Dual kriging with the cubic kernel is natural cubic spline interpolation

On the line, let `K(s, t) = |s - t|³` and let the drift be linear, `f(t) = (1, t)`. For at least
two sites `yᵢ`, pairwise distinct, the bordered matrix `[[𝐊, 𝐅], [𝐅ᵀ, 0]]` of dual kriging is
nonsingular. The matrix `𝐊` is not positive semidefinite, but its quadratic form is positive on the
nonzero vectors `b` with `𝐅ᵀb = 0`. For increasing sites the dual kriging interpolant
`g(t) = ∑ᵢ bᵢ |yᵢ - t|³ + c₀ + c₁ t` of the data is the natural cubic spline.

The side condition `𝐅ᵀb = 0` says `∑ bᵢ = 0` and `∑ bᵢ yᵢ = 0`. It removes the cubic and the
quadratic term of `g` to the left and to the right of all the sites, so that `g` is affine there.

## Main results

* `TauCeti.transpose_designMatrix_affine_mulVec_eq_zero_iff`: `𝐅ᵀb = 0` is the pair of side
  conditions `∑ bᵢ = 0`, `∑ bᵢ yᵢ = 0`.
* `TauCeti.det_borderedMatrix_cube_ne_zero`: for at least two sites, pairwise distinct, the
  bordered matrix is nonsingular.
* `TauCeti.dualKriging_cube`: for such sites, the solution of the dual system satisfies the side
  conditions, and `g` interpolates the data.
* `TauCeti.dualKriging_cube_isNaturalCubicSpline`: for at least two strictly increasing sites, the
  interpolant is `C²`, cubic between consecutive sites and affine outside the hull of the sites.
* `TauCeti.isCubicSpline_dualKriging_cube`: the interpolant is a cubic spline with the natural end
  condition, and on the hull of the sites it is the only one that interpolates the data.

## References

* J.-P. Chilès, P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, §3.4.9, pp. 186–187 (dual kriging and radial basis functions).
* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer Series in Statistics,
  Springer, 2010, p. 45 (a cubic spline from simple kriging with a compactly supported cubic
  covariance).
-/

public section

open Matrix Polynomial Set

namespace TauCeti

/-! ### The bordered matrix -/

section Bordered

variable {ι : Type*} [Fintype ι]

/-- For the linear drift `(1, t)`, the side condition `𝐅ᵀb = 0` says `∑ bᵢ = 0` and
`∑ bᵢ yᵢ = 0`. -/
theorem transpose_designMatrix_affine_mulVec_eq_zero_iff {b y : ι → ℝ} :
    (designMatrix (fun t : ℝ ↦ ![1, t]) y)ᵀ *ᵥ b = 0 ↔ ∑ i, b i = 0 ∧ ∑ i, b i * y i = 0 := by
  simp [funext_iff, Fin.forall_fin_two, mulVec, dotProduct, mul_comm]

/-- The linear drift with coefficients `c` is `c₀ + c₁ t`. -/
private theorem affine_dotProduct (t : ℝ) (c : Fin 2 → ℝ) : ![1, t] ⬝ᵥ c = c 0 + c 1 * t := by
  rw [vec2_dotProduct, cons_val_zero, cons_val_one, cons_val_zero, one_mul, mul_comm t]

omit [Fintype ι] in
/-- An affine function `c₀ + c₁ t` that vanishes at two distinct sites is `0`. -/
private theorem mulVec_designMatrix_affine_injective [Nontrivial ι] {y : ι → ℝ}
    (hy : Function.Injective y) :
    Function.Injective (designMatrix (fun t : ℝ ↦ ![1, t]) y).mulVec := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  rw [← coe_mulVecLin, injective_iff_map_eq_zero]
  intro c hc
  rw [mulVecLin_apply, designMatrix_mulVec] at hc
  have hi := congrFun hc i
  have hj := congrFun hc j
  simp only [affine_dotProduct, Pi.zero_apply] at hi hj
  have hc₁ : c 1 = 0 := by
    have : c 1 * (y i - y j) = 0 := by linear_combination hi - hj
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (hy.ne hij))
  have hc₀ : c 0 = 0 := by simpa [hc₁] using hi
  exact funext (Fin.forall_fin_two.2 ⟨hc₀, hc₁⟩)

/-- **Nonsingularity for the cubic kernel**: for the kernel `|s - t|³` with linear drift `(1, t)`
and at least two sites on the line, pairwise distinct, the bordered matrix of dual kriging is
nonsingular. -/
theorem det_borderedMatrix_cube_ne_zero [DecidableEq ι] [Nontrivial ι] {y : ι → ℝ}
    (hy : Function.Injective y) :
    (fromBlocks (Matrix.of fun i j ↦ |y i - y j| ^ 3) (designMatrix (fun t : ℝ ↦ ![1, t]) y)
      (designMatrix (fun t : ℝ ↦ ![1, t]) y)ᵀ 0).det ≠ 0 := by
  refine mem_nonZeroDivisors_iff_ne_zero.1 <| det_borderedMatrix_mem_nonZeroDivisors _
    (mulVec_designMatrix_affine_injective hy) fun b hFb hb ↦ ?_
  obtain ⟨h0, h1⟩ := transpose_designMatrix_affine_mulVec_eq_zero_iff.1 hFb
  by_contra hb0
  refine (sum_sum_mul_abs_sub_pow_three_mul_pos hy hb0 h0 h1).ne' (Eq.trans ?_ hb)
  simp only [dotProduct, mulVec, of_apply, Finset.mul_sum, mul_assoc]

/-! ### The interpolant -/

/-- **Dual kriging with the cubic kernel**: for the kernel `|s - t|³` with linear drift `(1, t)` and
at least two sites on the line, pairwise distinct, the bordered matrix is nonsingular. The solution
`(b, c)` of the dual system satisfies `∑ bᵢ = 0` and `∑ bᵢ yᵢ = 0`, and
`∑ᵢ bᵢ |yᵢ - t|³ + c₀ + c₁ t` interpolates the data. -/
theorem dualKriging_cube [DecidableEq ι] [Nontrivial ι] {y : ι → ℝ} (hy : Function.Injective y)
    (z : ι → ℝ) :
    let F := designMatrix (fun t : ℝ ↦ ![1, t]) y
    let B := Matrix.fromBlocks (Matrix.of fun i j ↦ |y i - y j| ^ 3) F Fᵀ 0
    let bc := B⁻¹ *ᵥ Sum.elim z 0
    B.det ≠ 0 ∧ ∑ i, bc (Sum.inl i) = 0 ∧ ∑ i, bc (Sum.inl i) * y i = 0 ∧
      ∀ i, ∑ j, bc (Sum.inl j) * |y j - y i| ^ 3 + bc (Sum.inr 0) + bc (Sum.inr 1) * y i = z i := by
  intro F B bc
  have hB : B.det ≠ 0 := det_borderedMatrix_cube_ne_zero hy
  obtain ⟨hFb, hz, _⟩ := dualKriging (fun s t : ℝ ↦ |s - t| ^ 3) (fun t ↦ ![1, t]) y
    (fun i j ↦ by rw [abs_sub_comm]) z hB
  obtain ⟨h0, h1⟩ := transpose_designMatrix_affine_mulVec_eq_zero_iff.1 hFb
  exact ⟨hB, h0, h1, fun i ↦ by rw [← hz i, affine_dotProduct, add_assoc]⟩

/-- **The cubic spline**: on the line, the kernel `|s - t|³` with linear drift `(1, t)` and
`n + 2` increasing sites has a nonsingular bordered matrix, and the dual kriging interpolant is
the natural cubic spline through the data: `C²`, cubic between consecutive sites, and affine to the
left of the first and to the right of the last. -/
theorem dualKriging_cube_isNaturalCubicSpline (n : ℕ) (y : Fin (n + 2) → ℝ) (hy : StrictMono y)
    (z : Fin (n + 2) → ℝ) :
    let F := designMatrix (fun t : ℝ ↦ ![1, t]) y
    let B := Matrix.fromBlocks (Matrix.of fun i j ↦ |y i - y j| ^ 3) F Fᵀ 0
    let bc := B⁻¹ *ᵥ Sum.elim z 0
    let g : ℝ → ℝ := fun t ↦ ∑ i, bc (Sum.inl i) * |y i - t| ^ 3 + bc (Sum.inr 0) +
      bc (Sum.inr 1) * t
    B.det ≠ 0 ∧ (∀ i, g (y i) = z i) ∧ ContDiff ℝ 2 g ∧
      (∀ k : Fin (n + 1), ∃ q : Polynomial ℝ, q.natDegree ≤ 3 ∧
        EqOn g (fun t ↦ q.eval t) (Icc (y k.castSucc) (y k.succ))) ∧
      (∃ a b : ℝ, EqOn g (fun t ↦ a + b * t) (Iic (y 0))) ∧
      ∃ a b : ℝ, EqOn g (fun t ↦ a + b * t) (Ici (y (Fin.last (n + 1)))) := by
  intro F B bc g
  obtain ⟨hB, h0, h1, hz⟩ := dualKriging_cube hy.injective z
  exact ⟨hB, hz, contDiff_sum_mul_abs_sub_pow_three _ y _ _,
    (isCubicSpline_sum_mul_abs_sub_pow_three hy.monotone _ _ _).exists_eq_eval,
    ⟨_, _, eqOn_Iic_sum_mul_abs_sub_pow_three hy.monotone h0 h1 _ _⟩,
    ⟨_, _, eqOn_Ici_sum_mul_abs_sub_pow_three hy.monotone h0 h1 _ _⟩⟩

/-- **Dual kriging is natural spline interpolation**: for the cubic kernel with linear drift and
`n + 2` increasing sites, the dual kriging interpolant is a cubic spline with the natural end
condition, and it agrees on the hull of the sites with every cubic spline that interpolates the
data and satisfies the natural end condition. -/
theorem isCubicSpline_dualKriging_cube (n : ℕ) (y : Fin (n + 2) → ℝ) (hy : StrictMono y)
    (z : Fin (n + 2) → ℝ) :
    let F := designMatrix (fun t : ℝ ↦ ![1, t]) y
    let B := Matrix.fromBlocks (Matrix.of fun i j ↦ |y i - y j| ^ 3) F Fᵀ 0
    let bc := B⁻¹ *ᵥ Sum.elim z 0
    let g : ℝ → ℝ := fun t ↦ ∑ i, bc (Sum.inl i) * |y i - t| ^ 3 + bc (Sum.inr 0) +
      bc (Sum.inr 1) * t
    IsCubicSpline y g ∧ EndCondition.natural.Holds (y 0) (y (Fin.last (n + 1))) g ∧
      ∀ s, IsCubicSpline y s → (∀ i, s (y i) = z i) →
        EndCondition.natural.Holds (y 0) (y (Fin.last (n + 1))) s →
        EqOn s g (Icc (y 0) (y (Fin.last (n + 1)))) := by
  intro F B bc g
  obtain ⟨_, h0, h1, hz⟩ := dualKriging_cube hy.injective z
  have hg : IsCubicSpline y g := isCubicSpline_sum_mul_abs_sub_pow_three hy.monotone _ _ _
  have hnat : EndCondition.natural.Holds (y 0) (y (Fin.last (n + 1))) g :=
    holds_natural_sum_mul_abs_sub_pow_three hy.monotone h0 h1 _ _
  exact ⟨hg, hnat, fun s hs hsz hsn ↦
    hs.eqOn_of_holds hy hg (fun i ↦ (hsz i).trans (hz i).symm) .natural hsn hnat⟩

end Bordered

end TauCeti
