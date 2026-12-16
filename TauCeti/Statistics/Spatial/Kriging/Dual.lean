/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Statistics.Spatial.Kriging.Universal
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Dual kriging and minimal-norm interpolation

The kriging weights `w` at a point `x₀` solve the bordered system `𝐊w + 𝐅μ = 𝐤`, `𝐅ᵀw = f(x₀)`,
whose right side depends on `x₀`. Since the bordered matrix is symmetric, the prediction `wᵀz`
from the data `z` can be computed from the solution `(b, c)` of the *dual* system `𝐊b + 𝐅c = z`,
`𝐅ᵀb = 0`, which does not depend on `x₀`:
`wᵀz = ∑ᵢ bᵢ K(xᵢ, x₀) + f(x₀) ⬝ c`. As a function of `x₀` this is an interpolant of the data.

Without regressors (`p = 0`), and for the kernel `K` of a reproducing kernel Hilbert space, the
dual form `∑ᵢ (𝐊⁻¹z)ᵢ K(xᵢ, ·)` is the interpolant of least norm. It is also the simple kriging
prediction for a centred field with covariance `K`.

Only the symmetry of `K` is used for dual kriging, not its positive semidefiniteness, so that the
statements apply to radial basis function interpolation with a conditionally definite kernel.

## Main results

* `TauCeti.dotProduct_eq_of_krigingSystem`: the duality `wᵀz = bᵀk + f₀ᵀc` between solutions of
  the two systems, for any symmetric matrix `𝐊`, nonsingular or not.
* `TauCeti.dualKriging`: for a nonsingular bordered matrix, the solution of the dual system
  satisfies `𝐅ᵀb = 0`, its function interpolates the data, and it gives the kriging prediction at
  every point.
* `TauCeti.IsBLUP.dotProduct_eq_dualKriging`: the best linear unbiased prediction in the dual
  form.
* `TauCeti.dualKriging_isMinOn_norm`: in a reproducing kernel Hilbert space, `∑ᵢ (𝐊⁻¹z)ᵢ K(xᵢ, ·)`
  interpolates the data and is the unique interpolant of least norm.
* `TauCeti.IsBestAffinePredictor.add_dotProduct_eq_sum_kerFun`: for a centred field whose
  covariance is the kernel of the space, the simple kriging prediction is the value of this
  interpolant.

## References

* J.-P. Chilès, P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, §3.4.9, (3.44)–(3.49), pp. 186–187.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

/-- **Duality of the kriging systems.** Let `𝐊` be a symmetric matrix, let `(w, μ)` solve the
kriging system `𝐊w + 𝐅μ = k`, `𝐅ᵀw = f₀`, and let `(b, c)` solve the dual system `𝐊b + 𝐅c = z`,
`𝐅ᵀb = 0`. Then the prediction `wᵀz` equals `bᵀk + f₀ᵀc`. No nonsingularity is assumed. -/
theorem dotProduct_eq_of_krigingSystem {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    {K : Matrix ι ι R} (hK : K.IsSymm) {F : Matrix ι κ R} {w b k z : ι → R} {μ c f₀ : κ → R}
    (hw : K *ᵥ w + F *ᵥ μ = k) (hFw : Fᵀ *ᵥ w = f₀) (hb : K *ᵥ b + F *ᵥ c = z)
    (hFb : Fᵀ *ᵥ b = 0) : w ⬝ᵥ z = b ⬝ᵥ k + f₀ ⬝ᵥ c := by
  have hF (v : ι → R) (u : κ → R) : v ⬝ᵥ F *ᵥ u = (Fᵀ *ᵥ v) ⬝ᵥ u := by
    rw [dotProduct_mulVec, mulVec_transpose]
  rw [← hw, ← hb, dotProduct_add, dotProduct_add, hF, hF, hFw, hFb, zero_dotProduct, add_zero,
    hK.dotProduct_mulVec_comm]

section Universal

variable {T ι : Type*} [Fintype ι] {p : ℕ}

/-- **Dual kriging**: for a kernel `K`, symmetric at the sites, with nonsingular bordered matrix,
let `(b, c)` solve `[[𝐊, 𝐅], [𝐅ᵀ, 0]] (b, c) = (z, 0)`. Then `𝐅ᵀ b = 0`, the function
`z*(t) = ∑ bᵢ K(xᵢ, t) + f(t) ⬝ c` interpolates the data, and at every `x₀` the kriging
prediction `∑ wᵢ zᵢ` from the solution `(w, μ)` of the kriging system equals `z*(x₀)`. -/
theorem dualKriging [DecidableEq ι] (K : T → T → ℝ) (f : T → Fin p → ℝ) (y : ι → T)
    (hK : ∀ i j, K (y i) (y j) = K (y j) (y i)) (z : ι → ℝ) :
    let F := designMatrix f y
    let B := Matrix.fromBlocks (Matrix.of fun i j ↦ K (y i) (y j)) F Fᵀ 0
    let bc := B⁻¹ *ᵥ Sum.elim z 0
    let b : ι → ℝ := fun i ↦ bc (Sum.inl i)
    let c : Fin p → ℝ := fun l ↦ bc (Sum.inr l)
    B.det ≠ 0 →
      Fᵀ *ᵥ b = 0 ∧ (∀ i, ∑ j, b j * K (y j) (y i) + f (y i) ⬝ᵥ c = z i) ∧
      ∀ y₀ : T, ∑ i, (B⁻¹ *ᵥ Sum.elim (fun j ↦ K (y j) y₀) (f y₀)) (Sum.inl i) * z i =
        ∑ i, b i * K (y i) y₀ + f y₀ ⬝ᵥ c := by
  intro F B bc b c hB
  -- the two block equations solved by `B⁻¹ (u, v)`
  have hsol (u : ι → ℝ) (v : Fin p → ℝ) :
      (Matrix.of fun i j ↦ K (y i) (y j)) *ᵥ (fun i ↦ (B⁻¹ *ᵥ Sum.elim u v) (Sum.inl i)) +
          F *ᵥ (fun l ↦ (B⁻¹ *ᵥ Sum.elim u v) (Sum.inr l)) = u ∧
        Fᵀ *ᵥ (fun i ↦ (B⁻¹ *ᵥ Sum.elim u v) (Sum.inl i)) = v := by
    have h : B *ᵥ (B⁻¹ *ᵥ Sum.elim u v) = Sum.elim u v := by
      rw [mulVec_mulVec, mul_nonsing_inv B hB.isUnit, one_mulVec]
    rw [fromBlocks_mulVec, zero_mulVec, add_zero] at h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun l ↦ congrFun h (Sum.inr l)⟩
  obtain ⟨hb, hFb⟩ := hsol z 0
  refine ⟨hFb, fun i ↦ ?_, fun y₀ ↦ ?_⟩
  · refine Eq.trans ?_ (congrFun hb i)
    simp only [Pi.add_apply, mulVec, dotProduct, of_apply, F, designMatrix_apply, hK i, mul_comm,
      b, c, bc]
  · obtain ⟨hw, hFw⟩ := hsol (fun j ↦ K (y j) y₀) (f y₀)
    exact dotProduct_eq_of_krigingSystem (IsSymm.ext fun i j ↦ hK j i) hw hFw hb hFb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [NeZero P]
  {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} {x : ι → T} {x₀ : T}

/-- **Universal kriging in the dual form**: if `(b, c)` solves the dual system `𝐊b + 𝐅c = z`,
`𝐅ᵀb = 0` for the covariance matrix `𝐊` of the residual field at the sites, then the best linear
unbiased prediction at `x₀` from the data `z` is `∑ bᵢ Cov(ε(xᵢ), ε(x₀)) + f(x₀) ⬝ c`. The
coefficients `b` and `c` do not depend on `x₀`. -/
theorem IsBLUP.dotProduct_eq_dualKriging (hε : IsSecondOrderField ε P) (hc : ∀ t, P[ε t] = 0)
    {w : ι → ℝ} (hw : IsBLUP P ε f x x₀ w) {z b : ι → ℝ} {c : Fin p → ℝ}
    (hb : obsCov P ε x *ᵥ b + designMatrix f x *ᵥ c = z) (hFb : (designMatrix f x)ᵀ *ᵥ b = 0) :
    w ⬝ᵥ z = b ⬝ᵥ crossCov P ε x x₀ + f x₀ ⬝ᵥ c := by
  obtain ⟨μ, hKw, hFw⟩ := (isBLUP_iff x x₀ hε hc w).1 hw
  exact dotProduct_eq_of_krigingSystem (obsCov_transpose P ε x) hKw hFw hb hFb

end Universal

section RKHS

variable {T ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Minimum-norm interpolation**: in a reproducing kernel Hilbert space `H` of scalar functions
on `T` whose kernel matrix `𝐊` at the sites is nonsingular, `g = ∑ (𝐊⁻¹z)ᵢ k_{xᵢ}` interpolates the
data `z` and is the unique interpolant of least norm; its value at `t` is the dual kriging form
`∑ (𝐊⁻¹z)ᵢ K(xᵢ, t)`. The kernel matrix is positive semidefinite, so it is nonsingular exactly when
it is positive definite. -/
theorem dualKriging_isMinOn_norm {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H T 𝕜] (y : ι → T)
    (hK : IsUnit (Matrix.of fun i j ↦ (RKHS.kerFun H (y j) 1 : H) (y i)).det) (z : ι → 𝕜) :
    let Kx : Matrix ι ι 𝕜 := Matrix.of fun i j ↦ (RKHS.kerFun H (y j) 1 : H) (y i)
    let g : H := ∑ i, (Kx⁻¹ *ᵥ z) i • RKHS.kerFun H (y i) 1
    (∀ i, g (y i) = z i) ∧
      (∀ t, g t = ∑ i, (Kx⁻¹ *ᵥ z) i * (RKHS.kerFun H (y i) 1 : H) t) ∧
      ∀ h : H, (∀ i, h (y i) = z i) → ‖g‖ ≤ ‖h‖ ∧ (‖h‖ = ‖g‖ → h = g) := by
  intro Kx g
  have hg (t : T) : g t = ∑ i, (Kx⁻¹ *ᵥ z) i * (RKHS.kerFun H (y i) 1 : H) t := by
    rw [← RKHS.eval_apply, map_sum]
    simp only [map_smul, RKHS.eval_apply, smul_eq_mul]
  have hgz (i : ι) : g (y i) = z i := by
    have h : Kx *ᵥ (Kx⁻¹ *ᵥ z) = z := by rw [mulVec_mulVec, mul_nonsing_inv Kx hK, one_mulVec]
    rw [hg, ← congrFun h i]
    simp only [mulVec, dotProduct, Kx, of_apply, mul_comm]
  -- `g` as a combination of kernel vectors `K_{xᵢ} bᵢ`
  have hgb : g = ∑ i, RKHS.kerFun H (y i) ((Kx⁻¹ *ᵥ z) i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  refine ⟨hgz, hg, fun h hh ↦ ?_⟩
  have hb (i : ι) : h (y i) = (∑ j, RKHS.kerFun H (y j) ((Kx⁻¹ *ᵥ z) j)) (y i) := by
    rw [← hgb, hh, hgz]
  rw [hgb]
  exact ⟨RKHS.norm_sum_kerFun_le hb, fun hn ↦ RKHS.eq_sum_kerFun_of_norm_le hb hn.le⟩

/-- **Simple kriging is minimal-norm interpolation**: for a centred second-order field whose
covariance function is the kernel of a reproducing kernel Hilbert space `H`, with nonsingular
covariance matrix `𝐊` at the sites, the best affine prediction at `x₀` from the data `z` is the
value at `x₀` of the interpolant `∑ (𝐊⁻¹z)ᵢ k_{xᵢ}` of least norm in `H`. -/
theorem IsBestAffinePredictor.add_dotProduct_eq_sum_kerFun {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : T → Ω → ℝ} (hZ : IsSecondOrderField Z P)
    (hc : ∀ t, P[Z t] = 0) (hcov : ∀ s t, cov[Z s, Z t; P] = (RKHS.kerFun H t 1 : H) s)
    {x : ι → T} {x₀ : T} (hK : IsUnit (obsCov P Z x).det) {c : ℝ} {w : ι → ℝ}
    (hw : IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c w) (z : ι → ℝ) :
    c + w ⬝ᵥ z = (∑ i, ((obsCov P Z x)⁻¹ *ᵥ z) i • RKHS.kerFun H (x i) 1 : H) x₀ := by
  obtain ⟨hKw, hcw⟩ := (isBestAffinePredictor_iff x x₀ hZ c w).1 hw
  have hc0 : c = 0 := by simp [hcw, hc, dotProduct]
  have hz : obsCov P Z x *ᵥ ((obsCov P Z x)⁻¹ *ᵥ z) = z := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
  have hdual : w ⬝ᵥ z = ((obsCov P Z x)⁻¹ *ᵥ z) ⬝ᵥ crossCov P Z x x₀ := by
    rw [← hKw, IsSymm.dotProduct_mulVec_comm (obsCov_transpose P Z x), hz]
  rw [hc0, zero_add, hdual, ← RKHS.eval_apply, map_sum]
  simp only [dotProduct, crossCov_apply, covariance_comm (Z (x _)), hcov, map_smul,
    RKHS.eval_apply, smul_eq_mul]

end RKHS

end TauCeti
