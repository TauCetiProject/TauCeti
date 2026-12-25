/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Weak.Isometry
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.ContinuousMap.PiLp
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Weak `Lᵖ` norms of finite families in `C(K, 𝕜)`

On a compact space `K`, point evaluation `ContinuousMap.evalCLM 𝕜 x` is a continuous linear
functional of operator norm at most `1` (`ContinuousMap.norm_evalCLM_le_one`). Evaluating
the weak `Lᵖ` norm of a finite family `f : ι → C(K, 𝕜)` against point evaluations shows that the
pointwise `ℓᵖ` norm `x ↦ ‖WithLp.toLp p (fun i ↦ f i x)‖` — bundled as the uniform norm of
`ContinuousMap.piLp p f : C(K, PiLp p fun _ ↦ 𝕜)` — is bounded above by
`TauCeti.weakLpNorm p f`. Over an `RCLike` scalar field, Hahn–Banach duality on `PiLp p` gives the
reverse inequality, so `TauCeti.weakLpNorm p f` equals the supremum over `x : K` of the pointwise
`ℓᵖ` norms. At `p = 2`, a family of weak `L²` norm at most `1` therefore has square function
`∑ i, ‖f i x‖ ^ 2 ≤ 1` everywhere on `K`.

For a space represented by a linear isometric embedding into `C(K, 𝕜)`, the same
formula computes the weak norm in the original space. When `K` is nonempty, some
point attains this weak norm. These formulas turn weak-norm tests for operators
on subspaces of `C(K, 𝕜)` into pointwise scalar tests.

## Main declarations

* `ContinuousMap.norm_toLp_apply_le_weakLpNorm`: pointwise `ℓᵖ` bound by `TauCeti.weakLpNorm`.
* `ContinuousMap.norm_piLp_le_weakLpNorm`: uniform-norm bound
  `‖ContinuousMap.piLp p f‖ ≤ TauCeti.weakLpNorm p f`.
* `ContinuousMap.sum_norm_apply_sq_le_weakLpNorm_two`: pointwise square-function bound at `p = 2`.
* `ContinuousMap.weakLpNorm_eq_norm_piLp`: over `RCLike` scalars, `TauCeti.weakLpNorm p f` equals
  `‖ContinuousMap.piLp p f‖`.
* `LinearIsometry.weakLpNorm_eq_iSup_norm_toLp`: the evaluation formula for any isometric
  representation in `C(K, 𝕜)`.
* `LinearIsometry.exists_norm_toLp_apply_eq_weakLpNorm`: attainment on nonempty `K`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.2, pp. 74–75.
-/

public section

noncomputable section

open scoped ENNReal

namespace ContinuousMap

section NontriviallyNormedField

variable {K 𝕜 ι : Type*} [TopologicalSpace K] [CompactSpace K] [NontriviallyNormedField 𝕜]
  [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- At every point `x : K`, the `ℓᵖ` norm of `(f i x)ᵢ` is bounded by the weak `Lᵖ` norm of `f`. -/
theorem norm_toLp_apply_le_weakLpNorm (f : ι → C(K, 𝕜)) (x : K) :
    ‖WithLp.toLp p fun i ↦ f i x‖ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p f := by
  calc
    ‖WithLp.toLp p fun i ↦ f i x‖ =
        ‖WithLp.toLp p fun i ↦ evalCLM 𝕜 x (f i)‖ := by simp only [evalCLM_apply]
    _ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p f * ‖evalCLM 𝕜 (M := 𝕜) x‖ :=
        TauCeti.norm_eval_le_weakLpNorm p f (evalCLM 𝕜 x)
    _ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p f * 1 :=
        mul_le_mul_of_nonneg_left (norm_evalCLM_le_one x) (apply_nonneg _ _)
    _ = TauCeti.weakLpNorm (𝕜 := 𝕜) p f := mul_one _

/-- The uniform norm of `ContinuousMap.piLp p f` is bounded by `TauCeti.weakLpNorm p f`. -/
theorem norm_piLp_le_weakLpNorm (f : ι → C(K, 𝕜)) :
    ‖piLp p f‖ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p f :=
  (ContinuousMap.norm_le _ (apply_nonneg _ _)).2 fun x ↦ by
    simpa only [piLp_apply] using norm_toLp_apply_le_weakLpNorm p f x

/-- For finite `p`, the pointwise `p`-th power sum `∑ i, ‖f i x‖ ^ p.toReal` is at most
`TauCeti.weakLpNorm p f ^ p.toReal`. -/
theorem sum_norm_apply_rpow_le_weakLpNorm (hp : p ≠ ∞) (f : ι → C(K, 𝕜)) (x : K) :
    ∑ i, ‖f i x‖ ^ p.toReal ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p f ^ p.toReal := by
  have hw : 0 ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p f := apply_nonneg _ _
  calc
    ∑ i, ‖f i x‖ ^ p.toReal = ∑ i, ‖evalCLM 𝕜 x (f i)‖ ^ p.toReal := by simp only [evalCLM_apply]
    _ ≤ (TauCeti.weakLpNorm (𝕜 := 𝕜) p f * ‖evalCLM 𝕜 (M := 𝕜) x‖) ^ p.toReal :=
        TauCeti.sum_norm_eval_rpow_le_weakLpNorm p hp f (evalCLM 𝕜 x)
    _ ≤ (TauCeti.weakLpNorm (𝕜 := 𝕜) p f * 1) ^ p.toReal :=
        Real.rpow_le_rpow (mul_nonneg hw (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_evalCLM_le_one (𝕜 := 𝕜) (E := 𝕜) x) hw)
          ENNReal.toReal_nonneg
    _ = TauCeti.weakLpNorm (𝕜 := 𝕜) p f ^ p.toReal := by rw [mul_one]

/-- At `p = 2`, the pointwise square function `∑ i, ‖f i x‖ ^ 2` is bounded by the square of the
weak `L²` norm of `f`. -/
theorem sum_norm_apply_sq_le_weakLpNorm_two (f : ι → C(K, 𝕜)) (x : K) :
    ∑ i, ‖f i x‖ ^ 2 ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 2 f ^ 2 := by
  simpa using sum_norm_apply_rpow_le_weakLpNorm (p := 2) ENNReal.ofNat_ne_top f x

/-- If `f : ι → C(K, 𝕜)` has weak `L²` norm at most `1`, then `∑ i, ‖f i x‖ ^ 2 ≤ 1` at every
point `x : K`. -/
theorem sum_norm_apply_sq_le_one_of_weakLpNorm_two_le_one {f : ι → C(K, 𝕜)}
    (hf : TauCeti.weakLpNorm (𝕜 := 𝕜) 2 f ≤ 1) (x : K) :
    ∑ i, ‖f i x‖ ^ 2 ≤ 1 := by
  have hw : 0 ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 2 f := apply_nonneg _ _
  exact (sum_norm_apply_sq_le_weakLpNorm_two f x).trans (by nlinarith)

end NontriviallyNormedField

section RCLike

variable {K 𝕜 ι : Type*} [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜]
  [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Over an `RCLike` field, the weak `Lᵖ` norm of a finite family in `C(K, 𝕜)` equals the uniform
norm of `ContinuousMap.piLp p f`. -/
theorem weakLpNorm_eq_norm_piLp (f : ι → C(K, 𝕜)) :
    TauCeti.weakLpNorm (𝕜 := 𝕜) p f = ‖piLp p f‖ := by
  classical
  refine le_antisymm ?_ (norm_piLp_le_weakLpNorm p f)
  refine (TauCeti.weakLpNorm_le_iff p f (norm_nonneg _)).2 fun φ ↦ ?_
  refine NormedSpace.norm_le_dual_bound 𝕜 _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun ψ ↦ ?_
  have hexp (a : ι → 𝕜) : WithLp.toLp p a = ∑ i, a i • PiLp.single p i (1 : 𝕜) := by
    ext j
    simp [Pi.single_apply]
  let g : C(K, 𝕜) := ∑ i, ψ (PiLp.single p i (1 : 𝕜)) • f i
  have hφg : ψ (WithLp.toLp p fun i ↦ φ (f i)) = φ g := by
    rw [hexp, map_sum]
    simp only [g, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hg : ‖g‖ ≤ ‖ψ‖ * ‖piLp p f‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun x ↦ ?_
    have hgx : g x = ψ (piLp p f x) := by
      rw [piLp_apply, hexp, map_sum]
      simp only [g, sum_apply, smul_apply, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hgx]
    exact (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((piLp p f).norm_coe_le_norm x)
      (norm_nonneg _))
  rw [hφg]
  calc
    ‖φ g‖ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
    _ ≤ ‖φ‖ * (‖ψ‖ * ‖piLp p f‖) := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    _ = ‖piLp p f‖ * ‖φ‖ * ‖ψ‖ := by ring

end RCLike

end ContinuousMap

namespace LinearIsometry

variable {K 𝕜 E ι : Type*} [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]

/-- In an isometric representation inside `C(K, 𝕜)`, a finite family's weak `Lᵖ` norm
is the uniform norm of its pointwise `ℓᵖ` norms. No completeness or closedness of the
represented space is required. -/
theorem weakLpNorm_eq_norm_piLp (f : E →ₗᵢ[𝕜] C(K, 𝕜))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → E) :
    TauCeti.weakLpNorm (𝕜 := 𝕜) p x = ‖ContinuousMap.piLp p (f ∘ x)‖ := by
  rw [← f.weakLpNorm_comp p x, ContinuousMap.weakLpNorm_eq_norm_piLp]

/-- Point evaluations compute the weak `Lᵖ` norm on any space embedded isometrically
into `C(K, 𝕜)`. This includes the exponent `∞` and empty index or compact spaces. -/
theorem weakLpNorm_eq_iSup_norm_toLp (f : E →ₗᵢ[𝕜] C(K, 𝕜))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → E) :
    TauCeti.weakLpNorm (𝕜 := 𝕜) p x = ⨆ t : K, ‖WithLp.toLp p (fun i ↦ f (x i) t)‖ := by
  rw [f.weakLpNorm_eq_norm_piLp p x, ContinuousMap.norm_eq_iSup_norm]
  simp only [ContinuousMap.piLp_apply, Function.comp_apply]

/-- A bound on the weak norm in an isometric `C(K, 𝕜)` representation is equivalent
to the same bound on all pointwise `ℓᵖ` norms. -/
theorem weakLpNorm_le_iff_forall (f : E →ₗᵢ[𝕜] C(K, 𝕜))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → E) {C : ℝ} (hC : 0 ≤ C) :
    TauCeti.weakLpNorm (𝕜 := 𝕜) p x ≤ C ↔
      ∀ t : K, ‖WithLp.toLp p (fun i ↦ f (x i) t)‖ ≤ C := by
  rw [f.weakLpNorm_eq_norm_piLp p x, ContinuousMap.norm_le _ hC]
  simp only [ContinuousMap.piLp_apply, Function.comp_apply]

/-- On a nonempty compact space the evaluation formula is a maximum: some point
attains the weak `Lᵖ` norm of any finite family in an isometrically embedded space. -/
theorem exists_norm_toLp_apply_eq_weakLpNorm [Nonempty K] (f : E →ₗᵢ[𝕜] C(K, 𝕜))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → E) :
    ∃ t : K, ‖WithLp.toLp p (fun i ↦ f (x i) t)‖ = TauCeti.weakLpNorm (𝕜 := 𝕜) p x := by
  rw [f.weakLpNorm_eq_norm_piLp p x]
  simpa only [ContinuousMap.piLp_apply, Function.comp_apply] using
    (ContinuousMap.piLp p (f ∘ x)).exists_norm_coe_eq_norm

end LinearIsometry
