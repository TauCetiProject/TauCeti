/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
public import TauCeti.Analysis.LocallyConvex.WeakOperatorTopology

/-!
# Unilateral shifts on `C₀(ℕ, E)` and the operator topologies

The **right shift** `T` on the space `C₀(ℕ, E)` of null sequences sends `(x₀, x₁, …)` to
`(0, x₀, x₁, …)`, and the **left shift** `S` sends it to `(x₁, x₂, …)`. For `E = 𝕜` this is the
classical space `c₀`. Their powers `Tⁿ` and `Sⁿ` separate the strong and the weak operator
topologies on bounded operators:

* `Sⁿ Tⁿ = 1` for every `n`, while `Tⁿ Sⁿ` is the tail projection onto the sequences vanishing
  below `n`;
* `Sⁿ → 0` and `Tⁿ Sⁿ → 0` in the strong operator topology, since the tails of a null sequence
  tend to zero in norm;
* `Tⁿ → 0` in the weak operator topology, but not in the strong one, since every `Tⁿ` is an
  isometry. The weak estimate goes through the duality `C₀(ℕ, E)* = ℓ¹(ℕ, E*)`: the norm of a
  functional restricted to the sequences vanishing below `n` is the tail sum from `n` of the norms
  of its coordinate functionals, which tends to zero;
* consequently `Sⁿ` and `Tⁿ` are both null in the weak operator topology while their products
  `Sⁿ Tⁿ = 1` are not, so multiplication of operators is not jointly sequentially continuous for
  the weak operator topology.

## Main declarations

* `ZeroAtInftyContinuousMap.rightShift`, `ZeroAtInftyContinuousMap.leftShift`: the unilateral
  shifts on `C₀(ℕ, β)`.
* `ZeroAtInftyContinuousMap.rightShift_pow_apply`, `ZeroAtInftyContinuousMap.leftShift_pow_apply`:
  the coordinates of their powers.
* `ZeroAtInftyContinuousMap.leftShift_pow_mul_rightShift_pow`: `Sⁿ Tⁿ = 1`.
* `ZeroAtInftyContinuousMap.rightShift_pow_mul_leftShift_pow`: `Tⁿ Sⁿ` is the coordinate
  projection onto the indices `k ≥ n`.
* `ZeroAtInftyContinuousMap.tendsto_toPointwiseConvergenceCLM_leftShift_pow` and
  `ZeroAtInftyContinuousMap.tendsto_toPointwiseConvergenceCLM_rightShift_pow_mul_leftShift_pow`:
  `Sⁿ` and `Tⁿ Sⁿ` are null in the strong operator topology.
* `ZeroAtInftyContinuousMap.tendsto_norm_comp_indicatorCLM_Ici`: the tails of a functional on
  `C₀(ℕ, E)` tend to zero in norm.
* `ZeroAtInftyContinuousMap.tendsto_ofCLM_rightShift_pow`,
  `ZeroAtInftyContinuousMap.tendsto_ofCLM_leftShift_pow`: `Tⁿ` and `Sⁿ` are null in the weak
  operator topology.
* `ZeroAtInftyContinuousMap.not_tendsto_toPointwiseConvergenceCLM_rightShift_pow` and
  `ZeroAtInftyContinuousMap.not_tendsto_ofCLM_leftShift_pow_mul_rightShift_pow`: `Tⁿ` is not
  null in the strong operator topology, and `Sⁿ Tⁿ` is not null in the weak one.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Chapter 2, for `c₀` and its dual.
-/

public section

noncomputable section

open Filter Topology
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

section Shift

variable (R β : Type*) [SeminormedAddCommGroup β] [Semiring R] [Module R β]
  [ContinuousConstSMul R β]

/-- The **unilateral right shift** on `C₀(ℕ, β)`, sending `(x₀, x₁, …)` to `(0, x₀, x₁, …)`.
It preserves norms (`ZeroAtInftyContinuousMap.norm_rightShift_apply`). -/
def rightShift : C₀(ℕ, β) →L[R] C₀(ℕ, β) :=
  let L : C₀(ℕ, β) →ₗ[R] C₀(ℕ, β) :=
    { toFun f := cons 0 f
      map_add' f g := by ext (_ | n) <;> simp
      map_smul' c f := by ext (_ | n) <;> simp }
  { L with
    cont := AddMonoidHomClass.continuous_of_bound L 1 fun f ↦ by simp [L] }

/-- The **unilateral left shift** on `C₀(ℕ, β)`, sending `(x₀, x₁, x₂, …)` to `(x₁, x₂, …)`.
It does not increase norms (`ZeroAtInftyContinuousMap.norm_leftShift_apply_le`). -/
def leftShift : C₀(ℕ, β) →L[R] C₀(ℕ, β) :=
  let L : C₀(ℕ, β) →ₗ[R] C₀(ℕ, β) :=
    { toFun f := mkOfDiscrete (fun n ↦ f (n + 1))
        (f.tendsto_cofinite.comp (add_left_injective 1).tendsto_cofinite)
      map_add' f g := by ext; simp
      map_smul' c f := by ext; simp }
  { L with
    cont := AddMonoidHomClass.continuous_of_bound L 1 fun f ↦ by
      rw [one_mul]
      exact (norm_le (norm_nonneg f)).2 fun n ↦ by simpa [L] using norm_coe_le_norm f (n + 1) }

variable {R β}

theorem rightShift_apply (f : C₀(ℕ, β)) : rightShift R β f = cons 0 f := (rfl)

@[simp]
theorem rightShift_apply_zero (f : C₀(ℕ, β)) : rightShift R β f 0 = 0 := by
  rw [rightShift_apply, cons_apply_zero]

@[simp]
theorem rightShift_apply_succ (f : C₀(ℕ, β)) (n : ℕ) : rightShift R β f (n + 1) = f n := by
  rw [rightShift_apply, cons_apply_succ]

@[simp]
theorem leftShift_apply (f : C₀(ℕ, β)) (n : ℕ) : leftShift R β f n = f (n + 1) := by
  simp [leftShift]

/-- The right shift preserves norms. -/
@[simp]
theorem norm_rightShift_apply (f : C₀(ℕ, β)) : ‖rightShift R β f‖ = ‖f‖ := by
  simp [rightShift_apply]

/-- The left shift does not increase norms. -/
theorem norm_leftShift_apply_le (f : C₀(ℕ, β)) : ‖leftShift R β f‖ ≤ ‖f‖ :=
  (norm_le (norm_nonneg f)).2 fun n ↦ by simpa using norm_coe_le_norm f (n + 1)

@[simp]
theorem rightShift_single (n : ℕ) (x : β) :
    rightShift R β (single n x) = single (n + 1) x := by
  ext (_ | m) <;> simp [single_apply]

@[simp]
theorem leftShift_single_zero (x : β) : leftShift R β (single 0 x) = 0 := by
  ext n
  simp [single_apply]

@[simp]
theorem leftShift_single_succ (n : ℕ) (x : β) :
    leftShift R β (single (n + 1) x) = single n x := by
  ext m
  simp [single_apply]

@[simp]
theorem leftShift_rightShift (f : C₀(ℕ, β)) : leftShift R β (rightShift R β f) = f := by
  ext n
  simp

/-- The left shift is a left inverse of the right shift. -/
theorem leftShift_mul_rightShift : leftShift R β * rightShift R β = 1 := by
  ext f n
  simp

/-- The coordinates of the powers of the right shift: `Tⁿ` moves coordinate `k` to `k + n` and
fills the first `n` coordinates with zeros. -/
theorem rightShift_pow_apply (n : ℕ) (f : C₀(ℕ, β)) (k : ℕ) :
    (rightShift R β ^ n) f k = if n ≤ k then f (k - n) else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases k with
    | zero => simp
    | succ k => simp [ih]

@[simp]
theorem rightShift_pow_apply_add (n : ℕ) (f : C₀(ℕ, β)) (k : ℕ) :
    (rightShift R β ^ n) f (k + n) = f k := by
  simp [rightShift_pow_apply]

theorem rightShift_pow_apply_of_lt {n k : ℕ} (hk : k < n) (f : C₀(ℕ, β)) :
    (rightShift R β ^ n) f k = 0 := by
  simp [rightShift_pow_apply, not_le.2 hk]

/-- The coordinates of the powers of the left shift: `Sⁿ` moves coordinate `k + n` to `k`. -/
@[simp]
theorem leftShift_pow_apply (n : ℕ) (f : C₀(ℕ, β)) (k : ℕ) :
    (leftShift R β ^ n) f k = f (k + n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, ih, leftShift_apply, add_assoc]

/-- The powers of the right shift preserve norms. -/
@[simp]
theorem norm_rightShift_pow_apply (n : ℕ) (f : C₀(ℕ, β)) : ‖(rightShift R β ^ n) f‖ = ‖f‖ := by
  induction n generalizing f with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, ih, norm_rightShift_apply]

/-- `Sⁿ Tⁿ = 1`: the `n`-th power of the left shift is a left inverse of the `n`-th power of the
right shift. -/
theorem leftShift_pow_mul_rightShift_pow (n : ℕ) :
    leftShift R β ^ n * rightShift R β ^ n = 1 := by
  ext f k
  simp

/-- `Tⁿ Sⁿ` is the tail projection: it keeps the coordinates `k ≥ n` of a sequence and replaces the
others by zero. -/
theorem rightShift_pow_mul_leftShift_pow (n : ℕ) :
    rightShift R β ^ n * leftShift R β ^ n = indicatorCLM R (Set.Ici n) := by
  ext f k
  by_cases hk : n ≤ k <;> simp [rightShift_pow_apply, hk]

/-- The norm of `Sⁿ f` is the norm of the tail of `f` from `n` on. -/
theorem norm_leftShift_pow_apply (n : ℕ) (f : C₀(ℕ, β)) :
    ‖(leftShift R β ^ n) f‖ = ‖indicatorCLM R (Set.Ici n) f‖ := by
  rw [← rightShift_pow_mul_leftShift_pow, mul_apply_eq_comp, norm_rightShift_pow_apply]

variable (R) in
/-- The tails of a null sequence tend to zero: the coordinate projections onto the indices `k ≥ n`
converge to zero pointwise as `n → ∞`. -/
theorem tendsto_indicatorCLM_Ici (f : C₀(ℕ, β)) :
    Tendsto (fun n ↦ indicatorCLM R (Set.Ici n) f) atTop (𝓝 0) := by
  have hhead := tendsto_indicatorCLM R (s := Set.Iio) (fun k ↦ eventually_gt_atTop k) f
  have htail (n : ℕ) : indicatorCLM R (Set.Ici n) f = f - indicatorCLM R (Set.Iio n) f := by
    ext k
    by_cases hk : n ≤ k <;> simp [hk, not_le.1]
  simpa [htail] using (tendsto_const_nhds (x := f)).sub hhead

end Shift

section StrongOperatorTopology

variable {𝕜 E : Type*} [NormedField 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The powers of the left shift on `C₀(ℕ, E)` tend to zero in the strong operator topology. -/
theorem tendsto_toPointwiseConvergenceCLM_leftShift_pow :
    Tendsto (fun n ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) C₀(ℕ, E)
      C₀(ℕ, E) (leftShift 𝕜 E ^ n)) atTop (𝓝 0) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  simp only [ContinuousLinearMap.toPointwiseConvergenceCLM_apply_apply, zero_apply]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_leftShift_pow_apply]
  exact tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_indicatorCLM_Ici 𝕜 f)

/-- The tail projections `Tⁿ Sⁿ` on `C₀(ℕ, E)` tend to zero in the strong operator topology. -/
theorem tendsto_toPointwiseConvergenceCLM_rightShift_pow_mul_leftShift_pow :
    Tendsto (fun n ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) C₀(ℕ, E)
      C₀(ℕ, E) (rightShift 𝕜 E ^ n * leftShift 𝕜 E ^ n)) atTop (𝓝 0) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  simp only [ContinuousLinearMap.toPointwiseConvergenceCLM_apply_apply, zero_apply,
    rightShift_pow_mul_leftShift_pow]
  exact tendsto_indicatorCLM_Ici 𝕜 f

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a nonzero coefficient space, the powers of the right shift on `C₀(ℕ, E)` do not tend to zero
in the strong operator topology: they preserve norms. -/
theorem not_tendsto_toPointwiseConvergenceCLM_rightShift_pow [Nontrivial E] :
    ¬ Tendsto (fun n ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) C₀(ℕ, E)
      C₀(ℕ, E) (rightShift 𝕜 E ^ n)) atTop (𝓝 0) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hlim := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 h (single 0 x)
  simp only [ContinuousLinearMap.toPointwiseConvergenceCLM_apply_apply, zero_apply] at hlim
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.1 hlim
  simp only [norm_rightShift_pow_apply, norm_single] at hnorm
  exact hx (norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hnorm))

end StrongOperatorTopology

section WeakOperatorTopology

variable {𝕜 E : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The tails of a continuous linear functional on `C₀(ℕ, E)` tend to zero in norm: the norm of
its restriction to the sequences vanishing below `n` is the tail sum from `n` of the norms of its
coordinate functionals, by the duality `C₀(ℕ, E)* = ℓ¹(ℕ, E*)`. -/
theorem tendsto_norm_comp_indicatorCLM_Ici (Λ : StrongDual 𝕜 C₀(ℕ, E)) :
    Tendsto (fun n ↦ ‖Λ.comp (indicatorCLM 𝕜 (Set.Ici n))‖) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun k ↦ ‖Λ.comp (singleCLM 𝕜 k)‖
  have ha : Summable a := summable_norm_comp_singleCLM Λ
  have hcoord (n k : ℕ) :
      ‖(Λ.comp (indicatorCLM 𝕜 (Set.Ici n))).comp (singleCLM 𝕜 k)‖ = (Set.Ici n).indicator a k := by
    by_cases hk : n ≤ k
    · have hP : (indicatorCLM 𝕜 (Set.Ici n)).comp (singleCLM 𝕜 k) =
          (singleCLM 𝕜 k : E →L[𝕜] C₀(ℕ, E)) := by
        ext x m
        by_cases hm : m = k <;> simp [single_apply, hm, hk]
      simp [ContinuousLinearMap.comp_assoc, hP, hk, a]
    · have hP : (indicatorCLM 𝕜 (Set.Ici n)).comp (singleCLM 𝕜 k) =
          (0 : E →L[𝕜] C₀(ℕ, E)) := by
        ext x m
        by_cases hm : m = k <;> simp [hm, hk]
      simp [ContinuousLinearMap.comp_assoc, hP, hk]
  have htail (n : ℕ) : ‖Λ.comp (indicatorCLM 𝕜 (Set.Ici n))‖ = ∑' k, a (k + n) := by
    rw [norm_eq_tsum_norm_comp_singleCLM, tsum_congr (hcoord n),
      ← (ha.indicator (Set.Ici n)).sum_add_tsum_nat_add n,
      Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (by simpa using hk) a]
    simp
  simpa only [htail] using tendsto_sum_nat_add a

/-- The powers of the right shift on `C₀(ℕ, E)` tend to zero in the weak operator topology. -/
theorem tendsto_ofCLM_rightShift_pow :
    Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (rightShift 𝕜 E ^ n)) atTop (𝓝 0) := by
  refine ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto.2 fun f Λ ↦ ?_
  simp only [ContinuousLinearMapWOT.ofCLM_apply, ContinuousLinearMapWOT.zero_apply, map_zero]
  refine squeeze_zero_norm (fun n ↦ ?_)
    (by simpa using (tendsto_norm_comp_indicatorCLM_Ici Λ).mul_const ‖f‖)
  -- `Tⁿ f` vanishes below `n`, so only the tail of `Λ` from `n` on sees it.
  have hP : indicatorCLM 𝕜 (Set.Ici n) ((rightShift 𝕜 E ^ n) f) = (rightShift 𝕜 E ^ n) f :=
    indicatorCLM_eq_self fun k hk ↦ rightShift_pow_apply_of_lt (by simpa using hk) f
  calc ‖Λ ((rightShift 𝕜 E ^ n) f)‖
      = ‖Λ.comp (indicatorCLM 𝕜 (Set.Ici n)) ((rightShift 𝕜 E ^ n) f)‖ := by
        rw [ContinuousLinearMap.comp_apply, hP]
    _ ≤ ‖Λ.comp (indicatorCLM 𝕜 (Set.Ici n))‖ * ‖(rightShift 𝕜 E ^ n) f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖Λ.comp (indicatorCLM 𝕜 (Set.Ici n))‖ * ‖f‖ := by rw [norm_rightShift_pow_apply]

/-- The powers of the left shift on `C₀(ℕ, E)` tend to zero in the weak operator topology. -/
theorem tendsto_ofCLM_leftShift_pow :
    Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (leftShift 𝕜 E ^ n)) atTop (𝓝 0) := by
  have h := ContinuousLinearMapWOT.tendsto_ofCLM_of_tendsto_toPointwiseConvergenceCLM
    (f := fun n ↦ leftShift 𝕜 E ^ n) (T := 0)
    (by rw [map_zero]; exact tendsto_toPointwiseConvergenceCLM_leftShift_pow)
  rwa [ContinuousLinearMapWOT.ofCLM_zero] at h

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a nonzero coefficient space, the products `Sⁿ Tⁿ` of the powers of the left and right
shifts on `C₀(ℕ, E)` do not tend to zero in the weak operator topology, although both factors do
(`ZeroAtInftyContinuousMap.tendsto_ofCLM_leftShift_pow`,
`ZeroAtInftyContinuousMap.tendsto_ofCLM_rightShift_pow`): every product is the identity. -/
theorem not_tendsto_ofCLM_leftShift_pow_mul_rightShift_pow [Nontrivial E] :
    ¬ Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (leftShift 𝕜 E ^ n * rightShift 𝕜 E ^ n))
      atTop (𝓝 0) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hx
  have hlim := ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto.1 h (single 0 x)
    (g.comp (evalCLM 𝕜 0))
  simp only [leftShift_pow_mul_rightShift_pow, ContinuousLinearMapWOT.ofCLM_apply,
    one_apply_eq_self, ContinuousLinearMapWOT.zero_apply, map_zero,
    ContinuousLinearMap.comp_apply, evalCLM_apply, single_eq_same] at hlim
  exact hg (tendsto_nhds_unique tendsto_const_nhds hlim)

end WeakOperatorTopology

end ZeroAtInftyContinuousMap
