/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HardMargin
public import TauCeti.Analysis.InnerProductSpace.Reproducing

/-!
# The hard-margin support vector machine in a reproducing kernel Hilbert space

Let `H` be a real reproducing-kernel Hilbert space of functions on a set `T`, with scalar kernel
`K(s, t) = RKHS.kernel H s t 1`, and let `t : ι → T` be finitely many sample points with real
labels `y : ι → ℝ`. Taking for the points of the hard-margin problem the kernel vectors
`xᵢ = RKHS.kerFun H (t i) 1` gives the kernel hard-margin machine: by the reproducing property
`⟪f, xᵢ⟫ = f(tᵢ)` and `⟪xᵢ, xⱼ⟫ = K(tᵢ, tⱼ)`, so a pair `(f, b) : H × ℝ` is feasible when
`1 ≤ yᵢ (f(tᵢ) + b)` for every `i`, and the problem minimizes `‖f‖` among such pairs.

The support-vector theorem and its converse then say that the solutions are the feasible pairs
whose function is a kernel expansion `f = ∑ᵢ αᵢ yᵢ K(·, tᵢ)` over the sample points, where the
multipliers `α` are nonnegative, supported on the margin and satisfy `∑ᵢ αᵢ yᵢ = 0`; the
coefficient of `K(·, tᵢ)` is `αᵢ yᵢ`. Every condition involved is a condition on function values,
so for fixed `α`, `b` and labels the conditions on a candidate kernel expansion depend on the
sample points only through the Gram matrix `(K(tᵢ, tⱼ))`, and so does the squared norm
`‖f‖² = ∑ᵢ ∑ⱼ αᵢ yᵢ αⱼ yⱼ K(tᵢ, tⱼ)` of its function (`RKHS.norm_sum_smul_kerFun_one_sq_real`).

## Main results

* `TauCeti.isMarginMultiplier_kerFun_iff`: the multiplier vectors of the kernel problem in terms
  of function values and the kernel.
* `TauCeti.isHardMarginSolution_kerFun_iff`: **the support-vector theorem in an RKHS**; a
  feasible pair solves the kernel hard-margin problem exactly when its function is a kernel
  expansion `∑ᵢ αᵢ yᵢ K(·, tᵢ)` for a multiplier vector `α`.
* `TauCeti.isHardMarginSolution_sum_smul_kerFun`: a Gram-matrix certificate; conditions on
  `α`, `b`, the labels and the Gram matrix that make the pair `(∑ⱼ αⱼ yⱼ K(·, tⱼ), b)` a solution.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, Chapter 16, §16.2 (the kernel trick).
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, Chapter 6, §6.3.1 (support vector machines with positive definite kernels).
-/

public section

open Finset

namespace TauCeti

variable {T H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H T ℝ] [Fintype ι] {t : ι → T} {y : ι → ℝ} {p : H × ℝ}

/-- **Multiplier vectors of the kernel problem.** For the kernel vectors `xᵢ = K(·, tᵢ)`, a vector
`α` is a multiplier vector of `p = (f, b)` exactly when it is nonnegative, vanishes off the indices
with `yᵢ (f(tᵢ) + b) = 1`, satisfies `∑ᵢ αᵢ yᵢ = 0`, and `f(s) = ∑ᵢ αᵢ yᵢ K(s, tᵢ)` for every
`s`. -/
theorem isMarginMultiplier_kerFun_iff {α : ι → ℝ} :
    IsMarginMultiplier (fun i ↦ RKHS.kerFun H (t i) 1) y p α ↔
      (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≠ 0 → y i * (p.1 (t i) + p.2) = 1) ∧ ∑ i, α i * y i = 0 ∧
        ∀ s, p.1 s = ∑ i, α i * y i * RKHS.kernel H s (t i) 1 := by
  simp only [isMarginMultiplier_iff, mem_marginSet, RKHS.inner_kerFun, RCLike.inner_apply, one_mul,
    conj_trivial, DFunLike.ext_iff, RKHS.sum_smul_kerFun_one_apply]

/-- **The support-vector theorem and its converse in a reproducing kernel Hilbert space.** Let
`p = (f, b)` satisfy the constraints `1 ≤ yᵢ (f(tᵢ) + b)` of the kernel hard-margin problem, whose
points are the kernel vectors `K(·, tᵢ)`. Then `p` is a solution exactly when
`f = ∑ᵢ αᵢ yᵢ K(·, tᵢ)` for some nonnegative `α` with `∑ᵢ αᵢ yᵢ = 0` that vanishes off the indices
with `yᵢ (f(tᵢ) + b) = 1`. The labels are arbitrary real numbers. -/
theorem isHardMarginSolution_kerFun_iff (hp : ∀ i, 1 ≤ y i * (p.1 (t i) + p.2)) :
    IsHardMarginSolution (fun i ↦ RKHS.kerFun H (t i) 1) y p ↔
      ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≠ 0 → y i * (p.1 (t i) + p.2) = 1) ∧
        ∑ i, α i * y i = 0 ∧ ∀ s, p.1 s = ∑ i, α i * y i * RKHS.kernel H s (t i) 1 := by
  have hfeas : p ∈ hardFeasible (fun i ↦ RKHS.kerFun H (t i) 1) y := by
    simpa only [mem_hardFeasible, RKHS.inner_kerFun, RCLike.inner_apply, one_mul, conj_trivial]
      using hp
  simp only [isHardMarginSolution_iff_exists_isMarginMultiplier _ _ hfeas,
    isMarginMultiplier_kerFun_iff]

/-- **A Gram-matrix certificate for the kernel hard-margin problem.** Let `α ≥ 0` and `b` satisfy
`∑ᵢ αᵢ yᵢ = 0`, and write `gᵢ = ∑ⱼ αⱼ yⱼ K(tᵢ, tⱼ)`. If `1 ≤ yᵢ (gᵢ + b)` for every `i`, with
equality wherever `αᵢ ≠ 0`, then `(∑ⱼ αⱼ yⱼ K(·, tⱼ), b)` solves the kernel hard-margin problem.
The hypotheses involve only `α`, `b`, the labels and the Gram matrix `(K(tᵢ, tⱼ))`. -/
theorem isHardMarginSolution_sum_smul_kerFun {α : ι → ℝ} {b : ℝ} (hα : ∀ i, 0 ≤ α i)
    (hαy : ∑ i, α i * y i = 0)
    (hfeas : ∀ i, 1 ≤ y i * (∑ j, α j * y j * RKHS.kernel H (t i) (t j) 1 + b))
    (hmargin : ∀ i, α i ≠ 0 → y i * (∑ j, α j * y j * RKHS.kernel H (t i) (t j) 1 + b) = 1) :
    IsHardMarginSolution (fun i ↦ RKHS.kerFun H (t i) 1) y
      (∑ j, (α j * y j) • RKHS.kerFun H (t j) 1, b) := by
  have hval (s : T) : (∑ j, (α j * y j) • RKHS.kerFun H (t j) 1) s =
      ∑ j, α j * y j * RKHS.kernel H s (t j) 1 :=
    RKHS.sum_smul_kerFun_one_apply _ _ s
  refine (isHardMarginSolution_kerFun_iff (fun i ↦ ?_)).2 ⟨α, hα, fun i hi ↦ ?_, hαy, hval⟩
  · rw [hval]
    exact hfeas i
  · rw [hval]
    exact hmargin i hi

end TauCeti
