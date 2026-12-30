/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Convex.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.BilinearSum
import TauCeti.Analysis.Matrix.Grothendieck
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Order.ContinuousMap.Separation
import TauCeti.LinearAlgebra.BilinearMap.Sum
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Grothendieck's inequality for bilinear forms on spaces of continuous functions

Let `K` and `L` be compact spaces and let `B` be a
bilinear form on `C(K, 𝕜) × C(L, 𝕜)` with `‖B f g‖ ≤ C * ‖f‖ * ‖g‖` for the uniform norms; a
continuous bilinear form satisfies this with `C = ‖B‖` (`ContinuousLinearMap.le_opNorm₂`, applied
to `ContinuousLinearMap.toLinearMap₁₂`). For finite families `f i` in `C(K, 𝕜)` and `g i` in
`C(L, 𝕜)` whose square functions `∑ i, ‖f i x‖ ^ 2` and `∑ i, ‖g i y‖ ^ 2` are bounded by one,
Grothendieck's inequality bounds `‖∑ i, B (f i) (g i)‖` by the universal constant `κ_𝕜` times
`C`, with `κ_ℝ = 8` and `κ_𝕜 = 16` for a general `RCLike` field. The constants are those of the
matrix inequality and are not optimal.

The proof reduces to Grothendieck's inequality for matrices. Choose finite partitions of unity
`ρ k` on `K` and `σ l` on `L`, indexed by finitely many points, along which the families `f` and
`g` are uniformly approximated by their values at these points
(`ContinuousMap.exists_partitionOfUnity_norm_sum_smul_sub_le`). The matrix
`a k l = B (ρ k) (σ l)` has scalar bound `C`, because `∑ k, s k * ρ k` has uniform norm at most
one whenever every `‖s k‖ ≤ 1` (`PartitionOfUnity.norm_sum_smul_le_one`), and the approximating
sum is `∑ k, ∑ l, a k l * ⟪u k, v l⟫` for the vectors `u k = (conj (f i k))ᵢ` and
`v l = (g i l)ᵢ` of Euclidean norm at most one. Letting the approximation error tend to zero
gives the result.

When `K` and `L` are nonempty compact Hausdorff spaces, the finite-family inequality is
equivalent to its *measure form*: there are regular Borel probability measures `μ` on `K` and `ν`
on `L` with `‖B f g‖ ≤ κ_𝕜 * C * √(∫ ‖f‖² dμ) * √(∫ ‖g‖² dν)`, so that `B` extends to a bounded
bilinear form on `L²(μ) × L²(ν)`. The equivalence holds for any constant `M` in place of
`κ_𝕜 * C`. One direction is the Cauchy–Schwarz inequality. For the other, the finite-family bound
says that no nonnegative combination of the functions
`(x, y) ↦ re (B f g) - M / 2 * (‖f x‖ ^ 2 + ‖g y‖ ^ 2)` on `K × L` is everywhere positive, since
such a combination is nonpositive where both weighted square functions are maximal. A
Hahn–Banach separation (`TauCeti.exists_linearMap_forall_apply_nonpos`) gives a positive
normalized functional on `C(K × L, ℝ)` that is nonpositive on all of them. Its marginals on
`C(K, ℝ)` and `C(L, ℝ)` are integration against probability measures `μ` and `ν`, by the
Riesz–Markov–Kakutani theorem, and `re (B f g) ≤ M / 2 * (∫ ‖f‖² dμ + ∫ ‖g‖² dν)`. Rotating
`B f g` to `‖B f g‖` and rescaling `f` and `g` by reciprocal factors turns this into the product
bound.

## Main declarations

* `LinearMap.norm_sum_apply_apply_le_sixteen_mul`: Grothendieck's inequality for bounded
  bilinear forms on `C(K, 𝕜) × C(L, 𝕜)` over an `RCLike` field, with constant `16`.
* `LinearMap.abs_sum_apply_apply_le_eight_mul`: the real version, with constant `8`.
* `LinearMap.forall_norm_sum_apply_apply_le_iff_exists_isProbabilityMeasure`: the finite-family
  bound with constant `M` holds iff `B` is bounded by `M` for the norms of `L²(μ)` and `L²(ν)` for
  some regular Borel probability measures `μ` and `ν`.
* `LinearMap.exists_isProbabilityMeasure_norm_apply_apply_le_sixteen_mul`: the measure form of
  Grothendieck's inequality over an `RCLike` field, with constant `16`.
* `LinearMap.exists_isProbabilityMeasure_abs_apply_apply_le_eight_mul`: the real version, with
  constant `8`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, §8.1; the measure form is
  Theorem 8.1.3.
-/

public section

open scoped InnerProductSpace

namespace LinearMap

variable {K L 𝕜 ι : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace L]
  [CompactSpace L] [RCLike 𝕜]

variable [Fintype ι]

/-- The matrix reduction: `∑ i, B (f i) (g i)` is within `2 * |ι| * C * δ` of a sum
`∑ k, ∑ l, a k l * ⟪u k, v l⟫` for a finite matrix `a` with scalar bound `C` and Euclidean
vectors of norm at most one. -/
private theorem exists_matrix_norm_sub_le
    (B : C(K, 𝕜) →ₗ[𝕜] C(L, 𝕜) →ₗ[𝕜] 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ f g, ‖B f g‖ ≤ C * ‖f‖ * ‖g‖) {f : ι → C(K, 𝕜)} {g : ι → C(L, 𝕜)}
    (hf : ∀ x, ∑ i, ‖f i x‖ ^ 2 ≤ 1) (hg : ∀ y, ∑ i, ‖g i y‖ ^ 2 ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset K) (t : Finset L) (a : Matrix s t 𝕜) (u : s → EuclideanSpace 𝕜 ι)
      (v : t → EuclideanSpace 𝕜 ι),
      (∀ (σ : s → 𝕜) (τ : t → 𝕜), (∀ k, ‖σ k‖ ≤ 1) → (∀ l, ‖τ l‖ ≤ 1) →
        ‖∑ k, ∑ l, a k l * σ k * τ l‖ ≤ C) ∧ (∀ k, ‖u k‖ ≤ 1) ∧ (∀ l, ‖v l‖ ≤ 1) ∧
      ‖∑ i, B (f i) (g i) - ∑ k, ∑ l, a k l * ⟪u k, v l⟫_𝕜‖ ≤ 2 * Fintype.card ι * C * δ := by
  -- Approximate both families along finite partitions of unity.
  obtain ⟨s, ρ, hρ⟩ := ContinuousMap.exists_partitionOfUnity_norm_sum_smul_sub_le f hδ
  obtain ⟨t, σ, hσ⟩ := ContinuousMap.exists_partitionOfUnity_norm_sum_smul_sub_le g hδ
  have hB' {x : C(K, 𝕜)} {y : C(L, 𝕜)} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖B x y‖ ≤ C * a * b :=
    (hB x y).trans <| mul_le_mul (mul_le_mul_of_nonneg_left hx hC) hy (norm_nonneg _)
      (mul_nonneg hC ((norm_nonneg _).trans hx))
  -- The values of families with square function at most one have norm at most one.
  have hcoord (w : ι → 𝕜) (hw : ∑ i, ‖w i‖ ^ 2 ≤ 1) (i : ι) : ‖w i‖ ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).1 <|
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖w j‖) (Finset.mem_univ i)).trans hw
  set φ : s → C(K, 𝕜) := fun k ↦ ⟨fun x ↦ (ρ k x : 𝕜), by fun_prop⟩
  set ψ : t → C(L, 𝕜) := fun l ↦ ⟨fun y ↦ (σ l y : 𝕜), by fun_prop⟩
  refine ⟨s, t, fun k l ↦ B (φ k) (ψ l), fun k ↦ WithLp.toLp 2 fun i ↦ star (f i k),
    fun l ↦ WithLp.toLp 2 fun i ↦ g i l, fun c d hc hd ↦ ?_, fun k ↦ ?_, fun l ↦ ?_, ?_⟩
  · have h := hB' (ρ.norm_sum_smul_le_one hc) (σ.norm_sum_smul_le_one hd)
    rw [apply_sum_smul_sum_smul, mul_one, mul_one] at h
    refine h.trans_eq' <| congrArg norm <| Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  · rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simpa using hf k
  · rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simpa using hg l
  -- The approximating sum is the matrix sum, and the error is controlled by `δ`.
  set f' : ι → C(K, 𝕜) := fun i ↦ ∑ k : s, f i k • φ k
  set g' : ι → C(L, 𝕜) := fun i ↦ ∑ l : t, g i l • ψ l
  have hmat := sum_apply_sum_smul_sum_smul_eq B φ ψ (fun i (k : s) ↦ f i k)
    fun i (l : t) ↦ g i l
  rw [hmat, ← Finset.sum_sub_distrib]
  have hterm (i : ι) : ‖B (f i) (g i) - B (f' i) (g' i)‖ ≤ 2 * C * δ := by
    have heq : B (f i) (g i) - B (f' i) (g' i) =
        B (f i - f' i) (g i) + B (f' i) (g i - g' i) := by
      simp only [map_sub, LinearMap.sub_apply]
      ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have h₁ := hB' ((norm_sub_rev _ _).trans_le (hρ i))
      ((ContinuousMap.norm_le _ zero_le_one).2 fun y ↦ hcoord (fun j ↦ g j y) (hg y) i)
    have h₂ := hB'
      (ρ.norm_sum_smul_le_one fun k ↦ hcoord (fun j ↦ f j k) (hf k) i)
      ((norm_sub_rev _ _).trans_le (hσ i))
    linarith
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Grothendieck's inequality for bilinear forms follows from any matrix inequality with a
constant `c`, by letting the error of the matrix reduction tend to zero. -/
private theorem norm_sum_apply_apply_le_of_matrix
    (B : C(K, 𝕜) →ₗ[𝕜] C(L, 𝕜) →ₗ[𝕜] 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ f g, ‖B f g‖ ≤ C * ‖f‖ * ‖g‖) {f : ι → C(K, 𝕜)} {g : ι → C(L, 𝕜)}
    (hf : ∀ x, ∑ i, ‖f i x‖ ^ 2 ≤ 1) (hg : ∀ y, ∑ i, ‖g i y‖ ^ 2 ≤ 1) {c : ℝ}
    (hc : ∀ (s : Finset K) (t : Finset L) (a : Matrix s t 𝕜) (u : s → EuclideanSpace 𝕜 ι)
      (v : t → EuclideanSpace 𝕜 ι),
      (∀ (σ : s → 𝕜) (τ : t → 𝕜), (∀ k, ‖σ k‖ ≤ 1) → (∀ l, ‖τ l‖ ≤ 1) →
        ‖∑ k, ∑ l, a k l * σ k * τ l‖ ≤ C) → (∀ k, ‖u k‖ ≤ 1) → (∀ l, ‖v l‖ ≤ 1) →
      ‖∑ k, ∑ l, a k l * ⟪u k, v l⟫_𝕜‖ ≤ c * C) :
    ‖∑ i, B (f i) (g i)‖ ≤ c * C := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hN : 0 < 2 * Fintype.card ι * C + 1 := by positivity
  obtain ⟨s, t, a, u, v, ha, hu, hv, herr⟩ :=
    exists_matrix_norm_sub_le B hC hB hf hg (div_pos hε hN)
  have hδ : 2 * Fintype.card ι * C * (ε / (2 * Fintype.card ι * C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hN]
    nlinarith
  have := norm_le_norm_sub_add (∑ i, B (f i) (g i)) (∑ k, ∑ l, a k l * ⟪u k, v l⟫_𝕜)
  linarith [hc s t a u v ha hu hv]

/-- **Grothendieck's inequality** for bounded bilinear forms on spaces of continuous functions,
over an `RCLike` field with constant `κ_𝕜 = 16`. Let `K` and `L` be compact spaces and
`B` a bilinear form on `C(K, 𝕜) × C(L, 𝕜)` with `‖B f g‖ ≤ C * ‖f‖ * ‖g‖`, such as a continuous
bilinear form with `C = ‖B‖`. If the families `f i` in `C(K, 𝕜)` and `g i` in `C(L, 𝕜)` have
square functions bounded by one, then `‖∑ i, B (f i) (g i)‖ ≤ 16 * C`. Over `ℝ`,
`LinearMap.abs_sum_apply_apply_le_eight_mul` gives the constant `8`. -/
theorem norm_sum_apply_apply_le_sixteen_mul
    (B : C(K, 𝕜) →ₗ[𝕜] C(L, 𝕜) →ₗ[𝕜] 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ f g, ‖B f g‖ ≤ C * ‖f‖ * ‖g‖) {f : ι → C(K, 𝕜)} {g : ι → C(L, 𝕜)}
    (hf : ∀ x, ∑ i, ‖f i x‖ ^ 2 ≤ 1) (hg : ∀ y, ∑ i, ‖g i y‖ ^ 2 ≤ 1) :
    ‖∑ i, B (f i) (g i)‖ ≤ 16 * C :=
  norm_sum_apply_apply_le_of_matrix B hC hB hf hg fun _ _ a _ _ ha hu hv ↦
    a.norm_sum_sum_mul_inner_le_sixteen_mul ha hu hv

/-- **Grothendieck's inequality** for bounded real bilinear forms on spaces of continuous
functions, with constant `κ_ℝ = 8`. Let `K` and `L` be compact spaces and `B` a bilinear
form on `C(K, ℝ) × C(L, ℝ)` with `|B f g| ≤ C * ‖f‖ * ‖g‖`. If `∑ i, f i x ^ 2 ≤ 1` and
`∑ i, g i y ^ 2 ≤ 1` everywhere, then `|∑ i, B (f i) (g i)| ≤ 8 * C`. -/
theorem abs_sum_apply_apply_le_eight_mul
    (B : C(K, ℝ) →ₗ[ℝ] C(L, ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ f g, |B f g| ≤ C * ‖f‖ * ‖g‖) {f : ι → C(K, ℝ)} {g : ι → C(L, ℝ)}
    (hf : ∀ x, ∑ i, f i x ^ 2 ≤ 1) (hg : ∀ y, ∑ i, g i y ^ 2 ≤ 1) :
    |∑ i, B (f i) (g i)| ≤ 8 * C := by
  rw [← Real.norm_eq_abs]
  refine norm_sum_apply_apply_le_of_matrix B hC (by simpa only [Real.norm_eq_abs] using hB)
    (by simpa using hf) (by simpa using hg) fun _ _ a _ _ ha hu hv ↦ ?_
  simpa only [Real.norm_eq_abs] using a.abs_sum_sum_mul_inner_le_eight_mul
    (fun s t hs ht ↦ by
      simpa only [Real.norm_eq_abs] using ha s t (by simpa using hs) (by simpa using ht)) hu hv

/-! ### The measure form -/

section Measure

open MeasureTheory

omit [CompactSpace K] [CompactSpace L] in
/-- The finite-family bound at square-function level `1` rescales to the levels `a` and `b`. -/
private theorem norm_sum_apply_apply_le_mul_sqrt_mul_sqrt
    (B : C(K, 𝕜) →ₗ[𝕜] C(L, 𝕜) →ₗ[𝕜] 𝕜) {M : ℝ}
    (hB : ∀ (n : ℕ) (f : Fin n → C(K, 𝕜)) (g : Fin n → C(L, 𝕜)), (∀ x, ∑ i, ‖f i x‖ ^ 2 ≤ 1) →
      (∀ y, ∑ i, ‖g i y‖ ^ 2 ≤ 1) → ‖∑ i, B (f i) (g i)‖ ≤ M)
    {f : ι → C(K, 𝕜)} {g : ι → C(L, 𝕜)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ x, ∑ i, ‖f i x‖ ^ 2 ≤ a) (hg : ∀ y, ∑ i, ‖g i y‖ ^ 2 ≤ b) :
    ‖∑ i, B (f i) (g i)‖ ≤ M * √a * √b := by
  set e := Fintype.equivFin ι
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  -- Divide the families by `√a` and `√b`, and reindex them by `Fin n`.
  have h := hB _ (fun j ↦ (((√a)⁻¹ : ℝ) : 𝕜) • f (e.symm j))
    (fun j ↦ (((√b)⁻¹ : ℝ) : 𝕜) • g (e.symm j))
    (fun x ↦ by
      rw [e.symm.sum_comp fun i ↦ ‖((((√a)⁻¹ : ℝ) : 𝕜) • f i) x‖ ^ 2]
      simpa [norm_mul, mul_pow, Real.sq_sqrt ha.le, ← Finset.mul_sum, inv_mul_le_iff₀ ha] using
        hf x)
    (fun y ↦ by
      rw [e.symm.sum_comp fun i ↦ ‖((((√b)⁻¹ : ℝ) : 𝕜) • g i) y‖ ^ 2]
      simpa [norm_mul, mul_pow, Real.sq_sqrt hb.le, ← Finset.mul_sum, inv_mul_le_iff₀ hb] using
        hg y)
  rw [e.symm.sum_comp fun i ↦ B ((((√a)⁻¹ : ℝ) : 𝕜) • f i) ((((√b)⁻¹ : ℝ) : 𝕜) • g i)] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, norm_mul,
    RCLike.norm_ofReal, abs_inv, abs_of_pos hsa, abs_of_pos hsb] at h
  rw [inv_mul_le_iff₀ hsb, inv_mul_le_iff₀ hsa] at h
  exact h.trans_eq (by ring)

omit [CompactSpace K] [CompactSpace L] in
/-- The cone condition for the separation: by the finite-family bound, a nonnegative combination
`∑ p ∈ s, w p * re (B p.1 p.2)` is at most `M / 2 * (A + A')` when `A` and `A'` bound the weighted
square functions `∑ p ∈ s, w p * ‖p.1 x‖ ^ 2` and `∑ p ∈ s, w p * ‖p.2 y‖ ^ 2`. -/
private theorem sum_mul_re_le [Nonempty K] [Nonempty L]
    (B : C(K, 𝕜) →ₗ[𝕜] C(L, 𝕜) →ₗ[𝕜] 𝕜) {M : ℝ}
    (hB : ∀ (n : ℕ) (f : Fin n → C(K, 𝕜)) (g : Fin n → C(L, 𝕜)), (∀ x, ∑ i, ‖f i x‖ ^ 2 ≤ 1) →
      (∀ y, ∑ i, ‖g i y‖ ^ 2 ≤ 1) → ‖∑ i, B (f i) (g i)‖ ≤ M)
    {s : Finset (C(K, 𝕜) × C(L, 𝕜))} {w : C(K, 𝕜) × C(L, 𝕜) → ℝ} (hw : ∀ p ∈ s, 0 ≤ w p)
    {A A' : ℝ} (hA : ∀ x, ∑ p ∈ s, w p * ‖p.1 x‖ ^ 2 ≤ A)
    (hA' : ∀ y, ∑ p ∈ s, w p * ‖p.2 y‖ ^ 2 ≤ A') :
    ∑ p ∈ s, w p * RCLike.re (B p.1 p.2) ≤ M / 2 * (A + A') := by
  have hM : 0 ≤ M := by simpa using hB 0 Fin.elim0 Fin.elim0 (by simp) (by simp)
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw p hp) (sq_nonneg _)).trans
    (hA (Classical.arbitrary K))
  have hA'0 : 0 ≤ A' := (Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw p hp) (sq_nonneg _)).trans
    (hA' (Classical.arbitrary L))
  -- The family `(√(w p) • p.1, √(w p) • p.2)`, `p ∈ s`, has the weighted square functions.
  set r : C(K, 𝕜) × C(L, 𝕜) → 𝕜 := fun p ↦ ((√(w p) : ℝ) : 𝕜)
  have hr (p : s) : ‖r p‖ ^ 2 = w p := by
    simp [r, Real.sq_sqrt (hw p p.property)]
  have hsum : ∑ q : s, B (r q • (q : C(K, 𝕜) × C(L, 𝕜)).1) (r q • (q : C(K, 𝕜) × C(L, 𝕜)).2) =
      ∑ p ∈ s, (w p : 𝕜) * B p.1 p.2 := by
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, r, ← mul_assoc, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt (hw p p.property)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / (M + 1)
  have hδ : 0 < δ := by positivity
  have hMδ : M * δ ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hfam := norm_sum_apply_apply_le_mul_sqrt_mul_sqrt B hB
    (f := fun q : s ↦ r q • (q : C(K, 𝕜) × C(L, 𝕜)).1)
    (g := fun q : s ↦ r q • (q : C(K, 𝕜) × C(L, 𝕜)).2)
    (a := A + δ) (b := A' + δ) (by positivity) (by positivity)
    (fun x ↦ by
      simp only [_root_.smul_apply, smul_eq_mul, norm_mul, mul_pow, hr]
      rw [Finset.sum_coe_sort s fun p ↦ w p * ‖p.1 x‖ ^ 2]
      linarith [hA x])
    (fun y ↦ by
      simp only [_root_.smul_apply, smul_eq_mul, norm_mul, mul_pow, hr]
      rw [Finset.sum_coe_sort s fun p ↦ w p * ‖p.2 y‖ ^ 2]
      linarith [hA' y])
  rw [hsum] at hfam
  -- `√(A + δ) * √(A' + δ) ≤ (A + δ + (A' + δ)) / 2`.
  have hamgm := two_mul_le_add_sq (√(A + δ)) (√(A' + δ))
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hamgm
  calc ∑ p ∈ s, w p * RCLike.re (B p.1 p.2)
      = RCLike.re (∑ p ∈ s, (w p : 𝕜) * B p.1 p.2) := by simp
    _ ≤ ‖∑ p ∈ s, (w p : 𝕜) * B p.1 p.2‖ := RCLike.re_le_norm _
    _ ≤ M * √(A + δ) * √(A' + δ) := hfam
    _ ≤ M / 2 * (A + A') + ε := by nlinarith

variable [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L]

/-- The finite-family bound with constant `M` gives regular probability measures `μ` and `ν` with
`re (B f g) ≤ M / 2 * (∫ ‖f‖² dμ + ∫ ‖g‖² dν)` for all `f` and `g`. The measures are the
marginals of a positive functional on `C(K × L, ℝ)` that separates the functions
`(x, y) ↦ re (B f g) - M / 2 * (‖f x‖ ^ 2 + ‖g y‖ ^ 2)` from the positive functions. -/
private theorem exists_isProbabilityMeasure_re_apply_apply_le [T2Space K] [T2Space L]
    [Nonempty K] [Nonempty L] (B : C(K, 𝕜) →ₗ[𝕜] C(L, 𝕜) →ₗ[𝕜] 𝕜) {M : ℝ}
    (hB : ∀ (n : ℕ) (f : Fin n → C(K, 𝕜)) (g : Fin n → C(L, 𝕜)), (∀ x, ∑ i, ‖f i x‖ ^ 2 ≤ 1) →
      (∀ y, ∑ i, ‖g i y‖ ^ 2 ≤ 1) → ‖∑ i, B (f i) (g i)‖ ≤ M) :
    ∃ (μ : Measure K) (ν : Measure L), IsProbabilityMeasure μ ∧ μ.Regular ∧
      IsProbabilityMeasure ν ∧ ν.Regular ∧
      ∀ f g, RCLike.re (B f g) ≤ M / 2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ y, ‖g y‖ ^ 2 ∂ν) := by
  -- `q.comp f` is the square function `x ↦ ‖f x‖ ^ 2` of `f`.
  let q : C(𝕜, ℝ) := ⟨fun t ↦ ‖t‖ ^ 2, by fun_prop⟩
  let G : C(K, 𝕜) × C(L, 𝕜) → C(K × L, ℝ) := fun p ↦ RCLike.re (B p.1 p.2) • 1 -
    (M / 2) • ((q.comp p.1).comp ContinuousMap.fst + (q.comp p.2).comp ContinuousMap.snd)
  have hG (p : C(K, 𝕜) × C(L, 𝕜)) (z : K × L) :
      G p z = RCLike.re (B p.1 p.2) - M / 2 * (‖p.1 z.1‖ ^ 2 + ‖p.2 z.2‖ ^ 2) := by
    simp [G, q, mul_add]
  obtain ⟨Λ, hΛ1, hΛpos, hΛG⟩ := TauCeti.exists_linearMap_forall_apply_nonpos G fun s w hw ↦ by
    -- The weighted square functions attain their maxima at some `x₀` and `y₀`.
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (by fun_prop : Continuous fun x ↦ ∑ p ∈ s, w p * ‖p.1 x‖ ^ 2).continuousOn
    obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (by fun_prop : Continuous fun y ↦ ∑ p ∈ s, w p * ‖p.2 y‖ ^ 2).continuousOn
    have h := sum_mul_re_le B hB hw (fun x ↦ hx₀ (Set.mem_univ x)) fun y ↦ hy₀ (Set.mem_univ y)
    refine ⟨(x₀, y₀), le_of_eq_of_le ?_ (sub_nonpos.2 h)⟩
    simp only [hG, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  -- The marginals of `Λ` on `K` and `L` are integration against regular probability measures.
  let ΛK : C(K, ℝ) →ₗ[ℝ] ℝ :=
    Λ ∘ₗ (ContinuousMap.compRightAlgHom ℝ ℝ (ContinuousMap.fst : C(K × L, K))).toLinearMap
  let ΛL : C(L, ℝ) →ₗ[ℝ] ℝ :=
    Λ ∘ₗ (ContinuousMap.compRightAlgHom ℝ ℝ (ContinuousMap.snd : C(K × L, L))).toLinearMap
  have hK1 : ΛK 1 = 1 := by simpa [ΛK] using hΛ1
  have hL1 : ΛL 1 = 1 := by simpa [ΛL] using hΛ1
  obtain ⟨μ, hμ, hμr, hμΛ⟩ := ΛK.exists_isProbabilityMeasure_integral_eq_div (hK1 ▸ one_pos)
    fun h hh ↦ hΛpos _ fun z ↦ hh z.1
  obtain ⟨ν, hν, hνr, hνΛ⟩ := ΛL.exists_isProbabilityMeasure_integral_eq_div (hL1 ▸ one_pos)
    fun h hh ↦ hΛpos _ fun z ↦ hh z.2
  refine ⟨μ, ν, hμ, hμr, hν, hνr, fun f g ↦ ?_⟩
  have hf : ∫ x, ‖f x‖ ^ 2 ∂μ = Λ ((q.comp f).comp ContinuousMap.fst) := by
    simpa [hK1, ΛK, q] using hμΛ (q.comp f)
  have hg : ∫ y, ‖g y‖ ^ 2 ∂ν = Λ ((q.comp g).comp ContinuousMap.snd) := by
    simpa [hL1, ΛL, q] using hνΛ (q.comp g)
  have h := hΛG (f, g)
  simp only [G, map_sub, map_smul, map_add, hΛ1, smul_eq_mul, mul_one] at h
  rw [hf, hg]
  linarith

omit [CompactSpace K] [CompactSpace L] [BorelSpace K] [BorelSpace L] in
/-- The arithmetic-geometric bound `re (B f g) ≤ M / 2 * (∫ ‖f‖² dμ + ∫ ‖g‖² dν)` for all `f` and
`g` gives the geometric bound `‖B f g‖ ≤ M * √(∫ ‖f‖² dμ) * √(∫ ‖g‖² dν)`: rotate `B f g` to
`‖B f g‖`, rescale `f` by `√s` and `g` by `1 / √s`, and optimize over `s`. -/
private theorem norm_apply_apply_le_of_forall_re_le (B : C(K, 𝕜) →ₗ[𝕜] C(L, 𝕜) →ₗ[𝕜] 𝕜)
    {M : ℝ} (hM : 0 ≤ M) {μ : Measure K} {ν : Measure L}
    (h : ∀ f g, RCLike.re (B f g) ≤ M / 2 * (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ y, ‖g y‖ ^ 2 ∂ν))
    (f : C(K, 𝕜)) (g : C(L, 𝕜)) :
    ‖B f g‖ ≤ M * √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ y, ‖g y‖ ^ 2 ∂ν) := by
  set a := ∫ x, ‖f x‖ ^ 2 ∂μ
  set b := ∫ y, ‖g y‖ ^ 2 ∂ν
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ by positivity
  have hb : 0 ≤ b := integral_nonneg fun _ ↦ by positivity
  obtain ⟨c, hc, hcB⟩ := RCLike.exists_norm_eq_mul_self (B f g)
  have key := Real.sq_le_four_mul_mul_of_forall_le (a := M / 2 * b) (b := M / 2 * a)
    (norm_nonneg (B f g)) fun s hs ↦ by
      have hr : ((√s : ℝ) : 𝕜) ≠ 0 := by simpa using (Real.sqrt_pos.2 hs).ne'
      have e₁ : B ((c * ((√s : ℝ) : 𝕜)) • f) ((((√s)⁻¹ : ℝ) : 𝕜) • g) = ‖B f g‖ := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hcB, RCLike.ofReal_inv]
        field_simp
      have e₂ : ∫ x, ‖((c * ((√s : ℝ) : 𝕜)) • f) x‖ ^ 2 ∂μ = s * a := by
        simp only [_root_.smul_apply, smul_eq_mul, norm_mul, hc, RCLike.norm_ofReal, one_mul,
          mul_pow, sq_abs, Real.sq_sqrt hs.le]
        exact integral_const_mul s _
      have e₃ : ∫ y, ‖((((√s)⁻¹ : ℝ) : 𝕜) • g) y‖ ^ 2 ∂ν = s⁻¹ * b := by
        simp only [_root_.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, mul_pow,
          sq_abs, inv_pow, Real.sq_sqrt hs.le]
        exact integral_const_mul s⁻¹ _
      have := h ((c * ((√s : ℝ) : 𝕜)) • f) ((((√s)⁻¹ : ℝ) : 𝕜) • g)
      rw [e₁, e₂, e₃, RCLike.ofReal_re] at this
      exact this.trans_eq (by ring)
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, mul_pow,
    Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

/-- The square functions of a family of continuous functions with square function at most one
integrate to at most one against a probability measure. -/
private theorem sum_integral_norm_apply_sq_le_one {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    {h : ι → C(X, 𝕜)} (hh : ∀ x, ∑ i, ‖h i x‖ ^ 2 ≤ 1) : ∑ i, ∫ x, ‖h i x‖ ^ 2 ∂ρ ≤ 1 := by
  have hint (i : ι) : Integrable (fun x ↦ ‖h i x‖ ^ 2) ρ :=
    (by fun_prop : Continuous fun x ↦ ‖h i x‖ ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  calc ∫ x, ∑ i, ‖h i x‖ ^ 2 ∂ρ ≤ ∫ _, (1 : ℝ) ∂ρ :=
        integral_mono (integrable_finsetSum _ fun i _ ↦ hint i) (integrable_const 1) hh
    _ = 1 := by simp

/-- Probability measures `μ` and `ν` with `‖B f g‖ ≤ M * √(∫ ‖f‖² dμ) * √(∫ ‖g‖² dν)` give the
finite-family bound with constant `M`, by the Cauchy–Schwarz inequality. -/
private theorem norm_sum_apply_apply_le_of_isProbabilityMeasure
    (B : C(K, 𝕜) →ₗ[𝕜] C(L, 𝕜) →ₗ[𝕜] 𝕜) {M : ℝ} {μ : Measure K} {ν : Measure L}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hB : ∀ f g, ‖B f g‖ ≤ M * √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ y, ‖g y‖ ^ 2 ∂ν))
    {f : ι → C(K, 𝕜)} {g : ι → C(L, 𝕜)}
    (hf : ∀ x, ∑ i, ‖f i x‖ ^ 2 ≤ 1) (hg : ∀ y, ∑ i, ‖g i y‖ ^ 2 ≤ 1) :
    ‖∑ i, B (f i) (g i)‖ ≤ M := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hB 1 1)
  calc ‖∑ i, B (f i) (g i)‖ ≤ ∑ i, ‖B (f i) (g i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, M * (√(∫ x, ‖f i x‖ ^ 2 ∂μ) * √(∫ y, ‖g i y‖ ^ 2 ∂ν)) :=
        Finset.sum_le_sum fun i _ ↦ (hB _ _).trans_eq (mul_assoc _ _ _)
    _ = M * ∑ i, √(∫ x, ‖f i x‖ ^ 2 ∂μ) * √(∫ y, ‖g i y‖ ^ 2 ∂ν) := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (√(∑ i, ∫ x, ‖f i x‖ ^ 2 ∂μ) * √(∑ i, ∫ y, ‖g i y‖ ^ 2 ∂ν)) :=
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _
          (fun i ↦ integral_nonneg fun _ ↦ by positivity)
          (fun i ↦ integral_nonneg fun _ ↦ by positivity)) hM
    _ ≤ M * (1 * 1) := by
        gcongr
        · exact Real.sqrt_le_one.2 (sum_integral_norm_apply_sq_le_one μ hf)
        · exact Real.sqrt_le_one.2 (sum_integral_norm_apply_sq_le_one ν hg)
    _ = M := by ring

/-- **Grothendieck's inequality, measure form**, with an abstract constant. Let `K` and `L` be
nonempty compact Hausdorff spaces and `B` a bilinear form on `C(K, 𝕜) × C(L, 𝕜)`. Then
`‖∑ i, B (f i) (g i)‖ ≤ M` for all finite families `f i` and `g i` with square functions
`∑ i, ‖f i x‖ ^ 2` and `∑ i, ‖g i y‖ ^ 2` bounded by one if and only if there are regular Borel
probability measures `μ` on `K` and `ν` on `L` with
`‖B f g‖ ≤ M * √(∫ ‖f x‖ ^ 2 dμ) * √(∫ ‖g y‖ ^ 2 dν)` for all `f` and `g`, that is, `B` is
bounded by `M` for the norms of `L²(μ)` and `L²(ν)`. -/
theorem forall_norm_sum_apply_apply_le_iff_exists_isProbabilityMeasure [T2Space K] [T2Space L]
    [Nonempty K] [Nonempty L] (B : C(K, 𝕜) →ₗ[𝕜] C(L, 𝕜) →ₗ[𝕜] 𝕜) (M : ℝ) :
    (∀ (n : ℕ) (f : Fin n → C(K, 𝕜)) (g : Fin n → C(L, 𝕜)), (∀ x, ∑ i, ‖f i x‖ ^ 2 ≤ 1) →
      (∀ y, ∑ i, ‖g i y‖ ^ 2 ≤ 1) → ‖∑ i, B (f i) (g i)‖ ≤ M) ↔
      ∃ (μ : Measure K) (ν : Measure L), IsProbabilityMeasure μ ∧ μ.Regular ∧
        IsProbabilityMeasure ν ∧ ν.Regular ∧
        ∀ f g, ‖B f g‖ ≤ M * √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ y, ‖g y‖ ^ 2 ∂ν) := by
  refine ⟨fun hB ↦ ?_, fun ⟨_, _, _, _, _, _, h⟩ _ _ _ hf hg ↦
    norm_sum_apply_apply_le_of_isProbabilityMeasure B h hf hg⟩
  have hM : 0 ≤ M := by simpa using hB 0 Fin.elim0 Fin.elim0 (by simp) (by simp)
  obtain ⟨μ, ν, hμ, hμr, hν, hνr, h⟩ := exists_isProbabilityMeasure_re_apply_apply_le B hB
  exact ⟨μ, ν, hμ, hμr, hν, hνr, norm_apply_apply_le_of_forall_re_le B hM h⟩

/-- **Grothendieck's inequality, measure form**, over an `RCLike` field with constant
`κ_𝕜 = 16`. Let `K` and `L` be nonempty compact Hausdorff spaces and `B` a bilinear form on
`C(K, 𝕜) × C(L, 𝕜)` with `‖B f g‖ ≤ C * ‖f‖ * ‖g‖`, such as a continuous bilinear form with
`C = ‖B‖`. There are regular Borel probability measures `μ` on `K` and `ν` on `L` with
`‖B f g‖ ≤ 16 * C * √(∫ ‖f x‖ ^ 2 dμ) * √(∫ ‖g y‖ ^ 2 dν)` for all `f` and `g`. Over `ℝ`,
`LinearMap.exists_isProbabilityMeasure_abs_apply_apply_le_eight_mul` gives the constant `8`. -/
theorem exists_isProbabilityMeasure_norm_apply_apply_le_sixteen_mul [T2Space K] [T2Space L]
    [Nonempty K] [Nonempty L] (B : C(K, 𝕜) →ₗ[𝕜] C(L, 𝕜) →ₗ[𝕜] 𝕜) {C : ℝ}
    (hB : ∀ f g, ‖B f g‖ ≤ C * ‖f‖ * ‖g‖) :
    ∃ (μ : Measure K) (ν : Measure L), IsProbabilityMeasure μ ∧ μ.Regular ∧
      IsProbabilityMeasure ν ∧ ν.Regular ∧
      ∀ f g, ‖B f g‖ ≤ 16 * C * √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ y, ‖g y‖ ^ 2 ∂ν) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hB 1 1)
  exact (forall_norm_sum_apply_apply_le_iff_exists_isProbabilityMeasure B _).1
    fun _ _ _ hf hg ↦ B.norm_sum_apply_apply_le_sixteen_mul hC hB hf hg

/-- **Grothendieck's inequality, measure form**, for real scalars with constant `κ_ℝ = 8`. Let
`K` and `L` be nonempty compact Hausdorff spaces and `B` a bilinear form on `C(K, ℝ) × C(L, ℝ)`
with `|B f g| ≤ C * ‖f‖ * ‖g‖`. There are regular Borel probability measures `μ` on `K` and `ν`
on `L` with `|B f g| ≤ 8 * C * √(∫ f x ^ 2 dμ) * √(∫ g y ^ 2 dν)` for all `f` and `g`. -/
theorem exists_isProbabilityMeasure_abs_apply_apply_le_eight_mul [T2Space K] [T2Space L]
    [Nonempty K] [Nonempty L] (B : C(K, ℝ) →ₗ[ℝ] C(L, ℝ) →ₗ[ℝ] ℝ) {C : ℝ}
    (hB : ∀ f g, |B f g| ≤ C * ‖f‖ * ‖g‖) :
    ∃ (μ : Measure K) (ν : Measure L), IsProbabilityMeasure μ ∧ μ.Regular ∧
      IsProbabilityMeasure ν ∧ ν.Regular ∧
      ∀ f g, |B f g| ≤ 8 * C * √(∫ x, f x ^ 2 ∂μ) * √(∫ y, g y ^ 2 ∂ν) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hB 1 1)
  obtain ⟨μ, ν, hμ, hμr, hν, hνr, h⟩ :=
    (forall_norm_sum_apply_apply_le_iff_exists_isProbabilityMeasure B (8 * C)).1
      fun _ _ _ hf hg ↦ by
        simpa only [Real.norm_eq_abs] using B.abs_sum_apply_apply_le_eight_mul hC hB
          (by simpa only [Real.norm_eq_abs, sq_abs] using hf)
          (by simpa only [Real.norm_eq_abs, sq_abs] using hg)
  exact ⟨μ, ν, hμ, hμr, hν, hνr, fun f g ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using h f g⟩

end Measure

end LinearMap

