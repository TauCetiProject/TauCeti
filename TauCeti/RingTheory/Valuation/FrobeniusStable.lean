/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Fintype.Order

/-!
# Finitely generated Frobenius-stable lattices are integral

Let `v` be a valuation on a commutative ring `K` with ring of integers `O`, and let `σ` be a map
from `K` to `K` that raises each valuation to a power `q > 1`, for instance the `q`-power map. Let
`φ` be the operator `x ↦ A σ(x)` on `K ^ n` for a matrix `A ∈ GL_n(O)`, so that `O ^ n` is a
`φ`-stable lattice on which `φ` has slope zero. Then each finitely generated `O`-submodule `N` that
`φ` maps into itself lies in `O ^ n`: since `A` is invertible over `O`, the operator `φ` raises the
maximum of the valuations of the coordinates to the power `q`, so this maximum cannot be larger
than `1` on `N`.

So `O ^ n` contains each finitely generated `φ`-stable lattice. This is the step modulo `p` in the
proof that a stable lattice in a `(φ, Γ)`-module lies in its positive part.

"Finitely generated" cannot be replaced by "bounded": for a valuation of rank two, the powers of an
element with valuation larger than `1` can be bounded.

## Main results

* `Valuation.le_one_of_mem_of_mulVec_mem`: the statement for a map `σ` with `v (σ x) = v x ^ q`.
* `Valuation.le_one_of_mem_of_mulVec_iterateFrobenius_mem`: the case of a power of the Frobenius.

## References

* J.-M. Fontaine, *Représentations p-adiques des corps locaux I*, The Grothendieck Festschrift II,
  Progr. Math. 87 (1990), §B.1.
-/

public section

open Matrix

namespace Valuation

variable {K Γ₀ ι : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  [Fintype ι]

/-- A matrix with integral entries does not raise a bound of the valuations of the coordinates. -/
theorem map_mulVec_le {κ : Type*} (B : Matrix κ ι v.integer) {y : ι → K} {m : Γ₀}
    (hy : ∀ j, v (y j) ≤ m) (i : κ) : v ((B.map v.integer.subtype *ᵥ y) i) ≤ m := by
  refine v.map_sum_le fun j _ ↦ ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (B i j).property).trans (hy j)

omit [Fintype ι] in
/-- The valuations of the coordinates of the vectors of a finitely generated nonzero submodule have
a maximum. -/
private theorem exists_isGreatest_of_fg [Finite ι] {N : Submodule v.integer (ι → K)} (hN : N.FG)
    {x : ι → K} (hx : x ∈ N) {i : ι} (hxi : v (x i) ≠ 0) :
    ∃ y ∈ N, ∃ j, ∀ z ∈ N, ∀ k, v (z k) ≤ v (y j) := by
  obtain ⟨n, s, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hN
  have : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hx
    exact hxi (by rw [hx, Pi.zero_apply, map_zero])
  have : Nonempty ι := ⟨i⟩
  obtain ⟨⟨a, j⟩, h⟩ := Finite.exists_max fun c : Fin n × ι ↦ v (s c.1 c.2)
  refine ⟨s a, Submodule.subset_span ⟨a, rfl⟩, j, fun z hz ↦ ?_⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b, rfl⟩ := hz
    exact fun k ↦ h (b, k)
  | zero => simp
  | add z w _ _ hz hw => exact fun k ↦ v.map_add_le (hz k) (hw k)
  | smul c z _ hz =>
    intro k
    rw [Pi.smul_apply, Subring.smul_def, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le c.property).trans (hz k)

variable [DecidableEq ι]

/-- **A finitely generated stable lattice is integral.** Let `σ` raise valuations to the power
`q > 1`, and let `A ∈ GL_n(O)`. If a finitely generated `O`-submodule `N` of `K ^ n` is stable under
`x ↦ A σ(x)`, then the coordinates of the vectors in `N` are integral. -/
theorem le_one_of_mem_of_mulVec_mem {σ : K → K} {q : ℕ} (hq : 1 < q)
    (hσ : ∀ x, v (σ x) = v x ^ q) (A : GL ι v.integer) {N : Submodule v.integer (ι → K)}
    (hN : N.FG) (hstable : ∀ x ∈ N, A.val.map v.integer.subtype *ᵥ (σ ∘ x) ∈ N) {x : ι → K}
    (hx : x ∈ N) (i : ι) : v (x i) ≤ 1 := by
  by_contra! hxi
  obtain ⟨y, hy, j, hmax⟩ := v.exists_isGreatest_of_fg hN hx (zero_lt_one.trans hxi).ne'
  have h1 : 1 < v (y j) := hxi.trans_le (hmax x hx i)
  -- The vector `σ(y)` is the image of `φ(y) ∈ N` under the integral matrix `A⁻¹`.
  have hinv :
      A⁻¹.val.map v.integer.subtype *ᵥ (A.val.map v.integer.subtype *ᵥ (σ ∘ y)) = σ ∘ y := by
    rw [mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  have hle := v.map_mulVec_le A⁻¹.val (hmax _ (hstable y hy)) j
  rw [hinv, Function.comp_apply, hσ] at hle
  exact hle.not_gt (lt_self_pow₀ h1 hq)

/-- A finitely generated submodule of `K ^ n` that is stable under the operator
`x ↦ A (x_i ^ (p ^ k))_i`, with `A ∈ GL_n(O)` and `k ≠ 0`, consists of integral vectors. -/
theorem le_one_of_mem_of_mulVec_iterateFrobenius_mem (p : ℕ) [Fact p.Prime] [CharP K p] {k : ℕ}
    (hk : k ≠ 0) (A : GL ι v.integer) {N : Submodule v.integer (ι → K)} (hN : N.FG)
    (hstable : ∀ x ∈ N, A.val.map v.integer.subtype *ᵥ (iterateFrobenius K p k ∘ x) ∈ N)
    {x : ι → K} (hx : x ∈ N) (i : ι) : v (x i) ≤ 1 :=
  v.le_one_of_mem_of_mulVec_mem (Nat.one_lt_pow hk (Fact.out : p.Prime).one_lt)
    (fun x ↦ by rw [iterateFrobenius_def, map_pow]) A hN hstable hx i

end Valuation
