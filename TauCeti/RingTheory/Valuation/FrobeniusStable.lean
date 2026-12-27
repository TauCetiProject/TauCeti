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

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.Valuation.Integers

/-!
# Finitely generated Frobenius-stable lattices are integral

Let `v` be a valuation on a commutative ring `K` with ring of integers `O`, and let `σ` be a map
from `K` to `K` that raises each valuation to a power `q > 1`, for instance the `q`-power map. Let
`φ` be the operator `x ↦ A σ(x)` on `K ^ n` for a matrix `A ∈ GL_n(O)`, so that `O ^ n` is a
`φ`-stable lattice on which `φ` has slope zero. Let `R` be a ring whose image in `K` lies in `O`,
for instance `O` itself. Then each finitely generated `R`-submodule `N` that `φ` maps into itself
lies in `O ^ n`: since `A` is invertible over `O`, the operator `φ` raises the maximum of the
valuations of the coordinates to the power `q`, so this maximum cannot be larger than `1` on `N`.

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
  [Fintype ι] {R : Type*} [CommRing R] [Algebra R K]

/-- A matrix with integral entries does not raise a bound of the valuations of the coordinates. -/
theorem map_mulVec_le {κ : Type*} (B : Matrix κ ι v.integer) {y : ι → K} {m : Γ₀}
    (hy : ∀ j, v (y j) ≤ m) (i : κ) : v ((B.map v.integer.subtype *ᵥ y) i) ≤ m := by
  rw [mulVec_apply_eq_sum, ← mem_leSubmodule_iff]
  refine (v.leSubmodule m).sum_mem fun j _ ↦ ?_
  rw [Matrix.map_apply, Subring.subtype_apply, ← smul_eq_mul, ← Subring.smul_def]
  exact (v.leSubmodule m).smul_mem (B i j) (mem_leSubmodule_iff.2 (hy j))

variable [DecidableEq ι]

/-- **A finitely generated stable lattice is integral.** Let `σ` raise valuations to the power
`q > 1`, and let `A ∈ GL_n(O)`. Let `R` be a ring whose image in `K` is integral, for instance `O`
itself. If a finitely generated `R`-submodule `N` of `K ^ n` is stable under `x ↦ A σ(x)`, then the
coordinates of the vectors in `N` are integral. -/
theorem le_one_of_mem_of_mulVec_mem {σ : K → K} {q : ℕ} (hq : 1 < q)
    (hσ : ∀ x, v (σ x) = v x ^ q) (A : GL ι v.integer) (hR : ∀ r, v (algebraMap R K r) ≤ 1)
    {N : Submodule R (ι → K)} (hN : N.FG)
    (hstable : ∀ x ∈ N, A.val.map v.integer.subtype *ᵥ (σ ∘ x) ∈ N) {x : ι → K} (hx : x ∈ N)
    (i : ι) : v (x i) ≤ 1 := by
  by_contra! hxi
  have : Nonempty ι := ⟨i⟩
  obtain ⟨y, hy, j, hmax⟩ := v.exists_forall_mem_le_of_fg hR hN
  have h1 : 1 < v (y j) := hxi.trans_le (hmax x hx i)
  -- The vector `σ(y)` is the image of `φ(y) ∈ N` under the integral matrix `A⁻¹`.
  have hle := v.map_mulVec_le A.val⁻¹ (hmax _ (hstable y hy)) j
  rw [GeneralLinearGroup.coe_map_inv_mulVec_map_mulVec, Function.comp_apply, hσ] at hle
  exact hle.not_gt (lt_self_pow₀ h1 hq)

/-- Let `R` be a ring whose image in `K` is integral. A finitely generated `R`-submodule of `K ^ n`
that is stable under the operator `x ↦ A (x_i ^ (p ^ k))_i`, with `A ∈ GL_n(O)` and `k ≠ 0`,
consists of integral vectors. -/
theorem le_one_of_mem_of_mulVec_iterateFrobenius_mem (p : ℕ) [Fact p.Prime] [CharP K p] {k : ℕ}
    (hk : k ≠ 0) (A : GL ι v.integer) (hR : ∀ r, v (algebraMap R K r) ≤ 1)
    {N : Submodule R (ι → K)} (hN : N.FG)
    (hstable : ∀ x ∈ N, A.val.map v.integer.subtype *ᵥ (iterateFrobenius K p k ∘ x) ∈ N)
    {x : ι → K} (hx : x ∈ N) (i : ι) : v (x i) ≤ 1 :=
  v.le_one_of_mem_of_mulVec_mem (Nat.one_lt_pow hk (Fact.out : p.Prime).one_lt)
    (fun x ↦ by rw [iterateFrobenius_def, map_pow]) A hR hN hstable hx i

end Valuation
