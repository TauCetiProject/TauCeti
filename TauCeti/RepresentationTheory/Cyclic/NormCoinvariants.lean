/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The norm of an endomorphism on its coinvariants

Let `A` be an abelian group, `τ` an endomorphism of `A` with `τ ^ d = 1`, and
`N = 1 + τ + ⋯ + τ ^ (d - 1)` its norm. The coinvariants of `τ` are the quotient of `A` by the
range of `1 - τ`. The norm `N` factors through the coinvariants and takes values in the fixed
vectors of `τ`. When `A` is torsion free, a class in the coinvariants has norm zero exactly when it
is a torsion class, and the norm zero classes are killed by `d`. Since `d` is invertible in a
rational vector space, the rational average `x ↦ N x / d` on a lattice has the same kernel as `N`,
so it loses exactly the torsion classes of the coinvariants.

## Main results

* `Module.End.mkQ_range_one_sub_pow_apply`: `τ` acts trivially on the coinvariants.
* `Module.End.mkQ_range_one_sub_sum_pow_apply`: the class of `N x` is `d` times the class of `x`.
* `Module.End.apply_sum_pow_apply_of_pow_eq_one`: `N x` is fixed by `τ` when `τ ^ d = 1`.
* `Module.End.sum_pow_apply_eq_zero_iff`: when `A` is torsion free and `τ ^ d = 1` with `d ≠ 0`,
  `N x = 0` exactly when the class of `x` in the coinvariants has finite order.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021).
-/

public section

namespace Module.End

variable {A : Type*} [AddCommGroup A] (τ : Module.End ℤ A) (d : ℕ)

/-- The endomorphism `τ` acts trivially on the quotient of `A` by the range of `1 - τ`. -/
theorem mkQ_range_one_sub_pow_apply (i : ℕ) (x : A) :
    (LinearMap.range (1 - τ)).mkQ ((τ ^ i) x) = (LinearMap.range (1 - τ)).mkQ x := by
  have h := LinearMap.congr_fun (mul_neg_geom_sum τ i) x
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply]
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  refine LinearMap.mem_range.2 ⟨(∑ j ∈ Finset.range i, τ ^ j) x, ?_⟩
  simpa using h

/-- In the quotient of `A` by the range of `1 - τ`, the class of `x + τ x + ⋯ + τ ^ (d - 1) x`
is `d` times the class of `x`. -/
theorem mkQ_range_one_sub_sum_pow_apply (x : A) :
    (LinearMap.range (1 - τ)).mkQ (∑ i ∈ Finset.range d, (τ ^ i) x)
      = d • (LinearMap.range (1 - τ)).mkQ x := by
  rw [map_sum, Finset.sum_congr rfl (fun i _ => mkQ_range_one_sub_pow_apply τ i x),
    Finset.sum_const, Finset.card_range]

/-- If `τ ^ d = 1`, then the sum `x + τ x + ⋯ + τ ^ (d - 1) x` is fixed by `τ`. -/
theorem apply_sum_pow_apply_of_pow_eq_one (hτ : τ ^ d = 1) (x : A) :
    τ (∑ i ∈ Finset.range d, (τ ^ i) x) = ∑ i ∈ Finset.range d, (τ ^ i) x := by
  have h := LinearMap.congr_fun (mul_neg_geom_sum τ d) x
  rw [hτ, sub_self] at h
  have h2 :
      (∑ i ∈ Finset.range d, (τ ^ i) x) - τ (∑ i ∈ Finset.range d, (τ ^ i) x) = 0 := by
    rw [← LinearMap.sum_apply]
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.zero_apply] using h
  exact (sub_eq_zero.1 h2).symm

/-- **Torsion classes of the coinvariants.** Let `A` be torsion free and `τ ^ d = 1` with
`d ≠ 0`. Then `x + τ x + ⋯ + τ ^ (d - 1) x = 0` exactly when the class of `x` in the quotient of
`A` by the range of `1 - τ` has finite additive order. -/
theorem sum_pow_apply_eq_zero_iff [IsAddTorsionFree A] (hd : d ≠ 0) (hτ : τ ^ d = 1)
    (x : A) :
    ∑ i ∈ Finset.range d, (τ ^ i) x = 0 ↔
      IsOfFinAddOrder ((LinearMap.range (1 - τ)).mkQ x) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  constructor
  · intro h
    refine ⟨d, Nat.pos_of_ne_zero hd, ?_⟩
    rw [← mkQ_range_one_sub_sum_pow_apply τ d x, h, map_zero]
  · rintro ⟨n, hn, h⟩
    have h' : (LinearMap.range (1 - τ)).mkQ (n • x) = 0 := by rw [map_nsmul]; exact h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h'
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 h'
    have h0 : (∑ i ∈ Finset.range d, τ ^ i) (n • x) = 0 := by
      rw [← hy]
      have hN := LinearMap.congr_fun (geom_sum_mul_neg τ d) y
      rw [hτ, sub_self, mul_apply_eq_comp, LinearMap.zero_apply] at hN
      exact hN
    rw [map_nsmul, LinearMap.sum_apply] at h0
    exact (nsmul_eq_zero_iff_right hn.ne').1 h0

end Module.End
