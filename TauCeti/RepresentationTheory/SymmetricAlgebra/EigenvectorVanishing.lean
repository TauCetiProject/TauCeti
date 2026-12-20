/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.RepresentationTheory.SymmetricAlgebra.OrbitSeparation

/-!
# Homogeneous invariants vanish at scaled eigenvectors

Let a group `G` act linearly on a module `V` over a commutative ring `K` through a representation
`ρ`, and so on the polynomial functions `Sym(V*)` through the contragredient representation
`ρ.dual`. A homogeneous polynomial function `p` of degree `d` that is fixed by an element `g`
vanishes at every eigenvector `v` of `g` with eigenvalue `a` such that `a ^ d - 1` is not a zero
divisor. The reason is that the value of `p` at `g v = a v` equals its value at `v`, and it is also
`a ^ d` times its value at `v`.

If `K` is a domain and only a power `g ^ n` with `n > 0` fixes `p`, the same holds when `a` has
infinite order and `d` is positive, since `v` is an eigenvector of `g ^ n` with eigenvalue `a ^ n`.

## Main results

* `Representation.apply_pow_eq_pow_smul`: an eigenvector of `g` with eigenvalue `a` is an
  eigenvector of `g ^ k` with eigenvalue `a ^ k`.
* `Representation.lift_eval_eq_zero_of_apply_eq_smul`: a homogeneous polynomial function of degree
  `d` fixed by `g` vanishes at an eigenvector of `g` with eigenvalue `a` when `a ^ d - 1` is not a
  zero divisor.
* `Representation.lift_eval_eq_zero_of_pow_fixed`: over a domain, the same when only a positive
  power of `g` fixes the polynomial function, for an eigenvalue of infinite order and `d > 0`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Proposition VIII.2.11.
-/

public section

open TauCeti.SymmetricAlgebra

namespace Representation

/-- If `ρ g` sends `v` to `a • v`, then `ρ (g ^ k)` sends `v` to `a ^ k • v`. -/
theorem apply_pow_eq_pow_smul {K G V : Type*} [CommSemiring K] [Monoid G] [AddCommMonoid V]
    [Module K V] (ρ : Representation K G V) {g : G} {v : V} {a : K} (hv : ρ g v = a • v) (k : ℕ) :
    ρ (g ^ k) v = a ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, map_mul, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, mul_comm]

variable {K G V : Type*} [CommRing K] [Group G] [AddCommMonoid V] [Module K V]
variable (ρ : Representation K G V)

/-- **Homogeneous invariants vanish at a scaled eigenvector.** Let `p` be a homogeneous
polynomial function of degree `d` on `V` that is fixed by `g`. If `g` sends `v` to `a • v` with
`a ^ d - 1` not a zero divisor, then `p` vanishes at `v`. -/
theorem lift_eval_eq_zero_of_apply_eq_smul {p : SymmetricAlgebra K (Module.Dual K V)} {g : G}
    (hg : ρ.dual.symmetricAlgebra g p = p) {v : V} {a : K} (hv : ρ g v = a • v) {d : ℕ}
    (hp : p ∈ homogeneousSubmodule K (Module.Dual K V) d)
    (ha : a ^ d - 1 ∈ nonZeroDivisors K) :
    SymmetricAlgebra.lift (Module.Dual.eval K V v) p = 0 := by
  have h := ρ.lift_eval_symmetricAlgebra_dual g (ρ g v) p
  rw [inv_self_apply, hg] at h
  simp only [hv, map_smul, lift_smul_of_mem_homogeneousSubmodule (hp := hp), smul_eq_mul] at h
  have h' : (a ^ d - 1) * SymmetricAlgebra.lift (Module.Dual.eval K V v) p = 0 := by
    linear_combination h
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff ha).1 h'

/-- **Homogeneous invariants vanish at an eigenvector of a root of a fixing element.** Let `K` be a
domain and `p` a homogeneous polynomial function of positive degree `d` on `V` that is fixed by
`g ^ n` with `n > 0`. If `g` sends `v` to `a • v` with `a` of infinite order, then `p` vanishes at
`v`. -/
theorem lift_eval_eq_zero_of_pow_fixed [IsDomain K] {p : SymmetricAlgebra K (Module.Dual K V)}
    {g : G} {n : ℕ} (hn : 0 < n) (hg : ρ.dual.symmetricAlgebra (g ^ n) p = p) {v : V} {a : K}
    (hv : ρ g v = a • v) {d : ℕ} (hd : 0 < d)
    (hp : p ∈ homogeneousSubmodule K (Module.Dual K V) d) (ha : ¬ IsOfFinOrder a) :
    SymmetricAlgebra.lift (Module.Dual.eval K V v) p = 0 := by
  refine ρ.lift_eval_eq_zero_of_apply_eq_smul hg (ρ.apply_pow_eq_pow_smul hv n) hp
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 fun h ↦ ha ?_))
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n * d, Nat.mul_pos hn hd, by rw [pow_mul, h]⟩

end Representation
