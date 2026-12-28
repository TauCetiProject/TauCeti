/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Pseudocharacter.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The product formula for pseudocharacters

Let `T` be a `d`-dimensional pseudocharacter on `R` and write `S_n(x)` for the alternating cycle sum
`TauCeti.cycleSum T x` of a tuple `x ∈ Rⁿ`. The product `S_d(x) S_d(y)` for `x, y ∈ R^d` is the sum
of the `S_d(x_{σ(1)} y₁, …, x_{σ(d)} y_d)` over the permutations `σ` of the indices. On the diagonal
this says that `S_d(x, …, x) S_d(y, …, y) = d! S_d(xy, …, xy)`, so if `d!` is invertible then
`x ↦ S_d(x, …, x) / d!` is multiplicative. This is how a pseudocharacter gives a determinant.

More generally `S_n(x) S_d(y)`, for `x ∈ Rⁿ` and `y ∈ R^d`, is a sum over the injections `f` of the
`n` indices of `x` into the `d` indices of `y`: the term of `f` is `S_d` of the tuple obtained from
`y` by multiplying the entry at `f(i)` on the left by `xᵢ`. The formulas hold over any commutative
ring, with no hypothesis on `d!`.

## Main declarations

* `TauCeti.IsPseudocharacter.map_mul_cycleSum`: the case `n = 1`, which is the pseudocharacter
  identity solved for `T(a) S_d(y)`.
* `TauCeti.IsPseudocharacter.cycleSum_mul_cycleSum`: the formula for `S_n(x) S_d(y)`.
* `TauCeti.IsPseudocharacter.cycleSum_mul_cycleSum_eq_sum_perm`: the case `n = d`, as a sum over
  permutations.
* `TauCeti.IsPseudocharacter.cycleSum_const_mul_cycleSum_const`: the diagonal case.

## References

* A. Ophir, [*On the relation between pseudocharacters and Chenevier's
  determinants*](https://arxiv.org/abs/2402.18034), Proposition 1.3 and Theorem 2.9. Ophir's product
  formula is for all central functions, and is a sum over partial bijections; for a pseudocharacter
  the terms with an unmatched entry of `x` vanish when `y` has `d` entries, and the sum over
  injections remains.
-/

public section

open Function Equiv

namespace TauCeti.IsPseudocharacter

variable {A R : Type*} [CommRing A] [Semiring R] [Module A R] {T : R →ₗ[A] A} {d n : ℕ}
  (hT : IsPseudocharacter T d)
include hT

/-- The pseudocharacter identity in `d + 1` variables, solved for the product of `T(a)` with the
alternating cycle sum of a `d`-tuple `y`: the product is the sum over `i` of the cycle sums of `y`
with its `i`-th entry multiplied on the left by `a`. -/
theorem map_mul_cycleSum (a : R) (y : Fin d → R) :
    T a * cycleSum T y = ∑ i, cycleSum T (update y i (a * y i)) :=
  sub_eq_zero.mp ((cycleSum_cons hT.map_mul_comm a y).symm.trans (hT.cycleSum_eq_zero _))

/-- **The product formula.** For a `d`-dimensional pseudocharacter `T`, an `n`-tuple `x` and a
`d`-tuple `y`, the product of the alternating cycle sums of `x` and `y` is the sum, over the
injections `f` of the indices of `x` into those of `y`, of the cycle sums of the tuple obtained
from `y` by multiplying each entry `y (f i)` on the left by `x i`. -/
theorem cycleSum_mul_cycleSum (x : Fin n → R) (y : Fin d → R) :
    cycleSum T x * cycleSum T y =
      ∑ f : Fin n ↪ Fin d, cycleSum T (extend f x 1 * y) := by
  classical
  induction n with
  | zero =>
    have h (f : Fin 0 ↪ Fin d) : extend f x 1 * y = y := by
      ext i
      simp [extend_apply']
    simp [h]
  | succ n ih =>
    obtain ⟨a, x, rfl⟩ : ∃ a x', x = Fin.cons a x' := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    -- An injection of `n + 1` indices is one of the last `n` and a value it does not take.
    rw [cycleSum_cons hT.map_mul_comm, sub_mul, mul_assoc, ih, Finset.sum_mul, Finset.mul_sum,
      ← (Equiv.embeddingFinSucc n (Fin d)).symm.sum_comp, Fintype.sum_sigma]
    simp only [ih]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    set v := extend f x 1 * y with hv
    have hmem (k : Fin n) : extend f (update x k (a * x k)) 1 * y =
        update v (f k) (a * v (f k)) := by
      rw [f.injective.extend_update]
      ext i
      obtain rfl | hi := eq_or_ne i (f k) <;> simp [f.injective.extend_apply, mul_assoc, *]
    have hnotMem (i : {i // i ∉ Set.range f}) :
        extend ((Equiv.embeddingFinSucc n (Fin d)).symm ⟨f, i⟩) (Fin.cons a x) 1 * y =
          update v i (a * v i) := by
      set g := (Equiv.embeddingFinSucc n (Fin d)).symm ⟨f, i⟩
      have hg : ⇑g = Fin.cons i.val f := Equiv.coe_embeddingFinSucc_symm _
      have hg0 : g 0 = i := by simp [hg]
      have hgs (k : Fin n) : g k.succ = f k := by simp [hg]
      ext j
      obtain ⟨k, rfl⟩ | hj := em (∃ k, g k = j)
      · cases k using Fin.cases with
        | zero =>
          rw [Pi.mul_apply, g.injective.extend_apply, hg0, update_self]
          simp [hv, extend_apply' _ _ _ i.property]
        | succ k =>
          have hne : f k ≠ i := fun h ↦ i.property ⟨k, h⟩
          rw [Pi.mul_apply, g.injective.extend_apply, hgs, update_of_ne hne]
          simp [hv, f.injective.extend_apply]
      · have hj' : ¬∃ k, f k = j := fun ⟨k, hk⟩ ↦ hj ⟨k.succ, (hgs k).trans hk⟩
        rw [Pi.mul_apply, extend_apply' _ _ _ hj, update_of_ne fun h ↦ hj ⟨0, hg0.trans h.symm⟩]
        simp [hv, extend_apply' _ _ _ hj']
    simp only [hmem, hnotMem]
    rw [hT.map_mul_cycleSum, sub_eq_iff_eq_add', ← Fintype.sum_subtype_add_sum_subtype
      (· ∈ Set.range f)]
    congr 1
    convert ((Equiv.ofInjective f f.injective).sum_comp fun i : Set.range f ↦
      cycleSum T (update v i (a * v i))).symm
    simp

/-- **The product formula in equal lengths** (Ophir, Proposition 1.3): for a `d`-dimensional
pseudocharacter `T` and `d`-tuples `x` and `y`, the product of the alternating cycle sums is the sum
over the permutations `σ` of the cycle sums of the tuples `(x (σ i) * y i)ᵢ`. -/
theorem cycleSum_mul_cycleSum_eq_sum_perm (x y : Fin d → R) :
    cycleSum T x * cycleSum T y = ∑ σ : Perm (Fin d), cycleSum T (x ∘ σ * y) := by
  rw [hT.cycleSum_mul_cycleSum]
  refine (Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.embeddingEquivOfFinite (Fin d)).symm)
    _ _ fun σ ↦ ?_).symm
  have h : ⇑((Equiv.embeddingEquivOfFinite (Fin d)).symm σ⁻¹) = σ⁻¹ := by
    ext i
    simp
  rw [Equiv.trans_apply, Equiv.inv_apply, h]
  congr 2
  ext i
  simp

/-- On the diagonal, the product formula says that `x ↦ cycleSum T (x, …, x)` is multiplicative up
to the factor `d!`. -/
theorem cycleSum_const_mul_cycleSum_const (x y : R) :
    cycleSum T (fun _ : Fin d ↦ x) * cycleSum T (fun _ : Fin d ↦ y) =
      d.factorial * cycleSum T fun _ : Fin d ↦ x * y := by
  have h (σ : Perm (Fin d)) :
      (fun _ : Fin d ↦ x) ∘ σ * (fun _ ↦ y) = fun _ ↦ x * y := by
    ext
    simp
  simp [hT.cycleSum_mul_cycleSum_eq_sum_perm, h, Fintype.card_perm]

/-- The alternating cycle sum of a `d`-dimensional pseudocharacter at `(1, …, 1) ∈ R^d` is `d!`. -/
@[simp]
theorem cycleSum_one : cycleSum T (1 : Fin d → R) = d.factorial := by
  rw [TauCeti.cycleSum_one, hT.map_one, ← Nat.descFactorial_self,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i hi ↦ (Nat.cast_sub (Finset.mem_range.mp hi).le).symm

end TauCeti.IsPseudocharacter
