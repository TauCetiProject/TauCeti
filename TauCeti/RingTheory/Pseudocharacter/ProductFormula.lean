/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Pseudocharacter.Basic
import TauCeti.Data.Fin.Extend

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

The proofs use only that `T(ab) = T(ba)` and that the alternating cycle sums in `d + 1` variables
vanish. So the formulas are proved for functions `T` on a monoid with these two properties, and then
stated for pseudocharacters.

## Main declarations

* `TauCeti.map_mul_cycleSum`: the case `n = 1`, which is the vanishing of the cycle sums in `d + 1`
  variables solved for `T(a) S_d(y)`.
* `TauCeti.cycleSum_mul_cycleSum`: the formula for `S_n(x) S_d(y)`.
* `TauCeti.cycleSum_mul_cycleSum_eq_sum_perm`: the case `n = d`, as a sum over permutations.
* `TauCeti.cycleSum_const_mul_cycleSum_const`: the diagonal case.
* `TauCeti.IsPseudocharacter.map_mul_cycleSum`, `TauCeti.IsPseudocharacter.cycleSum_mul_cycleSum`,
  `TauCeti.IsPseudocharacter.cycleSum_mul_cycleSum_eq_sum_perm`,
  `TauCeti.IsPseudocharacter.cycleSum_const_mul_cycleSum_const`: the same for pseudocharacters.

## References

* A. Ophir, [*On the relation between pseudocharacters and Chenevier's
  determinants*](https://arxiv.org/abs/2402.18034), Proposition 1.3 and Theorem 2.9. Ophir's product
  formula is for all central functions, and is a sum over partial bijections; for a pseudocharacter
  the terms with an unmatched entry of `x` vanish when `y` has `d` entries, and the sum over
  injections remains.
-/

public section

open Function Equiv

namespace TauCeti

section Monoid

variable {A R : Type*} [CommRing A] [Monoid R] {T : R → A} {d n : ℕ}

/-- The identity `cycleSum T = 0` in `d + 1` variables, solved for the product of `T(a)` with the
alternating cycle sum of a `d`-tuple `y`: the product is the sum over `i` of the cycle sums of `y`
with its `i`-th entry multiplied on the left by `a`. -/
theorem map_mul_cycleSum (hT : ∀ a b, T (a * b) = T (b * a))
    (h0 : ∀ x : Fin (d + 1) → R, cycleSum T x = 0) (a : R) (y : Fin d → R) :
    T a * cycleSum T y = ∑ i, cycleSum T (update y i (a * y i)) :=
  sub_eq_zero.mp ((cycleSum_cons hT a y).symm.trans (h0 _))

/-- **The product formula.** Let `T` be a function on a monoid with `T(ab) = T(ba)` whose
alternating cycle sums in `d + 1` variables vanish. For an `n`-tuple `x` and a `d`-tuple `y`, the
product of the alternating cycle sums of `x` and `y` is the sum, over the injections `f` of the
indices of `x` into those of `y`, of the cycle sums of the tuple obtained from `y` by multiplying
each entry `y (f i)` on the left by `x i`. -/
theorem cycleSum_mul_cycleSum (hT : ∀ a b, T (a * b) = T (b * a))
    (h0 : ∀ x : Fin (d + 1) → R, cycleSum T x = 0) (x : Fin n → R) (y : Fin d → R) :
    cycleSum T x * cycleSum T y =
      ∑ f : Fin n ↪ Fin d, cycleSum T (extend f x 1 * y) := by
  classical
  induction n with
  | zero => simp [Function.extend_of_isEmpty]
  | succ n ih =>
    obtain ⟨a, x, rfl⟩ := Fin.exists_cons x
    -- An injection of `n + 1` indices is one of the last `n` and a value it does not take.
    rw [cycleSum_cons hT, sub_mul, mul_assoc, ih, Finset.sum_mul, Finset.mul_sum,
      ← (Equiv.embeddingFinSucc n (Fin d)).symm.sum_comp, Fintype.sum_sigma]
    simp only [ih]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    set v := extend f x 1 * y with hv
    -- Multiplying one value of `extend f x 1` by `a` multiplies the same entry of `v` by `a`.
    have hupd (i : Fin d) : update (extend f x 1) i (a * extend f x 1 i) * y =
        update v i (a * v i) := by
      rw [hv, Pi.mul_apply, ← mul_assoc, update_mul, update_eq_self]
    have hmem (k : Fin n) : extend f (update x k (a * x k)) 1 * y =
        update v (f k) (a * v (f k)) := by
      rw [f.injective.extend_update, ← hupd, f.injective.extend_apply]
    have hnotMem (i : {i // i ∉ Set.range f}) :
        extend ((Equiv.embeddingFinSucc n (Fin d)).symm ⟨f, i⟩) (Fin.cons a x) 1 * y =
          update v i (a * v i) := by
      set g := (Equiv.embeddingFinSucc n (Fin d)).symm ⟨f, i⟩
      have hg : ⇑g = Fin.cons i.val f := Equiv.coe_embeddingFinSucc_symm _
      have hgf : g ∘ Fin.succ = f := by ext; simp [hg]
      have hg1 : extend g (Fin.cons 1 x) 1 = extend f x 1 := by
        rw [← hgf, (Fin.succ_injective n).extend_comp g.injective, Pi.one_comp, Fin.extend_succ,
          Pi.one_apply]
      rw [← Fin.update_cons_zero (α := fun _ ↦ R) 1 x a, g.injective.extend_update, hg1, ← hupd,
        extend_apply' _ _ _ i.property, Pi.one_apply, mul_one, hg, Fin.cons_zero]
    simp only [hmem, hnotMem]
    rw [map_mul_cycleSum hT h0, sub_eq_iff_eq_add', ← Fintype.sum_subtype_add_sum_subtype
      (· ∈ Set.range f)]
    congr 1
    convert ((Equiv.ofInjective f f.injective).sum_comp fun i : Set.range f ↦
      cycleSum T (update v i (a * v i))).symm
    simp

/-- **The product formula in equal lengths.** For `T` with `T(ab) = T(ba)` whose alternating cycle
sums in `d + 1` variables vanish and `d`-tuples `x` and `y`, the product of the alternating cycle
sums is the sum over the permutations `σ` of the cycle sums of the tuples `(x (σ i) * y i)ᵢ`. -/
theorem cycleSum_mul_cycleSum_eq_sum_perm (hT : ∀ a b, T (a * b) = T (b * a))
    (h0 : ∀ x : Fin (d + 1) → R, cycleSum T x = 0) (x y : Fin d → R) :
    cycleSum T x * cycleSum T y = ∑ σ : Perm (Fin d), cycleSum T (x ∘ σ * y) := by
  rw [cycleSum_mul_cycleSum hT h0]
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
theorem cycleSum_const_mul_cycleSum_const (hT : ∀ a b, T (a * b) = T (b * a))
    (h0 : ∀ x : Fin (d + 1) → R, cycleSum T x = 0) (x y : R) :
    cycleSum T (fun _ : Fin d ↦ x) * cycleSum T (fun _ : Fin d ↦ y) =
      d.factorial * cycleSum T fun _ : Fin d ↦ x * y := by
  have h (σ : Perm (Fin d)) :
      (fun _ : Fin d ↦ x) ∘ σ * (fun _ ↦ y) = fun _ ↦ x * y := by
    ext
    simp
  simp [cycleSum_mul_cycleSum_eq_sum_perm hT h0, h, Fintype.card_perm]

end Monoid

namespace IsPseudocharacter

variable {A R : Type*} [CommRing A] [Semiring R] [Module A R] {T : R →ₗ[A] A} {d n : ℕ}
  (hT : IsPseudocharacter T d)
include hT

/-- The pseudocharacter identity in `d + 1` variables, solved for the product of `T(a)` with the
alternating cycle sum of a `d`-tuple: `TauCeti.map_mul_cycleSum` for a pseudocharacter. -/
theorem map_mul_cycleSum (a : R) (y : Fin d → R) :
    T a * cycleSum T y = ∑ i, cycleSum T (update y i (a * y i)) :=
  TauCeti.map_mul_cycleSum hT.map_mul_comm hT.cycleSum_eq_zero a y

/-- The product formula `TauCeti.cycleSum_mul_cycleSum` for a `d`-dimensional pseudocharacter. -/
theorem cycleSum_mul_cycleSum (x : Fin n → R) (y : Fin d → R) :
    cycleSum T x * cycleSum T y =
      ∑ f : Fin n ↪ Fin d, cycleSum T (extend f x 1 * y) :=
  TauCeti.cycleSum_mul_cycleSum hT.map_mul_comm hT.cycleSum_eq_zero x y

/-- The product formula in equal lengths, `TauCeti.cycleSum_mul_cycleSum_eq_sum_perm`, for a
`d`-dimensional pseudocharacter (Ophir, Proposition 1.3). -/
theorem cycleSum_mul_cycleSum_eq_sum_perm (x y : Fin d → R) :
    cycleSum T x * cycleSum T y = ∑ σ : Perm (Fin d), cycleSum T (x ∘ σ * y) :=
  TauCeti.cycleSum_mul_cycleSum_eq_sum_perm hT.map_mul_comm hT.cycleSum_eq_zero x y

/-- For a `d`-dimensional pseudocharacter `T`, the function `x ↦ cycleSum T (x, …, x)` in `d`
entries is multiplicative up to the factor `d!`. -/
theorem cycleSum_const_mul_cycleSum_const (x y : R) :
    cycleSum T (fun _ : Fin d ↦ x) * cycleSum T (fun _ : Fin d ↦ y) =
      d.factorial * cycleSum T fun _ : Fin d ↦ x * y :=
  TauCeti.cycleSum_const_mul_cycleSum_const hT.map_mul_comm hT.cycleSum_eq_zero x y

end IsPseudocharacter

end TauCeti
