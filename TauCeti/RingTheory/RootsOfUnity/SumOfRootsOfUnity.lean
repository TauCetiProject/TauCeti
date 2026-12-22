/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
# Sums of at most `N` roots of unity

An element `z` of a semiring is a sum of at most `N` roots of unity
(`TauCeti.IsSumOfRootsOfUnity N z`) if it is the sum of a multiset of at most `N` elements of
finite multiplicative order. Equivalently, it is a sum `∑ j, ξ j` over `Fin n`, `n ≤ N`, of
elements of finite order (`TauCeti.isSumOfRootsOfUnity_iff_exists_fin`).

These sums are closed under the operations that keep track of the number of terms: sums add the
bounds (`TauCeti.IsSumOfRootsOfUnity.add`, `TauCeti.IsSumOfRootsOfUnity.sum`), products in a
commutative semiring multiply them (`TauCeti.IsSumOfRootsOfUnity.mul`), and negation and ring
homomorphisms keep them (`TauCeti.IsSumOfRootsOfUnity.neg`, `TauCeti.IsSumOfRootsOfUnity.map`).
The natural number `n` is a sum of `n` roots of unity. In a normed ring with multiplicative norm
a sum of at most `N` roots of unity has norm at most `N` (`TauCeti.IsSumOfRootsOfUnity.norm_le`).

Values of characters of finite groups and character sums are sums of a bounded number of roots
of unity; the bound controls their absolute values (`TauCeti.IsSumOfRootsOfUnity.norm_le`) and
their denominators (`TauCeti.IsSumOfRootsOfUnity.mul_mem_nsmul`).

## Main declarations

* `TauCeti.IsSumOfRootsOfUnity`, `TauCeti.isSumOfRootsOfUnity_iff`,
  `TauCeti.isSumOfRootsOfUnity_iff_exists_fin`.
* `IsOfFinOrder.neg`: the negative of an element of finite order has finite order.
* `TauCeti.IsSumOfRootsOfUnity.add`, `TauCeti.IsSumOfRootsOfUnity.sum`,
  `TauCeti.IsSumOfRootsOfUnity.mul`, `TauCeti.IsSumOfRootsOfUnity.neg`,
  `TauCeti.IsSumOfRootsOfUnity.map`: closure properties.
* `TauCeti.IsSumOfRootsOfUnity.norm_le`: the norm bound.
* `TauCeti.IsSumOfRootsOfUnity.mul_mem_nsmul`: `z * a` is a sum of `N` elements of any set that
  contains `0` and the multiples of `a` by roots of unity.

## References

* Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, descended from https://github.com/lsernau/grh-lean),
  `src/New/Determinant/AuxiliaryForms/PathData.lean` (`New.IsSumOfRootsOfUnity` and its lemmas
  `zero`, `of_isOfFinOrder`, `mono`, `sum`, `mul_mem_nsmul`, `mul_left`).
-/

public section

/-- The negative of an element of finite order has finite order. -/
theorem IsOfFinOrder.neg {M : Type*} [Monoid M] [HasDistribNeg M] {x : M}
    (hx : IsOfFinOrder x) : IsOfFinOrder (-x) := by
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by omega, ?_⟩
  rw [(even_two_mul n).neg_pow, pow_mul', hxn, one_pow]

namespace TauCeti

open Finset

/-- `z` is a sum of at most `N` roots of unity: the sum of a multiset of at most `N` elements of
finite multiplicative order. -/
def IsSumOfRootsOfUnity {R : Type*} [Semiring R] (N : ℕ) (z : R) : Prop :=
  ∃ s : Multiset R, Multiset.card s ≤ N ∧ (∀ c ∈ s, IsOfFinOrder c) ∧ s.sum = z

section Semiring

variable {R : Type*} [Semiring R] {N N' : ℕ} {z z' u : R}

/-- `z` is a sum of at most `N` roots of unity exactly when it is the sum of a multiset of at most
`N` elements of finite order. -/
theorem isSumOfRootsOfUnity_iff :
    IsSumOfRootsOfUnity N z ↔
      ∃ s : Multiset R, Multiset.card s ≤ N ∧ (∀ c ∈ s, IsOfFinOrder c) ∧ s.sum = z :=
  Iff.rfl

/-- `z` is a sum of at most `N` roots of unity exactly when it is a sum `∑ j, ξ j` over `Fin n`,
`n ≤ N`, of elements of finite order. -/
theorem isSumOfRootsOfUnity_iff_exists_fin :
    IsSumOfRootsOfUnity N z ↔
      ∃ n ≤ N, ∃ ξ : Fin n → R, (∀ j, IsOfFinOrder (ξ j)) ∧ ∑ j, ξ j = z := by
  constructor
  · rintro ⟨s, h_card, h_root, rfl⟩
    refine ⟨s.toList.length, by simpa using h_card, s.toList.get,
      fun j ↦ h_root _ (Multiset.mem_toList.1 (List.get_mem _ _)), ?_⟩
    rw [← List.sum_ofFn, List.ofFn_get, Multiset.sum_toList]
  · rintro ⟨n, hn, ξ, h_root, rfl⟩
    refine ⟨univ.val.map ξ, by simpa using hn, fun c hc ↦ ?_, rfl⟩
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hc
    exact h_root j

namespace IsSumOfRootsOfUnity

/-- Zero is a sum of at most `N` roots of unity. -/
@[simp]
theorem zero : IsSumOfRootsOfUnity (R := R) N 0 :=
  ⟨0, by simp, by simp, rfl⟩

/-- An element of finite order is a sum of at most one root of unity. -/
theorem of_isOfFinOrder (hu : IsOfFinOrder u) : IsSumOfRootsOfUnity 1 u :=
  ⟨{u}, by simp, by simpa using hu, by simp⟩

/-- A sum of at most `N` roots of unity is a sum of at most `N'` roots of unity if `N ≤ N'`. -/
theorem mono (hz : IsSumOfRootsOfUnity N z) (hN : N ≤ N') : IsSumOfRootsOfUnity N' z :=
  hz.imp fun _ hs ↦ ⟨hs.1.trans hN, hs.2⟩

/-- The natural number `n` is a sum of `n` roots of unity, each equal to `1`. -/
@[simp]
theorem natCast (n : ℕ) : IsSumOfRootsOfUnity (n : ℕ) (n : R) :=
  ⟨Multiset.replicate n 1, by simp, fun c hc ↦ by simp [Multiset.eq_of_mem_replicate hc],
    by simp⟩

/-- The sum of a sum of at most `N` and a sum of at most `N'` roots of unity is a sum of at most
`N + N'` roots of unity. -/
theorem add (hz : IsSumOfRootsOfUnity N z) (hz' : IsSumOfRootsOfUnity N' z') :
    IsSumOfRootsOfUnity (N + N') (z + z') := by
  obtain ⟨s, hs_card, hs_root, rfl⟩ := hz
  obtain ⟨t, ht_card, ht_root, rfl⟩ := hz'
  refine ⟨s + t, by simpa using add_le_add hs_card ht_card, fun c hc ↦ ?_, Multiset.sum_add s t⟩
  rcases Multiset.mem_add.1 hc with hc | hc
  · exact hs_root c hc
  · exact ht_root c hc

/-- A sum over a finite set `s` of sums of at most `N i` roots of unity is a sum of at most
`∑ i ∈ s, N i` roots of unity. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → R} {N : ι → ℕ}
    (hf : ∀ i ∈ s, IsSumOfRootsOfUnity (N i) (f i)) :
    IsSumOfRootsOfUnity (∑ i ∈ s, N i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

/-- The image of a sum of at most `N` roots of unity under a ring homomorphism is a sum of at
most `N` roots of unity. -/
theorem map {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (hz : IsSumOfRootsOfUnity N z) : IsSumOfRootsOfUnity N (f z) := by
  obtain ⟨s, h_card, h_root, rfl⟩ := hz
  refine ⟨s.map f, by simpa using h_card, fun c hc ↦ ?_, (map_multiset_sum f s).symm⟩
  obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc
  exact (MonoidHom.ofClass f).isOfFinOrder (h_root d hd)

open Pointwise in
/-- Let `z` be a sum of at most `N` roots of unity. If a set contains `0` and all multiples of `a`
by roots of unity, then `z * a` is a sum of `N` of its elements. -/
theorem mul_mem_nsmul (hz : IsSumOfRootsOfUnity N z) {a : R} {A : Set R} (h_zero : 0 ∈ A)
    (ha : ∀ c : R, IsOfFinOrder c → c * a ∈ A) : z * a ∈ N • A := by
  obtain ⟨s, h_card, h_root, rfl⟩ := hz
  have h_mem : s.sum * a ∈ Multiset.card s • A := by
    simpa [Multiset.sum_map_mul_right, Multiset.sum_replicate] using
      Set.multiset_sum_mem_multiset_sum s (fun _ ↦ A) (· * a) fun c hc ↦ ha c (h_root c hc)
  exact Set.nsmul_subset_nsmul_right h_zero h_card h_mem

end IsSumOfRootsOfUnity

end Semiring

namespace IsSumOfRootsOfUnity

/-- In a commutative semiring, the product of a sum of at most `N` and a sum of at most `N'` roots
of unity is a sum of at most `N * N'` roots of unity. -/
theorem mul {R : Type*} [CommSemiring R] {N N' : ℕ} {z z' : R} (hz : IsSumOfRootsOfUnity N z)
    (hz' : IsSumOfRootsOfUnity N' z') : IsSumOfRootsOfUnity (N * N') (z * z') := by
  obtain ⟨n, hn, ξ, hξ, rfl⟩ := isSumOfRootsOfUnity_iff_exists_fin.1 hz
  obtain ⟨n', hn', η, hη, rfl⟩ := isSumOfRootsOfUnity_iff_exists_fin.1 hz'
  rw [sum_mul_sum, ← sum_product']
  have h_card : ∑ _p ∈ (univ ×ˢ univ : Finset (Fin n × Fin n')), 1 ≤ N * N' := by
    simpa using Nat.mul_le_mul hn hn'
  exact (sum fun p _ ↦ of_isOfFinOrder ((hξ p.1).mul (hη p.2))).mono h_card

/-- In a commutative semiring, multiplying a sum of at most `N` roots of unity by an element of
finite order gives a sum of at most `N` roots of unity. -/
theorem mul_left {R : Type*} [CommSemiring R] {N : ℕ} {z u : R} (hz : IsSumOfRootsOfUnity N z)
    (hu : IsOfFinOrder u) : IsSumOfRootsOfUnity N (u * z) := by
  simpa using (of_isOfFinOrder hu).mul hz

section Ring

variable {R : Type*} [Ring R] {N N' : ℕ} {z z' : R}

/-- The negative of a sum of at most `N` roots of unity is a sum of at most `N` roots of unity. -/
theorem neg (hz : IsSumOfRootsOfUnity N z) : IsSumOfRootsOfUnity N (-z) := by
  obtain ⟨s, h_card, h_root, rfl⟩ := hz
  refine ⟨s.map Neg.neg, by simpa using h_card, fun c hc ↦ ?_, Multiset.sum_map_neg' s⟩
  obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc
  exact (h_root d hd).neg

/-- The difference of a sum of at most `N` and a sum of at most `N'` roots of unity is a sum of
at most `N + N'` roots of unity. -/
theorem sub (hz : IsSumOfRootsOfUnity N z) (hz' : IsSumOfRootsOfUnity N' z') :
    IsSumOfRootsOfUnity (N + N') (z - z') := by
  simpa [sub_eq_add_neg] using hz.add hz'.neg

end Ring

/-- In a normed ring with multiplicative norm, a sum of at most `N` roots of unity has norm at
most `N`. -/
theorem norm_le {R : Type*} [NormedRing R] [NormMulClass R] {N : ℕ} {z : R}
    (hz : IsSumOfRootsOfUnity N z) : ‖z‖ ≤ N := by
  nontriviality R
  -- In a nontrivial ring a multiplicative norm takes the value `1` at `1`.
  have : NormOneClass R := NormMulClass.toNormOneClass
  obtain ⟨s, h_card, h_root, rfl⟩ := hz
  calc ‖s.sum‖ ≤ (s.map fun c ↦ ‖c‖).sum := norm_multiset_sum_le s
    _ ≤ Multiset.card (s.map fun c ↦ ‖c‖) • (1 : ℝ) := Multiset.sum_le_card_nsmul _ _
        fun r hr ↦ by
          obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hr
          exact (h_root c hc).norm_eq_one.le
    _ ≤ N := by simpa using h_card

end IsSumOfRootsOfUnity

end TauCeti
