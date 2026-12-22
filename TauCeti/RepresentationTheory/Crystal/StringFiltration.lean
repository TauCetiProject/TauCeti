/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Data.Option.Iterate
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-!
# Divided powers along strings, and the filtration by string length

Let `V` be a module over a commutative ring `A` with a basis `G` indexed by a set `B`. Let `ε` and
`φ` be functions from `B` to `ℕ` and `f` a partial map from `B` to itself that raises `ε` by one and
lowers `φ` by one, as for the strings of one simple root in a crystal. Let `F k` be endomorphisms of
`V` that behave like divided powers, `F 1 ∘ F k = [k + 1] F (k + 1)`.

Suppose that `F 1 (G b)` is `[ε b + 1] G (f b)` up to a combination of the `G b'` with
`ε b' > ε b + 1`. Then `F k (G b)` is `[ε b + k choose k] G (fᵏ b)` up to a combination of the
`G b'` with `ε b' > ε b + k`. If moreover `F k` lowers the weight `φ b - ε b` by `2 k`, then the
other terms have `ε b' + φ b' > ε b + φ b`. So the span of the `G b` with `ε b + φ b ≥ l` is stable
under `F k`.

The statements for the raising operators are the same ones with `ε` and `φ` exchanged.

## Main results

* `TauCeti.dividedPower_apply_sub_mem_span`: the formula for `F k (G b)` from the one for `F 1`.
* `TauCeti.dividedPower_apply_sub_mem_span_length`: the other terms lie on longer strings.
* `TauCeti.dividedPower_mem_span_length`: the filtration by string length is stable.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485.
* S. Ryom-Hansen, *A q-analogue of Kempf's vanishing theorem*, Mosc. Math. J. 3 (2003), 173--187,
  Lemmas 3.1 and 3.2.
-/

public section

open Module Submodule nonZeroDivisors LaurentPolynomial

namespace TauCeti

variable {A V B : Type*} [CommRing A] [AddCommGroup V] [Module A V] (G : Basis B A V)
  {ε φ : B → ℕ} {f : B → Option B}

/-- A function that a partial map raises by one is raised by `k` along `k` steps. -/
private theorem eq_add_of_iterate_eq_some (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1) {k : ℕ}
    {b b' : B} (h : Option.iterate f k b = some b') : ε b' = ε b + k := by
  induction k generalizing b' with
  | zero => rw [Option.iterate_zero, Option.some_inj] at h; rw [h, add_zero]
  | succ k ih =>
    rw [Option.iterate_succ'] at h
    obtain ⟨z, hz, hzb⟩ := Option.bind_eq_some_iff.1 h
    rw [hε hzb, ih hz, add_assoc]

/-- If `f` does not lower the length `ε + φ`, then neither do its iterates. -/
private theorem length_le_of_iterate_eq_some
    (hl : ∀ {b b'}, f b = some b' → ε b + φ b ≤ ε b' + φ b') {k : ℕ} {b b' : B}
    (h : Option.iterate f k b = some b') : ε b + φ b ≤ ε b' + φ b' := by
  induction k generalizing b' with
  | zero => rw [Option.iterate_zero, Option.some_inj] at h; rw [h]
  | succ k ih =>
    rw [Option.iterate_succ'] at h
    obtain ⟨z, hz, hzb⟩ := Option.bind_eq_some_iff.1 h
    exact (ih hz).trans (hl hzb)

/-- The absorption identity `[k + 1] [d + k + 1 choose k + 1] = [d + k choose k] [d + k + 1]`. -/
private theorem laurentQuantumInteger_succ_mul_laurentQuantumBinomial (d k : ℕ) :
    laurentQuantumInteger ((k : ℤ) + 1) * laurentQuantumBinomial (d + k + 1) (k + 1) =
      laurentQuantumBinomial (d + k) k * laurentQuantumInteger (((d + k : ℕ) : ℤ) + 1) := by
  have h1 := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    (Nat.le_add_left k d)
  have h2 := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    (Nat.le_add_left (k + 1) d)
  rw [Nat.add_sub_cancel] at h1 h2
  rw [← add_assoc, laurentQuantumFactorial_succ k, laurentQuantumFactorial_succ (d + k), ← h1] at h2
  refine mul_right_cancel₀ (mul_ne_zero (laurentQuantumFactorial_ne_zero k)
    (laurentQuantumFactorial_ne_zero d)) ?_
  linear_combination h2

/-- A vector is in the span of part of a basis if a multiple of it by a nonzerodivisor is. -/
private theorem mem_span_image_of_smul_mem {a : A} (ha : a ∈ A⁰) {s : Set B} {x : V}
    (h : a • x ∈ span A (G '' s)) : x ∈ span A (G '' s) := by
  rw [G.mem_span_image, Finsupp.support_subset_iff] at h ⊢
  intro i hi
  have h1 := h i hi
  rw [map_smul, smul_apply, smul_eq_mul] at h1
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff ha).1 h1

/-- `dividedPower_apply_sub_mem_span` for coefficients `n k` and `c d k` that satisfy the recursion
between `[k + 1]` and `[d + k choose k]`. -/
private theorem dividedPower_apply_sub_mem_span_aux {F : ℕ → End A V} {n : ℕ → A} {c : ℕ → ℕ → A}
    (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1) (hF0 : F 0 = 1)
    (hF : ∀ k, F 1 * F k = n k • F (k + 1)) (hn : ∀ k, n k ∈ A⁰) (hc0 : ∀ d, c d 0 = 1)
    (hc : ∀ d k, n k * c (d + k + 1) (k + 1) = c (d + k) k * n (d + k))
    (h1 : ∀ b, F 1 (G b) - n (ε b) • (f b).elim 0 G ∈ span A (G '' {b' | ε b + 1 < ε b'}))
    (k : ℕ) (b : B) :
    F k (G b) - c (ε b + k) k • (Option.iterate f k b).elim 0 G ∈
      span A (G '' {b' | ε b + k < ε b'}) := by
  -- `F 1` raises the bound on `ε` by one
  have hstep (m : ℕ) : span A (G '' {b' | m < ε b'}) ≤
      (span A (G '' {b' | m + 1 < ε b'})).comap (F 1) := by
    refine span_le.2 ?_
    rintro _ ⟨b', hb', rfl⟩
    rw [Set.mem_ofPred_eq] at hb'
    have h2 : span A (G '' {b'' | ε b' + 1 < ε b''}) ≤ span A (G '' {b'' | m + 1 < ε b''}) :=
      span_mono (Set.image_mono fun b'' (h : ε b' + 1 < ε b'') => by
        rw [Set.mem_ofPred_eq]; omega)
    have h3 : n (ε b') • (f b').elim 0 G ∈ span A (G '' {b'' | m + 1 < ε b''}) := by
      refine smul_mem _ _ ?_
      cases hfb : f b' with
      | none => exact zero_mem _
      | some b'' =>
        refine subset_span ⟨b'', ?_, rfl⟩
        rw [Set.mem_ofPred_eq, hε hfb]
        omega
    exact (sub_mem_iff_left _ h3).1 (h2 (h1 b'))
  induction k with
  | zero => simp [hF0, hc0]
  | succ k ih =>
    refine mem_span_image_of_smul_mem G (hn k) ?_
    have h4 := hstep _ ih
    rw [mem_comap, map_sub, map_smul, ← mul_apply_eq_comp, hF, LinearMap.smul_apply] at h4
    have h5 : c (ε b + k) k • F 1 ((Option.iterate f k b).elim 0 G) -
        (c (ε b + k) k * n (ε b + k)) • (Option.iterate f (k + 1) b).elim 0 G ∈
          span A (G '' {b' | ε b + k + 1 < ε b'}) := by
      rw [mul_smul, ← smul_sub, Option.iterate_succ']
      refine smul_mem _ _ ?_
      cases hk : Option.iterate f k b with
      | none => simp
      | some b' =>
        have h6 := h1 b'
        rw [eq_add_of_iterate_eq_some hε hk] at h6
        exact h6
    have h7 := add_mem h4 h5
    rw [sub_add_sub_cancel, ← hc, mul_smul, ← smul_sub] at h7
    exact h7

/-- **Divided powers along strings.** Let `f` raise `ε` by one, and let
`F 1 (G b) = [ε b + 1] G (f b)` up to a combination of the `G b'` with `ε b' > ε b + 1`. If
`F 1 ∘ F k = [k + 1] F (k + 1)`, and the `[k + 1]` are nonzerodivisors, then
`F k (G b) = [ε b + k choose k] G (fᵏ b)` up to a combination of the `G b'` with `ε b' > ε b + k`.
The quantum integers and binomials are those at a unit `u` of `A`. -/
theorem dividedPower_apply_sub_mem_span (u : Aˣ) {F : ℕ → End A V}
    (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1) (hF0 : F 0 = 1)
    (hF : ∀ k : ℕ, F 1 * F k = laurentEval u (laurentQuantumInteger (k + 1)) • F (k + 1))
    (hn : ∀ k : ℕ, laurentEval u (laurentQuantumInteger (k + 1)) ∈ A⁰)
    (h1 : ∀ b, F 1 (G b) - laurentEval u (laurentQuantumInteger (ε b + 1)) • (f b).elim 0 G ∈
      span A (G '' {b' | ε b + 1 < ε b'}))
    (k : ℕ) (b : B) :
    F k (G b) - laurentEval u (laurentQuantumBinomial (ε b + k) k) •
      (Option.iterate f k b).elim 0 G ∈ span A (G '' {b' | ε b + k < ε b'}) :=
  dividedPower_apply_sub_mem_span_aux G
    (n := fun k => laurentEval u (laurentQuantumInteger (k + 1)))
    (c := fun d k => laurentEval u (laurentQuantumBinomial d k)) hε hF0 hF hn
    (fun d => by rw [laurentQuantumBinomial_zero_right, map_one])
    (fun d k => by
      rw [← map_mul, ← map_mul, laurentQuantumInteger_succ_mul_laurentQuantumBinomial]) h1 k b

/-- **The other terms lie on longer strings.** Let `F` be an endomorphism that lowers the weight
`φ b - ε b` by `2 k`, as the `k`-th divided power does. If `F (G b)` is a multiple of `G (fᵏ b)` up
to a combination of the `G b'` with `ε b' > ε b + k`, then these `b'` can be taken to have
`ε b' + φ b' > ε b + φ b`. -/
theorem dividedPower_apply_sub_mem_span_length {F : End A V} {a : A}
    (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1) {k : ℕ} {b : B}
    (h : F (G b) - a • (Option.iterate f k b).elim 0 G ∈ span A (G '' {b' | ε b + k < ε b'}))
    (hw : F (G b) ∈ span A (G '' {b' | (φ b' : ℤ) - ε b' = φ b - ε b - 2 * k})) :
    F (G b) - a • (Option.iterate f k b).elim 0 G ∈
      span A (G '' {b' | ε b + φ b < ε b' + φ b'}) := by
  classical
  rw [G.mem_span_image] at h hw ⊢
  intro b' hb'
  have h1 : ε b + k < ε b' := h hb'
  -- the term `G (fᵏ b)` does not occur in the difference, because `ε (fᵏ b) = ε b + k`
  have h2 : G.repr (a • (Option.iterate f k b).elim 0 G) b' = 0 := by
    cases hk : Option.iterate f k b with
    | none => simp
    | some b'' =>
      have h3 : b'' ≠ b' := by
        rintro rfl
        rw [eq_add_of_iterate_eq_some hε hk] at h1
        exact lt_irrefl _ h1
      simp [h3]
  have h4 : (φ b' : ℤ) - ε b' = φ b - ε b - 2 * k := by
    refine hw (Finsupp.mem_support_iff.2 ?_)
    have h5 := Finsupp.mem_support_iff.1 hb'
    rwa [map_sub, sub_apply, h2, sub_zero] at h5
  rw [Set.mem_ofPred_eq]
  omega

/-- **The filtration by string length.** Let `f` not lower the length `ε + φ`. If `F (G b)` is a
multiple of `G (fᵏ b)` up to terms on longer strings, for every `b`, then the span of the `G b` on
strings of length at least `l` is stable under `F`. -/
theorem dividedPower_mem_span_length {F : End A V} {a : B → A}
    (hl : ∀ {b b'}, f b = some b' → ε b + φ b ≤ ε b' + φ b') {k : ℕ}
    (h : ∀ b, F (G b) - a b • (Option.iterate f k b).elim 0 G ∈
      span A (G '' {b' | ε b + φ b < ε b' + φ b'}))
    {l : ℕ} {x : V} (hx : x ∈ span A (G '' {b | l ≤ ε b + φ b})) :
    F x ∈ span A (G '' {b | l ≤ ε b + φ b}) := by
  refine (span_le.2 ?_ : span A (G '' {b | l ≤ ε b + φ b}) ≤
    (span A (G '' {b | l ≤ ε b + φ b})).comap F) hx
  rintro _ ⟨b, hb, rfl⟩
  rw [Set.mem_ofPred_eq] at hb
  have h1 : a b • (Option.iterate f k b).elim 0 G ∈ span A (G '' {b | l ≤ ε b + φ b}) := by
    refine smul_mem _ _ ?_
    cases hk : Option.iterate f k b with
    | none => exact zero_mem _
    | some b' =>
      exact subset_span ⟨b', hb.trans (length_le_of_iterate_eq_some hl hk), rfl⟩
  have h2 : {b' | ε b + φ b < ε b' + φ b'} ⊆ {b' | l ≤ ε b' + φ b'} := fun b' hb' =>
    hb.trans (le_of_lt hb')
  exact (sub_mem_iff_left _ h1).1 (span_mono (Set.image_mono h2) (h b))

end TauCeti
