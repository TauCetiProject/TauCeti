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
import TauCeti.LinearAlgebra.Basis.CoordinateSubspace

/-!
# Divided powers along strings, and the filtration by string length

Let `V` be a module over a commutative ring `A` with a basis `G` indexed by a set `B`. Let `ε` and
`φ` be functions from `B` to `ℕ` and `f` a partial map from `B` to itself that raises `ε` by one and
does not lower `ε + φ`, as for the strings of one simple root in a crystal. Let `u` be a unit of
`A`, and let `[k]` and `[n choose k]` be the quantum integers and binomials at `u`. Let `F k` be
endomorphisms of `V` that behave like divided powers: `F 0 = 1` and
`F 1 ∘ F k = [k + 1] F (k + 1)`.

Suppose that `F 1 (G b)` is `[ε b + 1] G (f b)` up to a combination of the `G b'` with
`ε b' > ε b + 1`. For the lower global basis of a module of a quantized enveloping algebra this is a
formula of Kashiwara (1993). It is a hypothesis here and is not proved. If `[1], …, [k]` are
nonzerodivisors of `A`, then `F k (G b)` is `[ε b + k choose k] G (fᵏ b)` up to a combination of the
`G b'` with `ε b' > ε b + k`. If `A` is a domain and `u` is a root of unity, this applies to the `k`
below the first `ℓ` with `[ℓ] = 0`. If moreover `F k` lowers the weight `φ b - ε b` by `2 k`, then
the other terms have `ε b' + φ b' > ε b + φ b`. So the span of the `G b` with `ε b + φ b ≥ l` is
stable under `F k`.
Ryom-Hansen (2003) uses this filtration by string length to study Demazure modules.

The statements for the raising operators are the same ones with `ε` and `φ` exchanged.

## Main results

* `TauCeti.dividedPower_apply_sub_mem_span`: the formula for `F k (G b)` from the one for `F 1`.
* `TauCeti.apply_sub_mem_span_stringLength_lt`: the other terms lie on longer strings.
* `TauCeti.apply_mem_span_le_stringLength`, `TauCeti.apply_mem_span_lt_stringLength`: the filtration
  by string length is stable.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485.
* S. Ryom-Hansen, *A q-analogue of Kempf's vanishing theorem*, Mosc. Math. J. 3 (2003), 173--187,
  Lemmas 3.1 and 3.2.
-/

public section

open Module Submodule nonZeroDivisors LaurentPolynomial

namespace TauCeti

variable {A V B : Type*} [AddCommGroup V] {ε φ : B → ℕ} {f : B → Option B}

/-- Let `F (G b)` be a multiple of `G (o b)` modulo the span of the `G b'` with `b' ∈ T`, for every
`b ∈ S`. If `o` maps `S` into `T`, then `F` maps the span of the `G b` with `b ∈ S` into that of the
`G b'` with `b' ∈ T`. -/
private theorem span_image_le_comap_span_image [Semiring A] [Module A V] {G : B → V} {F : End A V}
    {a : B → A} {o : B → Option B} {S T : Set B}
    (h : ∀ b ∈ S, F (G b) - a b • (o b).elim 0 G ∈ span A (G '' T))
    (ho : ∀ b ∈ S, ∀ b', o b = some b' → b' ∈ T) :
    span A (G '' S) ≤ (span A (G '' T)).comap F := by
  refine span_le.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  rw [SetLike.mem_coe, mem_comap]
  rw [← sub_add_cancel (F (G b)) (a b • (o b).elim 0 G)]
  refine add_mem (h b hb) (smul_mem _ (a b) ?_)
  cases hob : o b with
  | none => exact zero_mem _
  | some b' => exact subset_span ⟨b', ho b hb b' hob, rfl⟩

section CommRing

variable [CommRing A] [Module A V] (G : Basis B A V)

/-- `dividedPower_apply_sub_mem_span` for coefficients `n k` and `c d k` that satisfy the recursion
between `[k + 1]` and `[d + k choose k]`. -/
private theorem dividedPower_apply_sub_mem_span_aux {F : ℕ → End A V} {n : ℕ → A} {c : ℕ → ℕ → A}
    (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1) (hF0 : F 0 = 1)
    (hc0 : ∀ d, c d 0 = 1)
    (hc : ∀ d k, n k * c (d + k + 1) (k + 1) = c (d + k) k * n (d + k))
    (h1 : ∀ b, F 1 (G b) - n (ε b) • (f b).elim 0 G ∈ span A (G '' {b' | ε b + 1 < ε b'}))
    (k : ℕ) (hF : ∀ j < k, F 1 * F j = n j • F (j + 1)) (hn : ∀ j < k, n j ∈ A⁰) (b : B) :
    F k (G b) - c (ε b + k) k • (Option.iterate f k b).elim 0 G ∈
      span A (G '' {b' | ε b + k < ε b'}) := by
  -- `F 1` raises the bound on `ε` by one
  have hstep (m : ℕ) : span A (G '' {b' | m < ε b'}) ≤
      (span A (G '' {b' | m + 1 < ε b'})).comap (F 1) :=
    span_image_le_comap_span_image (a := fun b => n (ε b)) (o := f)
      (S := {b' | m < ε b'}) (T := {b' | m + 1 < ε b'})
      (fun b' hb' => span_mono (Set.image_mono fun b'' h => by
        rw [Set.mem_ofPred_eq] at hb' h ⊢; omega) (h1 b'))
      fun b' hb' b'' h => by rw [Set.mem_ofPred_eq] at hb' ⊢; rw [hε h]; omega
  induction k with
  | zero => simp [hF0, hc0]
  | succ k ih =>
    refine (G.smul_mem_span_image_iff (mem_nonZeroDivisors_iff'.1 (hn k k.lt_succ_self)).1).1 ?_
    have h4 := hstep _ (ih (fun j hj => hF j (hj.trans k.lt_succ_self))
      fun j hj => hn j (hj.trans k.lt_succ_self))
    rw [mem_comap, map_sub, map_smul, ← mul_apply_eq_comp, hF k k.lt_succ_self,
      LinearMap.smul_apply] at h4
    have h5 : c (ε b + k) k • F 1 ((Option.iterate f k b).elim 0 G) -
        (c (ε b + k) k * n (ε b + k)) • (Option.iterate f (k + 1) b).elim 0 G ∈
          span A (G '' {b' | ε b + k + 1 < ε b'}) := by
      rw [mul_smul, ← smul_sub, Option.iterate_succ']
      refine smul_mem _ _ ?_
      cases hk : Option.iterate f k b with
      | none => simp
      | some b' =>
        have h6 := h1 b'
        rw [Option.eq_add_nsmul_of_iterate_eq_some (fun _ _ => hε) hk, smul_eq_mul, mul_one] at h6
        exact h6
    have h7 := add_mem h4 h5
    rw [sub_add_sub_cancel, ← hc, mul_smul, ← smul_sub] at h7
    exact h7

/-- **Divided powers along strings.** Let `f` raise `ε` by one, and let
`F 1 (G b) = [ε b + 1] G (f b)` up to a combination of the `G b'` with `ε b' > ε b + 1`. If
`F 0 = 1`, and if `F 1 ∘ F j = [j + 1] F (j + 1)` and `[j + 1]` is a nonzerodivisor for every
`j < k`, then `F k (G b) = [ε b + k choose k] G (fᵏ b)` up to a combination of the `G b'` with
`ε b' > ε b + k`. The quantum integers and binomials are those at a unit `u` of `A`. -/
theorem dividedPower_apply_sub_mem_span (u : Aˣ) {F : ℕ → End A V}
    (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1) (hF0 : F 0 = 1)
    (h1 : ∀ b, F 1 (G b) - laurentEval u (laurentQuantumInteger (ε b + 1)) • (f b).elim 0 G ∈
      span A (G '' {b' | ε b + 1 < ε b'}))
    (k : ℕ) (hF : ∀ j < k, F 1 * F j = laurentEval u (laurentQuantumInteger (j + 1)) • F (j + 1))
    (hn : ∀ j < k, laurentEval u (laurentQuantumInteger (j + 1)) ∈ A⁰) (b : B) :
    F k (G b) - laurentEval u (laurentQuantumBinomial (ε b + k) k) •
      (Option.iterate f k b).elim 0 G ∈ span A (G '' {b' | ε b + k < ε b'}) :=
  dividedPower_apply_sub_mem_span_aux G
    (n := fun k => laurentEval u (laurentQuantumInteger (k + 1)))
    (c := fun d k => laurentEval u (laurentQuantumBinomial d k)) hε hF0
    (fun d => by rw [laurentQuantumBinomial_zero_right, map_one])
    (fun d k => by
      rw [mul_comm, ← map_mul, laurentQuantumBinomial_succ_succ_mul, map_mul, mul_comm])
    h1 k hF hn b

end CommRing

/-- **The other terms lie on longer strings.** Let `f` raise `ε` by one, and let `F` be an
endomorphism that lowers the weight `φ b - ε b` of `G b` by `2 k`, as the `k`-th divided power does.
If `F (G b)` is a multiple of `G (fᵏ b)` up
to a combination of the `G b'` with `ε b' > ε b + k`, then these `b'` can be taken to have
`ε b' + φ b' > ε b + φ b`. -/
theorem apply_sub_mem_span_stringLength_lt [Ring A] [Module A V] (G : Basis B A V)
    {F : End A V} {a : A}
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
        rw [Option.eq_add_nsmul_of_iterate_eq_some (fun _ _ => hε) hk, smul_eq_mul, mul_one] at h1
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
strings of length at least `l` is stable under `F`. The family `G` need not be a basis. -/
theorem apply_mem_span_le_stringLength [Semiring A] [Module A V] {G : B → V}
    {F : End A V} {a : B → A}
    (hl : ∀ {b b'}, f b = some b' → ε b + φ b ≤ ε b' + φ b') {k : ℕ}
    (h : ∀ b, F (G b) - a b • (Option.iterate f k b).elim 0 G ∈
      span A (G '' {b' | ε b + φ b < ε b' + φ b'}))
    {l : ℕ} {x : V} (hx : x ∈ span A (G '' {b | l ≤ ε b + φ b})) :
    F x ∈ span A (G '' {b | l ≤ ε b + φ b}) :=
  span_image_le_comap_span_image (o := Option.iterate f k)
    (S := {b | l ≤ ε b + φ b}) (T := {b | l ≤ ε b + φ b})
    (fun b hb => span_mono (Set.image_mono fun b' hb' => by
      rw [Set.mem_ofPred_eq] at hb hb' ⊢; omega) (h b))
    (fun b hb b' hk => by
      rw [Set.mem_ofPred_eq] at hb ⊢
      exact hb.trans
        (Option.le_of_iterate_eq_some (s := fun b => ε b + φ b) (fun _ _ => hl) hk)) hx

/-- The filtration by string length, with a strict bound. Let `f` not lower the length `ε + φ`. If
`F (G b)` is a multiple of `G (fᵏ b)` up to terms on longer strings, for every `b`, then the span of
the `G b` on strings of length greater than `l` is stable under `F`. The family `G` need not be a
basis. -/
theorem apply_mem_span_lt_stringLength [Semiring A] [Module A V] {G : B → V}
    {F : End A V} {a : B → A}
    (hl : ∀ {b b'}, f b = some b' → ε b + φ b ≤ ε b' + φ b') {k : ℕ}
    (h : ∀ b, F (G b) - a b • (Option.iterate f k b).elim 0 G ∈
      span A (G '' {b' | ε b + φ b < ε b' + φ b'}))
    {l : ℕ} {x : V} (hx : x ∈ span A (G '' {b | l < ε b + φ b})) :
    F x ∈ span A (G '' {b | l < ε b + φ b}) := by
  -- the strings of length greater than `l` are those of length at least `l + 1`
  simp only [Nat.lt_iff_add_one_le (m := l)] at hx ⊢
  exact apply_mem_span_le_stringLength hl h hx

end TauCeti
