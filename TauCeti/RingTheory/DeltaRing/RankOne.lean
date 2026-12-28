/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.DeltaRing.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Perfect elements of `δ`-rings have rank one

Let `A` be a `δ`-ring. For every `x ∈ A` and `n ≥ 0`, `δ(x ^ (p ^ n))` is
divisible by `p ^ n` (`TauCeti.DeltaRing.natCast_pow_dvd_delta_pow_pow`; Bhatt and Scholze,
Lemma 2.32). The step from `n` to `n + 1` comes from the product rule: if `p ^ n ∣ δ y`, then
`δ(y ^ (k + 1)) ≡ (k + 1) y ^ (p k) δ y` modulo `p ^ (n + 1)` for every `k`, by induction on `k`,
and for `k + 1 = p` the right side is divisible by `p ^ (n + 1)`. No hypothesis on `p`-torsion
is needed.

Consequently, if `A` is `p`-adically separated, an element `y` with a `p ^ n`-th root for every
`n` satisfies `δ(y) = 0` (`TauCeti.DeltaRing.delta_eq_zero_of_forall_exists_pow_eq`).

The corresponding statement `φ(y) = y ^ p` for the Frobenius needs no `δ`-structure: it holds for
every Frobenius lift `f` on a `p`-adically separated ring
(`TauCeti.DeltaRing.IsFrobeniusLift.apply_eq_pow_of_forall_exists_pow_eq`). In particular
`f ζ = ζ ^ p` for every root of unity `ζ` of order prime to `p`
(`TauCeti.DeltaRing.IsFrobeniusLift.apply_eq_pow_of_pow_eq_one`).

## Main results

* `TauCeti.DeltaRing.IsFrobeniusLift.apply_eq_pow_of_forall_exists_pow_eq`: in a `p`-adically
  separated ring, a Frobenius lift sends an element `y` with all `p ^ n`-th roots to `y ^ p`.
* `TauCeti.DeltaRing.IsFrobeniusLift.apply_eq_pow_of_pow_eq_one`: in particular, it sends a root
  of unity `ζ` of order prime to `p` to `ζ ^ p`.
* `TauCeti.DeltaRing.natCast_pow_dvd_delta_pow_pow`: `p ^ n ∣ δ(x ^ (p ^ n))`.
* `TauCeti.DeltaRing.delta_eq_zero_of_forall_exists_pow_eq`: in a `p`-adically separated
  `δ`-ring, an element with all `p ^ n`-th roots has `δ = 0`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 2.32.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} {A : Type*} [CommRing A]

section IsFrobeniusLift

variable [IsHausdorff (Ideal.span {(p : A)}) A] {f : A →+* A}

/-- A Frobenius lift `f` on a `p`-adically separated ring satisfies `f y = y ^ p` for every `y`
with a `p ^ n`-th root for every `n`. For the Frobenius of a `δ`-ring this is Bhatt and Scholze,
Lemma 2.32. -/
theorem IsFrobeniusLift.apply_eq_pow_of_forall_exists_pow_eq (hf : IsFrobeniusLift p f) {y : A}
    (hy : ∀ n : ℕ, ∃ z : A, z ^ p ^ n = y) : f y = y ^ p := by
  refine sub_eq_zero.mp (IsHausdorff.eq_zero_of_forall_pow_dvd (p : A) fun n ↦ ?_)
  obtain ⟨z, rfl⟩ := hy n
  -- `f z ≡ z ^ p` modulo `p`, so the `p ^ n`-th powers of both sides agree modulo `p ^ (n + 1)`.
  rw [map_pow, pow_right_comm]
  exact (pow_dvd_pow _ n.le_succ).trans (dvd_sub_pow_of_dvd_sub (hf.dvd_sub_pow z) n)

/-- A Frobenius lift `f` on a `p`-adically separated ring satisfies `f ζ = ζ ^ p` for every root of
unity `ζ` of order prime to `p`. -/
theorem IsFrobeniusLift.apply_eq_pow_of_pow_eq_one (hf : IsFrobeniusLift p f) {n : ℕ}
    (hn : n.Coprime p) {ζ : A} (hζ : ζ ^ n = 1) : f ζ = ζ ^ p := by
  refine hf.apply_eq_pow_of_forall_exists_pow_eq fun k ↦ ?_
  -- `ζ` is a power of `ζ ^ p ^ k`, as `p ^ k` is prime to the order of `ζ`.
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime
    ((hn.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hζ)).symm.pow_left k)
  exact ⟨ζ ^ m, by rw [pow_right_comm, hm]⟩

end IsFrobeniusLift

variable [DeltaRing p A]

/-- If `p ^ n ∣ δ y`, then `δ(y ^ (k + 1)) ≡ (k + 1) y ^ (p k) δ y` modulo `p ^ (n + 1)`. -/
private theorem natCast_pow_succ_dvd_delta_pow_sub {y : A} {n : ℕ} (hy : (p : A) ^ n ∣ delta p y)
    (k : ℕ) :
    (p : A) ^ (n + 1) ∣ delta p (y ^ (k + 1)) - (k + 1 : ℕ) * (y ^ p) ^ k * delta p y := by
  obtain ⟨z, hz⟩ := hy
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(y ^ p) * w + delta p (y ^ (k + 1)) * z, ?_⟩
    rw [pow_succ y (k + 1), delta_mul, ← pow_mul, mul_comm (k + 1) p, pow_mul]
    push_cast at hw ⊢
    linear_combination y ^ p * hw + (p : A) * delta p (y ^ (k + 1)) * hz

/-- **`δ(x ^ (p ^ n))` is divisible by `p ^ n`** in every `δ`-ring (Bhatt and Scholze,
Lemma 2.32). -/
theorem natCast_pow_dvd_delta_pow_pow (x : A) (n : ℕ) :
    (p : A) ^ n ∣ delta p (x ^ (p ^ n)) := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · rw [delta_eq_zero_of_p_eq_zero hp0]
    exact dvd_zero _
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp0).symm⟩
    have h := natCast_pow_succ_dvd_delta_pow_sub ih k
    have h2 : (p : A) ^ (n + 1) ∣
        ((k + 1 : ℕ) : A) * ((x ^ p ^ n) ^ p) ^ k * delta p (x ^ p ^ n) := by
      rw [← hk, pow_succ', mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right ih _)
    have h3 := dvd_add h h2
    rw [sub_add_cancel] at h3
    rwa [← hk, ← pow_mul, ← pow_succ] at h3

/-- **Perfect elements have rank one** (Bhatt and Scholze, Lemma 2.32): in a `p`-adically separated
`δ`-ring, an element with a `p ^ n`-th root for every `n` is killed by `δ`. -/
theorem delta_eq_zero_of_forall_exists_pow_eq [IsHausdorff (Ideal.span {(p : A)}) A]
    {y : A} (hy : ∀ n : ℕ, ∃ z : A, z ^ (p ^ n) = y) : delta p y = 0 :=
  IsHausdorff.eq_zero_of_forall_pow_dvd (p : A) fun n ↦ by
    obtain ⟨z, rfl⟩ := hy n
    exact natCast_pow_dvd_delta_pow_pow z n

end TauCeti.DeltaRing
