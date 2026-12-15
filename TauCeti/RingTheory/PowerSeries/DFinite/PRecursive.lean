/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.LinearAlgebra.LinearIndependent.FiniteSpan

/-!
# P-recursive sequences

Let `k` be a field and `K` a commutative `k`-algebra. A sequence `a : ℕ → K` is *P-recursive* over
`k` if it satisfies a linear recurrence `∑ i ≤ r, qᵢ(n) a(n + i) = 0`, for every `n`, with
polynomial coefficients `qᵢ ∈ k[X]` evaluated at `(n : k)` and nonzero leading coefficient `q_r`.
The predicate `TauCeti.IsPRecursive` is defined in `TauCeti.RingTheory.PowerSeries.DFinite.Basic`,
where a power series is shown to be D-finite over `k` exactly when its coefficient sequence is
P-recursive (`PowerSeries.isDFinite_iff_isPRecursive`).

P-recursive sequences are closed under shifts in both directions, under changes of finitely many
terms, under partial sums and under termwise products. In characteristic `p` every sequence is
P-recursive, by the recurrence `(nᵖ - n) a(n) = 0`.

For termwise products we use Stanley's germ argument in module form. Let `k[X]` act on sequences
by `(p • u)(n) = p(n) u(n)`. If `a` is P-recursive of order `r`, each shift of `a` can be multiplied
by a nonzero polynomial to land in the span of its first `r` shifts. If `b` is P-recursive too,
multiplying the corresponding polynomials for `a` and `b` gives a nonzero polynomial for each
shift of `a * b` that sends it into the span of finitely many products. Thus the shifts of
`a * b` are linearly dependent.

## Main results

* `PowerSeries.isDFinite_mk_iff_isPRecursive`: the series `∑ aₙ Xⁿ` is D-finite iff `a` is
  P-recursive.
* `TauCeti.IsPRecursive.mul`: termwise products of P-recursive sequences are P-recursive.
* `TauCeti.isPRecursive_shift_iff`: a sequence is P-recursive iff its shift is.
* `TauCeti.IsPRecursive.congr_eventuallyEq`: P-recursiveness depends only on the tail.
* `TauCeti.IsPRecursive.sum_range`: partial sums of P-recursive sequences are P-recursive.
* `TauCeti.isPRecursive_of_charP`: in characteristic `p` every sequence is P-recursive.

The germ argument follows the private lemmas `exists_finset_of_recurrence` and
`exists_recurrence_of_finset` behind `IsDFinite.hadamard` in `COMB/DFinite/Closure.lean` of
B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), there for sequences in a field;
the rest is written for the Tau Ceti API, with AI assistance (Claude).

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, second edition, Cambridge University
  Press, 2024, (6.34), Propositions 6.4.3 and 6.4.5, pp. 204–205, and Theorem 6.4.12, p. 210.
-/

public section

open Polynomial Finset
open scoped PowerSeries

namespace TauCeti

section PRecursive

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-- Over a field of characteristic `p`, every sequence is P-recursive, by the recurrence
`(nᵖ - n) a(n) = 0`. -/
theorem isPRecursive_of_charP (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ → K) :
    IsPRecursive k a := by
  refine isPRecursive_iff.2
    ⟨0, fun _ ↦ X ^ p - X, X_pow_sub_X_ne_zero (Fact.out : p.Prime).one_lt, fun n ↦ ?_⟩
  have h : (n : k) ^ p = n := map_natCast (frobenius k p) n
  simp [h]

/-- **Tails**: a sequence that agrees with a P-recursive sequence from some index on is
P-recursive: multiply the recurrence by `∏_{j < N} (X - j)`, which vanishes at every `n < N`. -/
theorem IsPRecursive.congr_eventuallyEq {a b : ℕ → K} (ha : IsPRecursive k a)
    (hab : a =ᶠ[Filter.atTop] b) : IsPRecursive k b := by
  obtain ⟨r, q, hq, h⟩ := isPRecursive_iff.1 ha
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hab
  set P := descPochhammer k N
  have hP : P ≠ 0 := (_root_.monic_descPochhammer k N).ne_zero
  refine isPRecursive_iff.2 ⟨r, fun i ↦ P * q i, mul_ne_zero hP hq, fun n ↦ ?_⟩
  simp only [eval_mul, mul_smul]
  rcases lt_or_ge n N with hn | hn
  · have h0 : P.eval (n : k) = 0 := descPochhammer_eval_natCast_of_lt hn
    simp [h0]
  · rw [← smul_sum]
    convert smul_zero (P.eval (n : k)) using 2
    rw [← h n]
    exact sum_congr rfl fun i _ ↦ by rw [hN (n + i) (by omega)]

end PRecursive

end TauCeti

namespace PowerSeries

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-- The series `∑ aₙ Xⁿ` is D-finite over `k` exactly when `a` is P-recursive over `k`. -/
theorem isDFinite_mk_iff_isPRecursive {a : ℕ → K} :
    IsDFinite k (mk a) ↔ TauCeti.IsPRecursive k a := by
  simpa only [coeff_mk] using isDFinite_iff_isPRecursive (k := k) (f := mk a)

end PowerSeries

namespace TauCeti

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-- The sum of two P-recursive sequences is P-recursive. -/
theorem IsPRecursive.add {a b : ℕ → K} (ha : IsPRecursive k a) (hb : IsPRecursive k b) :
    IsPRecursive k (a + b) := by
  rw [← PowerSeries.isDFinite_mk_iff_isPRecursive] at ha hb
  simpa only [map_add, PowerSeries.coeff_mk, Pi.add_def] using
    PowerSeries.isDFinite_iff_isPRecursive.mp (ha.add hb)

/-- The negation of a P-recursive sequence is P-recursive. -/
theorem IsPRecursive.neg {a : ℕ → K} (ha : IsPRecursive k a) : IsPRecursive k (-a) := by
  rw [← PowerSeries.isDFinite_mk_iff_isPRecursive] at ha
  simpa only [map_neg, PowerSeries.coeff_mk, Pi.neg_def] using
    PowerSeries.isDFinite_iff_isPRecursive.mp (ha.neg)

/-- Multiplication by a scalar in the coefficient algebra preserves P-recursiveness. -/
theorem IsPRecursive.smul {a : ℕ → K} (ha : IsPRecursive k a) (c : K) :
    IsPRecursive k (c • a) := by
  rw [← PowerSeries.isDFinite_mk_iff_isPRecursive] at ha
  simpa only [map_smul, PowerSeries.coeff_mk, Pi.smul_def] using
    PowerSeries.isDFinite_iff_isPRecursive.mp (ha.smul c)

/-- **Shifts**: a sequence is P-recursive exactly when its shift `n ↦ a(n + 1)` is. -/
@[simp]
theorem isPRecursive_shift_iff {a : ℕ → K} :
    IsPRecursive k (fun n ↦ a (n + 1)) ↔ IsPRecursive k a := by
  rw [← PowerSeries.isDFinite_mk_iff_isPRecursive, ← PowerSeries.isDFinite_mk_iff_isPRecursive]
  simpa only [PowerSeries.coeff_mk] using
    PowerSeries.isDFinite_mk_coeff_add_one_iff (k := k) (f := PowerSeries.mk a)

/-- **Partial sums**: `n ↦ ∑ j ≤ n, a j` is P-recursive when `a` is, since its series times
`1 - X` is the series of `a`. -/
theorem IsPRecursive.sum_range {a : ℕ → K} (ha : IsPRecursive k a) :
    IsPRecursive k fun n ↦ ∑ j ∈ range (n + 1), a j := by
  rw [← PowerSeries.isDFinite_mk_iff_isPRecursive] at ha ⊢
  rw [← PowerSeries.isDFinite_one_sub_X_mul_iff]
  convert ha using 2
  ext n
  rcases n with _ | n
  · simp
  · simp [sub_mul, PowerSeries.coeff_succ_X_mul, sum_range_succ]

/-! ### Termwise products -/

/-- The action of `k[X]` on sequences `ℕ → K` in which `p` multiplies the `n`-th term by
`p(n)`. -/
@[instance_reducible]
private noncomputable def seqAlgebra : Algebra k[X] (ℕ → K) :=
  (RingHom.pi fun n : ℕ ↦ (algebraMap k K).comp (Polynomial.evalRingHom (n : k))).toAlgebra

attribute [local instance] seqAlgebra

private theorem seq_smul_apply (p : k[X]) (u : ℕ → K) (n : ℕ) :
    (p • u) n = p.eval (n : k) • u n := by
  rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, Pi.mul_apply, RingHom.pi_apply,
    RingHom.comp_apply, coe_evalRingHom, ← Algebra.smul_def]

/-- Shifting a sequence turns multiplication by `p(n)` into multiplication by `p(n + 1)`. -/
private theorem shift_smul (p : k[X]) (u : ℕ → K) :
    (fun n ↦ (p • u) (n + 1)) = taylor 1 p • fun n ↦ u (n + 1) := by
  funext n
  simp only [seq_smul_apply, taylor_eval, Nat.cast_add, Nat.cast_one]

/-- Each shift of a P-recursive sequence of order `r` can be multiplied by a nonzero polynomial
to lie in the `k[X]`-span of its first `r` shifts. -/
private theorem exists_finset_of_isPRecursive {a : ℕ → K} (ha : IsPRecursive k a) :
    ∃ s : Finset (ℕ → K), ∀ m, ∃ ρ : k[X], ρ ≠ 0 ∧
      ρ • (fun n ↦ a (n + m)) ∈ Submodule.span k[X] (s : Set (ℕ → K)) := by
  classical
  obtain ⟨r, q, hq, h⟩ := isPRecursive_iff.1 ha
  set σ : ℕ → ℕ → K := fun m n ↦ a (n + m)
  have hσ (m : ℕ) : (fun n ↦ σ m (n + 1)) = σ (m + 1) :=
    funext fun n ↦ congrArg a (by omega)
  set S := Submodule.span k[X] (((range r).image σ : Finset (ℕ → K)) : Set (ℕ → K))
  have hmem (i : ℕ) (hi : i < r) : σ i ∈ S :=
    Submodule.subset_span (mem_coe.2 (mem_image_of_mem σ (mem_range.2 hi)))
  have hle (i : ℕ) (hi : i ≤ r) : q (Fin.last r) • σ i ∈ S := by
    rcases hi.lt_or_eq with hi | rfl
    · exact S.smul_mem _ (hmem i hi)
    have h' : q (Fin.last i) • σ i = -∑ j : Fin i, q j.castSucc • σ j := by
      funext n
      have hn := h n
      rw [Fin.sum_univ_castSucc] at hn
      simp only [Pi.neg_apply, Finset.sum_apply, seq_smul_apply, σ, Fin.val_last,
        Fin.val_castSucc] at hn ⊢
      linear_combination hn
    rw [h']
    exact S.neg_mem (S.sum_mem fun j _ ↦ S.smul_mem _ (hmem j j.isLt))
  have hS : ∀ y ∈ S, q (Fin.last r) • (fun n ↦ y (n + 1)) ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      rw [hσ]
      exact hle (i + 1) (mem_range.1 hi)
    | zero =>
      -- the shift of `0` is `0`, by definition
      rw [show (fun n ↦ (0 : ℕ → K) (n + 1)) = 0 from rfl, smul_zero]
      exact S.zero_mem
    | add y z _ _ hy hz =>
      -- the shift of a sum is the sum of the shifts, by definition
      rw [show (fun n ↦ (y + z) (n + 1)) = (fun n ↦ y (n + 1)) + fun n ↦ z (n + 1) from rfl,
        smul_add]
      exact S.add_mem hy hz
    | smul p y _ hy =>
      rw [shift_smul, smul_comm]
      exact S.smul_mem _ hy
  refine ⟨(range r).image σ, fun m ↦ ?_⟩
  induction m with
  | zero => exact ⟨_, hq, hle 0 (Nat.zero_le r)⟩
  | succ m ih =>
    obtain ⟨ρ, hρ, hm⟩ := ih
    refine ⟨q (Fin.last r) * taylor 1 ρ, mul_ne_zero hq (by rwa [Ne, taylor_eq_zero]), ?_⟩
    have := hS _ hm
    rwa [shift_smul, smul_smul, hσ] at this

/-- A sequence is P-recursive if there is a finitely generated `k[X]`-submodule into which
each shift can be moved by multiplication by a nonzero polynomial. -/
private theorem isPRecursive_of_exists_finset {a : ℕ → K} (s : Finset (ℕ → K))
    (hs : ∀ m, ∃ ρ : k[X], ρ ≠ 0 ∧
      ρ • (fun n ↦ a (n + m)) ∈ Submodule.span k[X] (s : Set (ℕ → K))) :
    IsPRecursive k a := by
  obtain ⟨r, q, hq, h⟩ := not_linearIndependent_iff_exists_last_ne_zero.1
    (not_linearIndependent_of_forall_exists_smul_mem_span s hs)
  exact isPRecursive_iff.2 ⟨r, q, hq, fun n ↦ by simpa [seq_smul_apply] using congrFun h n⟩

/-- **Termwise products**: the termwise product of two P-recursive sequences is
P-recursive. -/
theorem IsPRecursive.mul {a b : ℕ → K} (ha : IsPRecursive k a) (hb : IsPRecursive k b) :
    IsPRecursive k (a * b) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_of_isPRecursive ha
  obtain ⟨t, ht⟩ := exists_finset_of_isPRecursive hb
  refine isPRecursive_of_exists_finset (image₂ (· * ·) s t) fun m ↦ ?_
  obtain ⟨ρ, hρ, hm⟩ := hs m
  obtain ⟨ρ', hρ', hm'⟩ := ht m
  refine ⟨ρ * ρ', mul_ne_zero hρ hρ', ?_⟩
  have e : (ρ * ρ') • (fun n ↦ (a * b) (n + m)) =
      (ρ • fun n ↦ a (n + m)) * (ρ' • fun n ↦ b (n + m)) := by
    funext n
    simp only [Pi.mul_apply, seq_smul_apply, eval_mul, smul_mul_smul_comm]
  have := Submodule.mul_mem_mul hm hm'
  rwa [Submodule.span_mul_span, ← e, ← Set.image2_mul, ← coe_image₂] at this

end TauCeti
