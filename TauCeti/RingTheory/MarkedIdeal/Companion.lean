/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MarkedIdeal.Basic
import TauCeti.RingTheory.Localization.AtPrime.Basic

/-!
# Companions of factored marked ideals

Let `(I, b)` be a marked ideal on a commutative ring `R` whose ideal factors as `I = M * N`. In
Włodarczyk's proof of resolution of singularities, `M` is the monomial factor supported on the
boundary and `N` the residual, nonmonomial factor, and `c` is the largest order of `N` on the
cosupport of `(I, b)`. The *companion* of `(I, b)` is the marked sum
`(N, c) + (M, b - c) = (N ^ (b - c) + M ^ c, c (b - c))` when `c < b`, and `(N, c)` when `b ≤ c`.
No zero or negative mark occurs. Resolving the companion lowers the maximal order of the residual
factor on the cosupport of `(I, b)`, which drives the induction of the companion route.

This file develops the affine theory of the companion, at primes whose local ring has an associated
graded ring without zero divisors (for instance primes with regular localization), and globally over
a regular ring. Throughout, `c > 0` only needs to bound the order of `N` on the cosupport of
`(I, b)`; it need not be attained.

* The cosupport of the companion lies in that of `(I, b)`, so every centre lying in the cosupport of
  the companion lies in the cosupport of `(I, b)`.
* The cosupport of the companion is the locus of the cosupport of `(I, b)` on which `N` has order
  exactly `c`, the maximal residual order.
* The companion has maximal order: its order is at most its mark at every such prime, and equal to
  its mark on its cosupport.

The remaining case `c = 0`, in which `N` has order zero along the cosupport of `(I, b)`, is the
monomial case. Then the cosupport lies in the open set `D(N) = Spec R \ V(N)`, on which `N` is
locally the unit ideal (`IsLocalization.AtPrime.map_eq_top_of_not_le`), so that `I` and `M` have
the same localizations there (`TauCeti.MarkedIdeal.map_ideal_eq_map_of_not_le`) and the same order
(`Ideal.orderAt_mul_of_not_le`). This needs no hypothesis on `R`.

## Main definitions

* `TauCeti.MarkedIdeal.companion`: the companion of `(I, b)` relative to factors `M`, `N` and an
  order bound `c > 0`.

## Main results

* `TauCeti.MarkedIdeal.mem_cosupport_companion_iff_le_orderAt`: `p` lies in the cosupport of the
  companion exactly when `N` has order at least `c` and `M` has order at least `b - c` at `p`.
* `TauCeti.MarkedIdeal.cosupport_companion_subset`: the cosupport of the companion lies in that
  of `(I, b)`.
* `TauCeti.MarkedIdeal.cosupport_companion`: the cosupport of the companion is the locus of the
  cosupport of `(I, b)` where `N` has order `c`.
* `TauCeti.MarkedIdeal.orderAt_companion_le_mark` and
  `TauCeti.MarkedIdeal.orderAt_companion_eq_mark`: the companion has maximal order, attained on
  its cosupport.
* `TauCeti.MarkedIdeal.map_ideal_eq_map_of_not_le`: away from the zero locus of `N`, the ideals
  `M N` and `M` have the same localizations.
* `TauCeti.MarkedIdeal.cosupport_eq_inter_compl_zeroLocus`: if `N` has order zero along the
  cosupport of `(M N, b)`, this cosupport is that of `(M, b)` within `D(N)`.

## References

* J. Włodarczyk, *Simple Hironaka resolution in characteristic zero*, J. Amer. Math. Soc. 18
  (2005), Definition 2.1.5 and §3 (Definition 3.0.10 and Steps 2a–2b); arXiv:math/0401401.
-/

public section

namespace TauCeti

namespace MarkedIdeal

open _root_.IsLocalRing Ideal PrimeSpectrum

variable {R : Type*} [CommRing R]

section Companion

variable (P : MarkedIdeal R) (M N : Ideal R) (c : ℕ) [NeZero c]

/-- The companion of a marked ideal `(I, b)` relative to ideals `M`, `N` and a positive integer `c`.
It is the marked sum `(N, c) + (M, b - c) = (N ^ (b - c) + M ^ c, c (b - c))` when `c < b`, and
`(N, c)` when `b ≤ c`. It is used when `I = M * N`, with `c` the maximal order of `N` on the
cosupport of `(I, b)`. -/
def companion : MarkedIdeal R :=
  if h : c < P.mark then
    (⟨N, c, Nat.pos_of_neZero c⟩ : MarkedIdeal R).sum ⟨M, P.mark - c, Nat.sub_pos_of_lt h⟩
  else ⟨N, c, Nat.pos_of_neZero c⟩

/-- For `c < b` the companion is the marked sum `(N, c) + (M, b - c)`. -/
@[simp]
theorem companion_of_lt (h : c < P.mark) :
    P.companion M N c =
      (⟨N, c, Nat.pos_of_neZero c⟩ : MarkedIdeal R).sum ⟨M, P.mark - c, Nat.sub_pos_of_lt h⟩ := by
  simp [companion, h]

/-- For `b ≤ c` the companion is `(N, c)`. -/
@[simp]
theorem companion_of_le (h : P.mark ≤ c) :
    P.companion M N c = ⟨N, c, Nat.pos_of_neZero c⟩ := by
  simp [companion, h.not_gt]

/-- For `c < b` the ideal of the companion is `N ^ (b - c) + M ^ c`. -/
theorem companion_ideal_of_lt (h : c < P.mark) :
    (P.companion M N c).ideal = N ^ (P.mark - c) ⊔ M ^ c := by
  rw [companion_of_lt P M N c h, sum_ideal]

/-- For `c < b` the mark of the companion is `c (b - c)`. -/
theorem companion_mark_of_lt (h : c < P.mark) :
    (P.companion M N c).mark = c * (P.mark - c) := by
  rw [companion_of_lt P M N c h, sum_mark]

/-- For `b ≤ c` the ideal of the companion is `N`. -/
theorem companion_ideal_of_le (h : P.mark ≤ c) : (P.companion M N c).ideal = N := by
  rw [companion_of_le P M N c h]

/-- For `b ≤ c` the mark of the companion is `c`. -/
theorem companion_mark_of_le (h : P.mark ≤ c) : (P.companion M N c).mark = c := by
  rw [companion_of_le P M N c h]

variable {P M N c} {p : PrimeSpectrum R}
  [NoZeroDivisors (maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded]

/-- At a prime whose local ring has an associated graded ring without zero divisors, `p` lies in the
cosupport of the companion exactly when `N` has order at least `c` and `M` has order at least
`b - c` at `p`. The subtraction is truncated, so for `b ≤ c` the condition on `M` is trivial. -/
@[simp high]
theorem mem_cosupport_companion_iff_le_orderAt :
    p ∈ (P.companion M N c).cosupport ↔
      (c : ℕ∞) ≤ N.orderAt p ∧ ((P.mark - c : ℕ) : ℕ∞) ≤ M.orderAt p := by
  rcases lt_or_ge c P.mark with h | h
  · rw [companion_of_lt P M N c h, mem_cosupport_sum_iff, mem_cosupport_iff, mem_cosupport_iff]
  · simp [companion_of_le P M N c h, mem_cosupport_iff, Nat.sub_eq_zero_of_le h]

/-- A prime of the cosupport of the companion of `(M N, b)` lies in the cosupport of `(M N, b)`,
at a prime whose local ring has an associated graded ring without zero divisors. -/
theorem mem_cosupport_of_mem_cosupport_companion (hI : P.ideal = M * N)
    (hp : p ∈ (P.companion M N c).cosupport) : p ∈ P.cosupport := by
  obtain ⟨hN, hM⟩ := mem_cosupport_companion_iff_le_orderAt.1 hp
  rw [mem_cosupport_iff, hI]
  calc (P.mark : ℕ∞) ≤ ((P.mark - c : ℕ) : ℕ∞) + c := by exact_mod_cast le_tsub_add
    _ ≤ M.orderAt p + N.orderAt p := add_le_add hM hN
    _ ≤ (M * N).orderAt p := orderAt_add_le_orderAt_mul M N p

/-- At a prime whose local ring has an associated graded ring without zero divisors, if `N` has
order at most `c` at `p` whenever `p` lies in the cosupport of `(M N, b)`, then `p` lies in the
cosupport of the companion exactly when it lies in the cosupport of `(M N, b)` and `N` has order
exactly `c` there. -/
theorem mem_cosupport_companion_iff (hI : P.ideal = M * N)
    (hN : p ∈ P.cosupport → N.orderAt p ≤ c) :
    p ∈ (P.companion M N c).cosupport ↔ p ∈ P.cosupport ∧ N.orderAt p = c := by
  refine ⟨fun hp ↦ ?_, fun ⟨hP, hNc⟩ ↦ ?_⟩
  · have hP := mem_cosupport_of_mem_cosupport_companion hI hp
    exact ⟨hP, (hN hP).antisymm (mem_cosupport_companion_iff_le_orderAt.1 hp).1⟩
  · rw [mem_cosupport_iff, hI, orderAt_mul, hNc] at hP
    refine mem_cosupport_companion_iff_le_orderAt.2 ⟨hNc.ge, ?_⟩
    rw [ENat.natCast_sub]
    exact tsub_le_iff_right.2 hP

/-- At a prime whose local ring has an associated graded ring without zero divisors, if `N` has
order at most `c` at `p` whenever `p` lies in the cosupport of `(M N, b)`, the companion has order
at most its mark at `p`. Thus a companion built from an order bound `c` on the cosupport has
maximal order. -/
theorem orderAt_companion_le_mark (hI : P.ideal = M * N)
    (hN : p ∈ P.cosupport → N.orderAt p ≤ c) :
    (P.companion M N c).ideal.orderAt p ≤ (P.companion M N c).mark := by
  rcases lt_or_ge c P.mark with h | h
  · rw [companion_ideal_of_lt P M N c h, companion_mark_of_lt P M N c h, orderAt_sup,
      orderAt_pow, orderAt_pow]
    -- Either `N` has order at most `c`, or `M` has order at most `b - c`: otherwise `p` lies in the
    -- cosupport of `(M N, b)`, where `N` has order at most `c`.
    have key : N.orderAt p ≤ c ∨ M.orderAt p ≤ (P.mark - c : ℕ) := by
      by_contra! hlt
      refine hlt.1.not_ge (hN ?_)
      rw [mem_cosupport_iff, hI, orderAt_mul, ← Nat.sub_add_cancel h.le, Nat.cast_add]
      exact add_le_add hlt.2.le hlt.1.le
    rcases key with hNc | hMc
    · refine min_le_of_left_le ((nsmul_le_nsmul_right hNc _).trans_eq ?_)
      rw [nsmul_eq_mul, Nat.cast_mul, mul_comm]
    · refine min_le_of_right_le ((nsmul_le_nsmul_right hMc _).trans_eq ?_)
      rw [nsmul_eq_mul, Nat.cast_mul]
  · rw [companion_ideal_of_le P M N c h, companion_mark_of_le P M N c h]
    by_cases hp : p ∈ P.cosupport
    · exact hN hp
    · rw [mem_cosupport_iff, hI, not_le] at hp
      exact (le_add_self.trans (orderAt_add_le_orderAt_mul M N p)).trans
        (hp.le.trans (Nat.cast_le.2 h))

/-- On its cosupport, the companion has order exactly its mark. -/
theorem orderAt_companion_eq_mark (hI : P.ideal = M * N) (hN : p ∈ P.cosupport → N.orderAt p ≤ c)
    (hp : p ∈ (P.companion M N c).cosupport) :
    (P.companion M N c).ideal.orderAt p = (P.companion M N c).mark :=
  (orderAt_companion_le_mark hI hN).antisymm ((mem_cosupport_iff _ _).1 hp)

end Companion

section Regular

variable {P : MarkedIdeal R} {M N : Ideal R} {c : ℕ} [NeZero c] [IsRegularRing R]

/-- Over a regular ring, the cosupport of the companion of `(M N, b)` lies in the cosupport of
`(M N, b)`. -/
theorem cosupport_companion_subset (hI : P.ideal = M * N) :
    (P.companion M N c).cosupport ⊆ P.cosupport :=
  fun _ hp ↦ mem_cosupport_of_mem_cosupport_companion hI hp

/-- **The cosupport of the companion.** Over a regular ring, if `N` has order at most `c` on the
cosupport of `(M N, b)`, the cosupport of the companion is the locus of that cosupport on which `N`
has order exactly `c`. -/
theorem cosupport_companion (hI : P.ideal = M * N) (hN : ∀ p ∈ P.cosupport, N.orderAt p ≤ c) :
    (P.companion M N c).cosupport = P.cosupport ∩ {p | N.orderAt p = c} := by
  ext p
  exact mem_cosupport_companion_iff hI (hN p)

end Regular

section Monomial

variable {P : MarkedIdeal R} {M N : Ideal R}

/-- In any localization at a prime `p` not containing `N`, the ideal `M N` of `(M N, b)` and the
factor `M` have the same extension, since `N` becomes the unit ideal there. This is
`IsLocalization.AtPrime.map_mul_of_not_le` for the ideal of a marked ideal. No hypothesis on the
ring is needed. -/
theorem map_ideal_eq_map_of_not_le (S : Type*) [CommSemiring S] [Algebra R S]
    (hI : P.ideal = M * N) {p : Ideal R} [p.IsPrime] [IsLocalization.AtPrime S p] (hp : ¬ N ≤ p) :
    P.ideal.map (algebraMap R S) = M.map (algebraMap R S) :=
  hI ▸ IsLocalization.AtPrime.map_mul_of_not_le S M hp

/-- Away from the zero locus of `N`, the marked ideals `(M N, b)` and `(M, b)` have the same
cosupport. No hypothesis on the ring is needed. -/
theorem mem_cosupport_iff_of_not_le (hI : P.ideal = M * N) {p : PrimeSpectrum R}
    (hp : ¬ N ≤ p.asIdeal) :
    p ∈ P.cosupport ↔ p ∈ (⟨M, P.mark, P.mark_pos⟩ : MarkedIdeal R).cosupport := by
  rw [mem_cosupport_iff, mem_cosupport_iff, hI, orderAt_mul_of_not_le M hp]

/-- **The monomial case.** If `N` has order zero at every prime of the cosupport of `(M N, b)`,
this cosupport lies in the open set `D(N)`, complement of the zero locus of `N`, and there it is
the cosupport of `(M, b)`. No hypothesis on the ring is needed. -/
theorem cosupport_eq_inter_compl_zeroLocus (hI : P.ideal = M * N)
    (hN : ∀ p ∈ P.cosupport, N.orderAt p = 0) :
    P.cosupport =
      (⟨M, P.mark, P.mark_pos⟩ : MarkedIdeal R).cosupport ∩ (zeroLocus (N : Set R))ᶜ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_zeroLocus, SetLike.coe_subset_coe]
  refine ⟨fun hp ↦ ?_, fun ⟨hp, hNp⟩ ↦ (mem_cosupport_iff_of_not_le hI hNp).2 hp⟩
  have hNp : ¬ N ≤ p.asIdeal := (orderAt_eq_zero_iff N p).1 (hN p hp)
  exact ⟨(mem_cosupport_iff_of_not_le hI hNp).1 hp, hNp⟩

end Monomial

end MarkedIdeal

end TauCeti
