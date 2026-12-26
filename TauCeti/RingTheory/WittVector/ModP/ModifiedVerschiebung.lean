/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.ModP.ResidueCoefficient
public import TauCeti.RingTheory.WittVector.ResidueAlgebra

import TauCeti.RingTheory.WittVector.Teichmuller.Congruence

/-!
# The modified Verschiebung on Witt vectors modulo `p`

Let `R` be a commutative ring and `v : R`. The modified Verschiebung is the additive map
`T(a) = [v] V(a)` on `W(R) / p`, and from `W_n(R) / p` to `W_(n+1)(R) / p`. It is used for a
uniformizer `π` of a ring of mixed characteristic with Eisenstein equation `π ^ e = -p v`: for odd
`p` one then has `T(1) = [π] ^ e`, so that `T` can be computed from powers of `[π]`, whereas
`V(1) = [-p]` involves the unit `v`.

Modulo `p` a product `x V(a)` only depends on `a` and on the zeroth coordinate of `x`. So
`T(a) = U V(a)` for every `U` with zeroth coordinate `v`
(`TauCeti.TruncatedWittVector.modifiedVerschiebung_eq_mul`). Hesselholt and Madsen write
`v = θ(π)` for a polynomial `θ` with coefficients in the Witt vectors of the residue field, and use
`U = θ([π])` (`TauCeti.TruncatedWittVector.modifiedVerschiebung_aeval`).

The `s`-fold iterates satisfy `x T^s(a) = T^s(x ^ (p ^ s) a)`, and `T^s(a) T^t(b) = 0` for
`s, t > 0`. They agree with the iterates of `V` up to the explicit coefficient
`[v] ^ (p + p ^ 2 + ⋯ + p ^ s)`. At finite length the iterates are the composites
`W_n(R) / p → W_(n+1)(R) / p → ⋯ → W_(n+s)(R) / p`, and they are induced by the iterates on
`W(R) / p`.

## Main definitions

* `TauCeti.WittVector.modifiedVerschiebung`: the endomorphism `T` of `W(R) / p`.
* `TauCeti.TruncatedWittVector.modifiedVerschiebung`: the map `T : W_n(R) / p → W_(n+1)(R) / p`.
* `TauCeti.TruncatedWittVector.iterateModifiedVerschiebung`: its iterates
  `W_n(R) / p → W_(n+s)(R) / p`.

## Main results

* `TauCeti.WittVector.mul_iterate_modifiedVerschiebung`: `x T^s(a) = T^s(x ^ (p ^ s) a)`.
* `TauCeti.WittVector.iterate_modifiedVerschiebung_mul_iterate`: `T^s(a) T^t(b) = 0` for `s, t ≠ 0`.
* `TauCeti.WittVector.iterate_modifiedVerschiebung_eq`,
  `TauCeti.TruncatedWittVector.iterateModifiedVerschiebung_succ_eq`: the iterates in terms of `V^s`.
* `TauCeti.WittVector.modifiedVerschiebung_one`: `T(1) = [π] ^ e` if `π ^ e = -p v`, for odd `p`.
* `TauCeti.WittVector.iterate_modifiedVerschiebung_teichmuller_pow_add`:
  `T^s([π] ^ (e + i)) = T^(s+1)([π] ^ (p i))`.
* `TauCeti.TruncatedWittVector.modifiedVerschiebung_aeval`: `T(a) = θ([π]) V(a)` for `v = θ(π)`.
* `TauCeti.TruncatedWittVector.isUnit_eval₂_residueCoeffHom`: `θ([π])` is a unit when `θ(π)` is.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §3.1.
-/

public section

noncomputable section

open Polynomial
open scoped nonZeroDivisors

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- **The modified Verschiebung** `T(a) = [v] V(a)` of `W(R) / p`, for `v : R`. -/
def modifiedVerschiebung (v : R) : ModP (𝕎 R) p →+ ModP (𝕎 R) p :=
  (AddMonoidHom.mulLeft (Ideal.Quotient.mk _ (teichmuller p v))).comp verschiebungModP

theorem modifiedVerschiebung_apply (v : R) (a : ModP (𝕎 R) p) :
    modifiedVerschiebung v a = Ideal.Quotient.mk _ (teichmuller p v) * verschiebungModP a :=
  (rfl)

/-- For `v = 1` the modified Verschiebung is the Verschiebung. -/
@[simp]
theorem modifiedVerschiebung_one_left :
    modifiedVerschiebung (1 : R) = verschiebungModP (p := p) :=
  AddMonoidHom.ext fun a ↦ by simp [modifiedVerschiebung_apply]

/-- `x T(a) = T(x ^ p a)`. -/
theorem mul_modifiedVerschiebung (v : R) (x a : ModP (𝕎 R) p) :
    x * modifiedVerschiebung v a = modifiedVerschiebung v (x ^ p * a) := by
  rw [modifiedVerschiebung_apply, modifiedVerschiebung_apply, mul_left_comm, mul_verschiebungModP]

/-- Products of two iterates of the modified Verschiebung, both with a positive number of steps,
vanish modulo `p`. -/
theorem iterate_modifiedVerschiebung_mul_iterate (v : R) {s t : ℕ} (hs : s ≠ 0) (ht : t ≠ 0)
    (a b : ModP (𝕎 R) p) :
    (modifiedVerschiebung v)^[s] a * (modifiedVerschiebung v)^[t] b = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', modifiedVerschiebung_apply,
    modifiedVerschiebung_apply, mul_mul_mul_comm, verschiebungModP_mul_verschiebungModP, mul_zero]

/-- **The iterates of the modified Verschiebung** are those of the Verschiebung up to an explicit
power of `[v]`: `T^s(a) = V^s([v] ^ (p + p ^ 2 + ⋯ + p ^ s) a)`. -/
theorem iterate_modifiedVerschiebung_eq (v : R) (s : ℕ) (a : ModP (𝕎 R) p) :
    (modifiedVerschiebung v)^[s] a = verschiebungModP^[s]
      (Ideal.Quotient.mk _ (teichmuller p v) ^ (∑ j ∈ Finset.range s, p ^ (j + 1)) * a) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, modifiedVerschiebung_apply,
      ← Function.iterate_succ_apply' (f := verschiebungModP), mul_iterate_verschiebungModP,
      ← mul_assoc, ← pow_add, Finset.sum_range_succ, add_comm]

/-- `x T^s(a) = T^s(x ^ (p ^ s) a)`. -/
theorem mul_iterate_modifiedVerschiebung (v : R) (s : ℕ) (x a : ModP (𝕎 R) p) :
    x * (modifiedVerschiebung v)^[s] a = (modifiedVerschiebung v)^[s] (x ^ p ^ s * a) := by
  rw [iterate_modifiedVerschiebung_eq, iterate_modifiedVerschiebung_eq,
    mul_iterate_verschiebungModP, mul_left_comm]

/-- **The value at `1`.** If `π ^ e = -p v` and `p` is odd, then `T(1) = [π] ^ e` modulo `p`. For
`p = 2` this fails in Witt vectors of length `3` over `ℤ`, for `π = -2`, `v = 1` and `e = 1`. -/
theorem modifiedVerschiebung_one (hp₂ : p ≠ 2) {π v : R} {e : ℕ} (h : π ^ e = -(p * v)) :
    modifiedVerschiebung v 1 = (Ideal.Quotient.mk _ (teichmuller p π) ^ e : ModP (𝕎 R) p) := by
  have hV : verschiebungModP 1 =
      (Ideal.Quotient.mk _ (teichmuller p (-(p : R))) : ModP (𝕎 R) p) := by
    rw [← map_one (Ideal.Quotient.mk _), verschiebungModP_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
      Ideal.mem_span_singleton]
    exact natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast hp₂
  rw [modifiedVerschiebung_apply, hV, ← map_mul, ← map_mul, ← map_pow, ← map_pow, h, mul_neg,
    mul_comm v]

/-- **Reduction of large exponents.** If `π ^ e = -p v` and `p` is odd, then
`T^s([π] ^ (e + i)) = T^(s+1)([π] ^ (p i))` modulo `p`. -/
theorem iterate_modifiedVerschiebung_teichmuller_pow_add (hp₂ : p ≠ 2) {π v : R} {e : ℕ}
    (h : π ^ e = -(p * v)) (s i : ℕ) :
    (modifiedVerschiebung v)^[s] (Ideal.Quotient.mk _ (teichmuller p π) ^ (e + i)) =
      (modifiedVerschiebung v)^[s + 1] (Ideal.Quotient.mk _ (teichmuller p π) ^ (p * i)) := by
  rw [Function.iterate_succ_apply, pow_add, ← modifiedVerschiebung_one hp₂ h, mul_comm,
    mul_modifiedVerschiebung, mul_one, ← pow_mul, mul_comm i]

/-- `[π] ^ i T^t([π] ^ j) = T^t([π] ^ (p ^ t i + j))` modulo `p`. -/
theorem teichmuller_pow_mul_iterate_modifiedVerschiebung (π v : R) (i j t : ℕ) :
    Ideal.Quotient.mk _ (teichmuller p π) ^ i *
        (modifiedVerschiebung v)^[t] (Ideal.Quotient.mk _ (teichmuller p π) ^ j) =
      (modifiedVerschiebung v)^[t] (Ideal.Quotient.mk _ (teichmuller p π) ^ (p ^ t * i + j)) := by
  rw [mul_iterate_modifiedVerschiebung, ← pow_mul, ← pow_add, mul_comm i]

end TauCeti.WittVector

namespace TauCeti.TruncatedWittVector

open _root_.TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

/-- **The modified Verschiebung** `T(a) = [v] V(a)` from `W_n(R) / p` to `W_(n+1)(R) / p`, for
`v : R`. -/
def modifiedVerschiebung (v : R) (n : ℕ) :
    ModP (TruncatedWittVector p n R) p →+ ModP (TruncatedWittVector p (n + 1) R) p :=
  (AddMonoidHom.mulLeft (Ideal.Quotient.mk _ (teichmuller p (n + 1) v))).comp (verschiebungModP n)

variable {n : ℕ}

theorem modifiedVerschiebung_apply (v : R) (a : ModP (TruncatedWittVector p n R) p) :
    modifiedVerschiebung v n a =
      Ideal.Quotient.mk _ (teichmuller p (n + 1) v) * verschiebungModP n a :=
  (rfl)

/-- For `v = 1` the modified Verschiebung is the Verschiebung. -/
@[simp]
theorem modifiedVerschiebung_one_left :
    modifiedVerschiebung (1 : R) n = verschiebungModP (p := p) n :=
  AddMonoidHom.ext fun a ↦ by simp [modifiedVerschiebung_apply]

/-- `T(a) = U V(a)` for every `U` in `W_(n+1)(R) / p` with zeroth coordinate `v` modulo `p`. -/
theorem modifiedVerschiebung_eq_mul {v : R} {U : ModP (TruncatedWittVector p (n + 1) R) p}
    (hU : constantCoeffModP n U = Ideal.Quotient.mk _ v)
    (a : ModP (TruncatedWittVector p n R) p) :
    modifiedVerschiebung v n a = U * verschiebungModP n a := by
  rw [modifiedVerschiebung_apply]
  exact mul_verschiebungModP_congr (by simp [hU]) a

/-- Truncation commutes with the modified Verschiebung. -/
@[simp]
theorem map_wittVector_truncate_modifiedVerschiebung (v : R) (a : ModP (WittVector p R) p) :
    ModP.map p (WittVector.truncate (n + 1)) (WittVector.modifiedVerschiebung v a) =
      modifiedVerschiebung v n (ModP.map p (WittVector.truncate n) a) := by
  simp [WittVector.modifiedVerschiebung_apply, modifiedVerschiebung_apply]

/-- **The value at `1` at finite length.** If `π ^ e = -p v` and `p` is odd, then `T(1) = [π] ^ e`
modulo `p`. -/
theorem modifiedVerschiebung_one (hp₂ : p ≠ 2) {π v : R} {e : ℕ} (h : π ^ e = -(p * v)) :
    modifiedVerschiebung (p := p) v n 1 =
      Ideal.Quotient.mk _ (teichmuller p (n + 1) π) ^ e := by
  rw [← map_one (ModP.map p (WittVector.truncate n)),
    ← map_wittVector_truncate_modifiedVerschiebung, WittVector.modifiedVerschiebung_one hp₂ h,
    map_pow, ModP.map_mk, wittVector_truncate_teichmuller]

/-- Restriction commutes with the modified Verschiebung. -/
@[simp]
theorem map_truncate_modifiedVerschiebung (v : R) {m : ℕ} (h : n + 1 ≤ m + 1)
    (a : ModP (TruncatedWittVector p m R) p) :
    ModP.map p (truncate h) (modifiedVerschiebung v m a) =
      modifiedVerschiebung v n (ModP.map p (truncate (Nat.le_of_succ_le_succ h)) a) := by
  rw [modifiedVerschiebung_apply, map_mul, map_truncate_verschiebungModP, ModP.map_mk,
    truncate_teichmuller, modifiedVerschiebung_apply]

/-- The modified Verschiebung is natural in the ring `R`. -/
@[simp]
theorem map_map_modifiedVerschiebung (f : R →+* S) (v : R)
    (a : ModP (TruncatedWittVector p n R) p) :
    ModP.map p (map (n + 1) f) (modifiedVerschiebung v n a) =
      modifiedVerschiebung (f v) n (ModP.map p (map n f) a) := by
  rw [modifiedVerschiebung_apply, map_mul, map_map_verschiebungModP, ModP.map_mk,
    map_teichmuller, modifiedVerschiebung_apply]

/-- `x T(a) = T(F(x) a)`. -/
theorem mul_modifiedVerschiebung (v : R) (x : ModP (TruncatedWittVector p (n + 1) R) p)
    (a : ModP (TruncatedWittVector p n R) p) :
    x * modifiedVerschiebung v n a =
      modifiedVerschiebung v n (ModP.map p (frobenius n) x * a) := by
  rw [modifiedVerschiebung_apply, modifiedVerschiebung_apply, mul_left_comm, mul_verschiebungModP]

/-- `F T = 0` modulo `p`. -/
@[simp]
theorem map_frobenius_modifiedVerschiebung (v : R) (a : ModP (TruncatedWittVector p n R) p) :
    ModP.map p (frobenius n) (modifiedVerschiebung v n a) = 0 := by
  rw [modifiedVerschiebung_apply, map_mul, map_frobenius_verschiebungModP, mul_zero]

@[simp]
theorem constantCoeffModP_modifiedVerschiebung (v : R)
    (a : ModP (TruncatedWittVector p n R) p) :
    constantCoeffModP n (modifiedVerschiebung v n a) = 0 := by
  rw [modifiedVerschiebung_apply, map_mul, constantCoeffModP_verschiebungModP, mul_zero]

/-- If `v` is a unit, the kernel of the zeroth coordinate modulo `p` is the image of the modified
Verschiebung. -/
theorem constantCoeffModP_eq_zero_iff_exists_modifiedVerschiebung {v : R} (hv : IsUnit v)
    {x : ModP (TruncatedWittVector p (n + 1) R) p} :
    constantCoeffModP n x = 0 ↔ ∃ a, modifiedVerschiebung v n a = x := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ constantCoeffModP_modifiedVerschiebung v a⟩
  obtain ⟨u, hu⟩ := (hv.map (teichmuller p (n + 1))).map
    (Ideal.Quotient.mk (Ideal.span {(p : TruncatedWittVector p (n + 1) R)}))
  obtain ⟨a, ha⟩ := constantCoeffModP_eq_zero_iff_exists_verschiebungModP.mp
    (show constantCoeffModP n (↑u⁻¹ * x) = 0 by rw [map_mul, h, mul_zero])
  exact ⟨a, by rw [modifiedVerschiebung_apply, ha, ← hu, u.mul_inv_cancel_left]⟩

/-- The modified Verschiebung is injective modulo `p` when `v` is a unit and `p` is a
nonzerodivisor of `R`. -/
theorem modifiedVerschiebung_injective (hp : (p : R) ∈ R⁰) {v : R} (hv : IsUnit v) (n : ℕ) :
    Function.Injective (modifiedVerschiebung (p := p) v n) := fun a b h ↦ by
  rw [modifiedVerschiebung_apply, modifiedVerschiebung_apply] at h
  exact verschiebungModP_injective hp n
    (((hv.map (teichmuller p (n + 1))).map (Ideal.Quotient.mk _)).mul_right_injective h)

/-- The iterated modified Verschiebung `W_n(R) / p → W_(n+s)(R) / p`, which raises the length one
step at a time. -/
def iterateModifiedVerschiebung (v : R) (n : ℕ) : (s : ℕ) →
    ModP (TruncatedWittVector p n R) p →+ ModP (TruncatedWittVector p (n + s) R) p
  | 0 => AddMonoidHom.id _
  | s + 1 => (modifiedVerschiebung v (n + s)).comp (iterateModifiedVerschiebung v n s)

@[simp]
theorem iterateModifiedVerschiebung_zero (v : R) (n : ℕ) :
    iterateModifiedVerschiebung (p := p) v n 0 = AddMonoidHom.id _ :=
  (rfl)

theorem iterateModifiedVerschiebung_succ (v : R) (n s : ℕ) :
    iterateModifiedVerschiebung (p := p) v n (s + 1) =
      (modifiedVerschiebung v (n + s)).comp (iterateModifiedVerschiebung v n s) :=
  (rfl)

/-- The iterated modified Verschiebung at finite length is induced by the iterate on
`W(R) / p`. -/
theorem iterateModifiedVerschiebung_map_wittVector_truncate (v : R) (n s : ℕ)
    (a : ModP (WittVector p R) p) :
    iterateModifiedVerschiebung v n s (ModP.map p (WittVector.truncate n) a) =
      ModP.map p (WittVector.truncate (n + s)) ((WittVector.modifiedVerschiebung v)^[s] a) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [iterateModifiedVerschiebung_succ, AddMonoidHom.comp_apply, ih,
      Function.iterate_succ_apply']
    exact (map_wittVector_truncate_modifiedVerschiebung v _).symm

/-- `x T^s(a) = T^s(x ^ (p ^ s) a)`, with `x` restricted to length `n` on the right-hand side. -/
theorem mul_iterateModifiedVerschiebung (v : R) (n s : ℕ)
    (x : ModP (TruncatedWittVector p (n + s) R) p) (a : ModP (TruncatedWittVector p n R) p) :
    x * iterateModifiedVerschiebung v n s a =
      iterateModifiedVerschiebung v n s
        (ModP.map p (truncate (Nat.le_add_right n s)) x ^ p ^ s * a) := by
  obtain ⟨x, rfl⟩ := ModP.map_surjective p (WittVector.truncate_surjective p _ R) x
  obtain ⟨a, rfl⟩ := ModP.map_surjective p (WittVector.truncate_surjective p _ R) a
  rw [map_truncate_map_wittVector_truncate, ← map_pow, ← map_mul,
    iterateModifiedVerschiebung_map_wittVector_truncate,
    iterateModifiedVerschiebung_map_wittVector_truncate,
    ← WittVector.mul_iterate_modifiedVerschiebung, map_mul]

/-- Restriction commutes with the iterated modified Verschiebung. -/
@[simp]
theorem map_truncate_iterateModifiedVerschiebung (v : R) {m n : ℕ} (s : ℕ) (h : n + s ≤ m + s)
    (a : ModP (TruncatedWittVector p m R) p) :
    ModP.map p (truncate h) (iterateModifiedVerschiebung v m s a) =
      iterateModifiedVerschiebung v n s
        (ModP.map p (truncate (Nat.le_of_add_le_add_right h)) a) := by
  obtain ⟨a, rfl⟩ := ModP.map_surjective p (WittVector.truncate_surjective p _ R) a
  simp only [iterateModifiedVerschiebung_map_wittVector_truncate,
    map_truncate_map_wittVector_truncate]

/-- The iterated modified Verschiebung is natural in the ring `R`. -/
@[simp]
theorem map_map_iterateModifiedVerschiebung (f : R →+* S) (v : R) (n s : ℕ)
    (a : ModP (TruncatedWittVector p n R) p) :
    ModP.map p (map (n + s) f) (iterateModifiedVerschiebung v n s a) =
      iterateModifiedVerschiebung (f v) n s (ModP.map p (map n f) a) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [iterateModifiedVerschiebung_succ, iterateModifiedVerschiebung_succ,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← ih]
    exact map_map_modifiedVerschiebung f v _

/-- **The iterates of the modified Verschiebung at finite length**, for `s + 1` steps starting
from `W_n(R) / p`: `T^(s+1)(a) = [v] V^(s+1)([v] ^ (p + p ^ 2 + ⋯ + p ^ s) a)`. As `F` is the
`p`-th power of the restriction modulo `p`, the coefficient of `a` is the product of the
`F^i([v])` for `1 ≤ i ≤ s`, with `[v]` taken in `W_(n+i)(R) / p`. -/
theorem iterateModifiedVerschiebung_succ_eq (v : R) (n s : ℕ)
    (a : ModP (TruncatedWittVector p n R) p) :
    iterateModifiedVerschiebung v n (s + 1) a =
      Ideal.Quotient.mk _ (teichmuller p (n + (s + 1)) v) *
        ModP.mapAddMonoidHom p (iterateVerschiebung n (s + 1))
          (Ideal.Quotient.mk _ (teichmuller p n v) ^ (∑ j ∈ Finset.range s, p ^ (j + 1)) *
            a) := by
  obtain ⟨a, rfl⟩ := ModP.map_surjective p (WittVector.truncate_surjective p n R) a
  rw [iterateModifiedVerschiebung_map_wittVector_truncate, Function.iterate_succ_apply',
    WittVector.iterate_modifiedVerschiebung_eq, WittVector.modifiedVerschiebung_apply,
    ← Function.iterate_succ_apply' (f := WittVector.verschiebungModP), map_mul,
    ← mapAddMonoidHom_iterateVerschiebung_map_wittVector_truncate, map_mul, map_pow, ModP.map_mk,
    ModP.map_mk, wittVector_truncate_teichmuller, wittVector_truncate_teichmuller]

/-- The `s`-fold iterate of the modified Verschiebung vanishes in `W_n(R) / p` for `n ≤ s`. -/
theorem map_wittVector_truncate_iterate_modifiedVerschiebung_eq_zero (v : R) {n s : ℕ} (h : n ≤ s)
    (a : ModP (WittVector p R) p) :
    ModP.map p (WittVector.truncate n) ((WittVector.modifiedVerschiebung v)^[s] a) = 0 := by
  induction n generalizing s with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
    rw [Function.iterate_succ_apply', map_wittVector_truncate_modifiedVerschiebung,
      ih (Nat.le_of_succ_le_succ h), map_zero]

section EisensteinUnit

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
variable {R : Type*} [CommRing R] [Algebra (WittVector p k) R]

attribute [local instance] WittVector.residueAlgebra

/-- The element `θ([π])` of `W_(n+1)(R) / p`, for a polynomial `θ` over `W(k)` whose coefficients
act through the residue coefficient map, has zeroth coordinate `θ(π)`. -/
theorem constantCoeffModP_eval₂_residueCoeffHom (n : ℕ) (θ : (WittVector p k)[X]) (π : R) :
    constantCoeffModP n (θ.eval₂ ((residueCoeffHom p R k (n + 1)).comp WittVector.constantCoeff)
      (Ideal.Quotient.mk _ (teichmuller p (n + 1) π))) = Ideal.Quotient.mk _ (aeval π θ) := by
  rw [hom_eval₂, aeval_def, hom_eval₂, constantCoeffModP_mk, teichmuller_coeff,
    ite_eq_left (Fin.val_zero _)]
  congr 1
  ext z
  simp [WittVector.constantCoeff_apply, WittVector.algebraMap_residueAlgebra_coeff_zero]

/-- **The modified Verschiebung of an Eisenstein polynomial**: for `v = θ(π)`, the modified
Verschiebung is `T(a) = θ([π]) V(a)`, where the coefficients of the polynomial `θ` over `W(k)` act
through the residue coefficient map. -/
theorem modifiedVerschiebung_aeval (n : ℕ) (θ : (WittVector p k)[X]) (π : R)
    (a : ModP (TruncatedWittVector p n R) p) :
    modifiedVerschiebung (aeval π θ) n a =
      θ.eval₂ ((residueCoeffHom p R k (n + 1)).comp WittVector.constantCoeff)
        (Ideal.Quotient.mk _ (teichmuller p (n + 1) π)) * verschiebungModP n a :=
  modifiedVerschiebung_eq_mul (constantCoeffModP_eval₂_residueCoeffHom n θ π) a

/-- If `θ(π)` is a unit of `R`, then `θ([π])` is a unit of `W_(n+1)(R) / p`. -/
theorem isUnit_eval₂_residueCoeffHom (n : ℕ) {θ : (WittVector p k)[X]} {π : R}
    (h : IsUnit (aeval π θ)) :
    IsUnit (θ.eval₂ ((residueCoeffHom p R k (n + 1)).comp WittVector.constantCoeff)
      (Ideal.Quotient.mk _ (teichmuller p (n + 1) π))) := by
  rw [isUnit_iff_isUnit_constantCoeffModP, constantCoeffModP_eval₂_residueCoeffHom]
  exact h.map _

end EisensteinUnit

end TauCeti.TruncatedWittVector
