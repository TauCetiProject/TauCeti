/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Witt vectors modulo `p`

Let `R` be a commutative ring. This file studies the reductions `W(R) / p` and `W_n(R) / p`, which
are `ModP (WittVector p R) p` and `ModP (TruncatedWittVector p n R) p`, with the maps induced by
the Verschiebung and the Frobenius.

Modulo `p`, the Frobenius of `W(R)` is the `p`-th power map, so the projection formula becomes
`x V(y) = V(x ^ p y)`, and `V(x) V(y) = 0`. The last statement says that the image of `V`, which is
the kernel of the zeroth coordinate `W_(n+1)(R) / p → R / p`, has square zero. Hence `x V(y)` only
depends on `y` and on the zeroth coordinate of `x`, and `x` is a unit exactly when its zeroth
coordinate is. If `p` is a nonzerodivisor of `R`, then `V` is still injective modulo `p`, so that
`0 → W_n(R) / p → W_(n+1)(R) / p → R / p → 0` is exact.

## Main definitions

* `WittVector.verschiebungModP`, `TruncatedWittVector.verschiebungModP`: the Verschiebung on
  `W(R) / p`, and from `W_n(R) / p` to `W_(n+1)(R) / p`.
* `TruncatedWittVector.constantCoeffModP`: the zeroth coordinate `W_(n+1)(R) / p → R / p`.

## Main results

* `WittVector.mul_iterate_verschiebungModP`: `x V^s(y) = V^s(x ^ (p ^ s) y)`.
* `TruncatedWittVector.constantCoeffModP_eq_zero_iff_exists_verschiebungModP`: the kernel of the
  zeroth coordinate is the image of the Verschiebung.
* `TruncatedWittVector.verschiebungModP_injective`: the Verschiebung is injective modulo `p` when
  `p` is a nonzerodivisor of `R`.
* `TruncatedWittVector.isUnit_iff_isUnit_constantCoeffModP`: units are detected by the zeroth
  coordinate.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §3.1.
-/

public section

noncomputable section

open scoped nonZeroDivisors

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- Modulo `p`, the Witt vector Frobenius is the `p`-th power map. -/
theorem map_frobenius_modP (x : ModP (𝕎 R) p) : ModP.map p frobenius x = x ^ p := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [ModP.map_mk, ← map_pow, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  exact (isFrobeniusLift_frobenius p R).dvd_sub_pow x

/-- The Verschiebung of `W(R)` modulo `p`. -/
def verschiebungModP : ModP (𝕎 R) p →+ ModP (𝕎 R) p :=
  ModP.mapAddMonoidHom p verschiebung

@[simp]
theorem verschiebungModP_mk (x : 𝕎 R) :
    verschiebungModP (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (verschiebung x) :=
  ModP.mapAddMonoidHom_mk ..

@[simp]
theorem iterate_verschiebungModP_mk (s : ℕ) (x : 𝕎 R) :
    verschiebungModP^[s] (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (verschiebung^[s] x) :=
  (Function.Semiconj.iterate_right (f := Ideal.Quotient.mk _)
    (fun x ↦ (verschiebungModP_mk x).symm) s x).symm

/-- The projection formula modulo `p`: `x V(y) = V(x ^ p y)`. -/
theorem mul_verschiebungModP (x y : ModP (𝕎 R) p) :
    x * verschiebungModP y = verschiebungModP (x ^ p * y) := by
  rw [← map_frobenius_modP]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [ModP.map_mk, ← map_mul, verschiebungModP_mk, verschiebungModP_mk, ← map_mul, mul_comm x,
    ← verschiebung_mul_frobenius, mul_comm y]

/-- The iterated projection formula modulo `p`: `x V^s(y) = V^s(x ^ (p ^ s) y)`. -/
theorem mul_iterate_verschiebungModP (s : ℕ) (x y : ModP (𝕎 R) p) :
    x * verschiebungModP^[s] y = verschiebungModP^[s] (x ^ p ^ s * y) := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mul_verschiebungModP, ih,
      ← pow_mul, ← pow_succ']

/-- Products of two Verschiebungen vanish modulo `p`, because `V(x) V(y) = p V(x y)`. -/
@[simp]
theorem verschiebungModP_mul_verschiebungModP (x y : ModP (𝕎 R) p) :
    verschiebungModP x * verschiebungModP y = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [verschiebungModP_mk, verschiebungModP_mk, ← map_mul, verschiebung_mul_verschiebung,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- The kernel of the zeroth coordinate `W(R) / p → R / p` is the image of the Verschiebung. -/
theorem map_constantCoeff_modP_eq_zero_iff_exists_verschiebungModP {x : ModP (𝕎 R) p} :
    ModP.map p constantCoeff x = 0 ↔ ∃ y, verschiebungModP y = x := by
  constructor
  · intro hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [ModP.map_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, rfl⟩ := constantCoeff_surjective p a
    -- `x - p b` has zeroth coordinate `0`, so it is a Verschiebung.
    have h : x - (p : 𝕎 R) * b = verschiebung (shift (x - (p : 𝕎 R) * b) 1) := by
      refine eq_iterate_verschiebung (n := 1) fun i hi ↦ ?_
      rw [Nat.lt_one_iff.mp hi, ← constantCoeff_apply, map_sub, map_mul, map_natCast, ha, sub_self]
    refine ⟨Ideal.Quotient.mk _ (shift (x - (p : 𝕎 R) * b) 1), ?_⟩
    rw [verschiebungModP_mk, ← h, Ideal.Quotient.mk_eq_mk_iff_sub_mem, sub_sub_cancel_left]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp [constantCoeff_apply]

end WittVector

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- The Verschiebung `W_n(R) → W_(n+1)(R)` modulo `p`. -/
def verschiebungModP (n : ℕ) :
    ModP (TruncatedWittVector p n R) p →+ ModP (TruncatedWittVector p (n + 1) R) p :=
  ModP.mapAddMonoidHom p (verschiebung n)

@[simp]
theorem verschiebungModP_mk (x : TruncatedWittVector p n R) :
    verschiebungModP n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (verschiebung n x) :=
  ModP.mapAddMonoidHom_mk ..

/-- Truncation commutes with the Verschiebung modulo `p`. -/
@[simp]
theorem map_wittVector_truncate_verschiebungModP (x : ModP (WittVector p R) p) :
    ModP.map p (WittVector.truncate (n + 1)) (WittVector.verschiebungModP x) =
      verschiebungModP n (ModP.map p (WittVector.truncate n) x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- Restricting the truncation of an element of `W(R) / p` gives its truncation. -/
@[simp]
theorem map_truncate_map_wittVector_truncate {m : ℕ} (h : n ≤ m) (x : ModP (WittVector p R) p) :
    ModP.map p (truncate h) (ModP.map p (WittVector.truncate m) x) =
      ModP.map p (WittVector.truncate n) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- Restriction commutes with the Verschiebung modulo `p`. -/
@[simp]
theorem map_truncate_verschiebungModP {m : ℕ} (h : n ≤ m)
    (x : ModP (TruncatedWittVector p m R) p) :
    ModP.map p (truncate (Nat.succ_le_succ h)) (verschiebungModP m x) =
      verschiebungModP n (ModP.map p (truncate h) x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- The Verschiebung modulo `p` is natural in the ring `R`. -/
@[simp]
theorem map_map_verschiebungModP (f : R →+* S) (x : ModP (TruncatedWittVector p n R) p) :
    ModP.map p (map (n + 1) f) (verschiebungModP n x) =
      verschiebungModP n (ModP.map p (map n f) x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- The iterated Verschiebung modulo `p` at finite length is induced by the iterate on
`W(R) / p`. -/
theorem mapAddMonoidHom_iterateVerschiebung_map_wittVector_truncate (n s : ℕ)
    (a : ModP (WittVector p R) p) :
    ModP.mapAddMonoidHom p (iterateVerschiebung n s) (ModP.map p (WittVector.truncate n) a) =
      ModP.map p (WittVector.truncate (n + s)) (WittVector.verschiebungModP^[s] a) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp

/-- One more iteration applies the Verschiebung modulo `p` at the current length. -/
theorem mapAddMonoidHom_iterateVerschiebung_succ (n s : ℕ) :
    ModP.mapAddMonoidHom p (iterateVerschiebung (R := R) n (s + 1)) =
      (verschiebungModP (n + s)).comp (ModP.mapAddMonoidHom p (iterateVerschiebung n s)) := by
  rw [iterateVerschiebung_succ, ModP.mapAddMonoidHom_comp, verschiebungModP]

/-- The iterated projection formula at finite length modulo `p`:
`x V^s(y) = V^s(x ^ (p ^ s) y)`, with `x` restricted on the right-hand side. -/
theorem mul_mapAddMonoidHom_iterateVerschiebung (s : ℕ)
    (x : ModP (TruncatedWittVector p (n + s) R) p) (y : ModP (TruncatedWittVector p n R) p) :
    x * ModP.mapAddMonoidHom p (iterateVerschiebung n s) y =
      ModP.mapAddMonoidHom p (iterateVerschiebung n s)
        (ModP.map p (truncate (Nat.le_add_right n s)) x ^ p ^ s * y) := by
  obtain ⟨x, rfl⟩ := ModP.map_surjective p (WittVector.truncate_surjective p _ R) x
  obtain ⟨y, rfl⟩ := ModP.map_surjective p (WittVector.truncate_surjective p _ R) y
  rw [map_truncate_map_wittVector_truncate, ← map_pow, ← map_mul,
    mapAddMonoidHom_iterateVerschiebung_map_wittVector_truncate,
    mapAddMonoidHom_iterateVerschiebung_map_wittVector_truncate,
    ← WittVector.mul_iterate_verschiebungModP, map_mul]

/-- Modulo `p`, the Frobenius `W_(n+1)(R) → W_n(R)` is the `p`-th power of the truncation. -/
theorem map_frobenius_modP (x : ModP (TruncatedWittVector p (n + 1) R) p) :
    ModP.map p (frobenius n) x = ModP.map p (truncate n.le_succ) x ^ p := by
  obtain ⟨x, rfl⟩ := ModP.map_surjective p (WittVector.truncate_surjective p _ R) x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa using congrArg (ModP.map p (WittVector.truncate n))
    (WittVector.map_frobenius_modP (Ideal.Quotient.mk _ x))

/-- The projection formula `x V(y) = V(F(x) y)` modulo `p`. -/
theorem mul_verschiebungModP (x : ModP (TruncatedWittVector p (n + 1) R) p)
    (y : ModP (TruncatedWittVector p n R) p) :
    x * verschiebungModP n y = verschiebungModP n (ModP.map p (frobenius n) x * y) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [ModP.map_mk, ← map_mul, verschiebungModP_mk, verschiebungModP_mk, ← map_mul, mul_comm x,
    ← verschiebung_mul_frobenius, mul_comm y]

/-- The composite `F V`, which is multiplication by `p`, vanishes modulo `p`. -/
@[simp]
theorem map_frobenius_verschiebungModP (x : ModP (TruncatedWittVector p n R) p) :
    ModP.map p (frobenius n) (verschiebungModP n x) = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [verschiebungModP_mk, ModP.map_mk, frobenius_verschiebung, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- Products of two Verschiebungen vanish modulo `p`. -/
@[simp]
theorem verschiebungModP_mul_verschiebungModP (x y : ModP (TruncatedWittVector p n R) p) :
    verschiebungModP n x * verschiebungModP n y = 0 := by
  rw [mul_verschiebungModP, map_frobenius_verschiebungModP, zero_mul, map_zero]

/-- The zeroth Witt coordinate modulo `p`, as a ring homomorphism `W_(n+1)(R) / p → R / p`. -/
def constantCoeffModP (n : ℕ) : ModP (TruncatedWittVector p (n + 1) R) p →+* ModP R p :=
  ModP.map p constantCoeff

@[simp]
theorem constantCoeffModP_mk (x : TruncatedWittVector p (n + 1) R) :
    constantCoeffModP n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (x.coeff 0) := by
  rw [constantCoeffModP, ModP.map_mk, constantCoeff_apply]

/-- The zeroth coordinate modulo `p` is natural in the ring `R`. -/
@[simp]
theorem constantCoeffModP_map_map (f : R →+* S) (x : ModP (TruncatedWittVector p (n + 1) R) p) :
    constantCoeffModP n (ModP.map p (map (n + 1) f) x) = ModP.map p f (constantCoeffModP n x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- Restriction preserves the zeroth coordinate modulo `p`. -/
@[simp]
theorem constantCoeffModP_map_truncate {m : ℕ} (h : n + 1 ≤ m + 1)
    (x : ModP (TruncatedWittVector p (m + 1) R) p) :
    constantCoeffModP n (ModP.map p (truncate h) x) = constantCoeffModP m x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- Truncation preserves the zeroth coordinate modulo `p`. -/
@[simp]
theorem constantCoeffModP_map_wittVector_truncate (x : ModP (WittVector p R) p) :
    constantCoeffModP n (ModP.map p (WittVector.truncate (n + 1)) x) =
      ModP.map p WittVector.constantCoeff x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [WittVector.constantCoeff_apply]

/-- **The kernel of the zeroth coordinate modulo `p`** is the image of the Verschiebung. -/
theorem constantCoeffModP_eq_zero_iff_exists_verschiebungModP
    {x : ModP (TruncatedWittVector p (n + 1) R) p} :
    constantCoeffModP n x = 0 ↔ ∃ y, verschiebungModP n y = x := by
  constructor
  · intro hx
    obtain ⟨x, rfl⟩ := ModP.map_surjective p (WittVector.truncate_surjective p _ R) x
    rw [constantCoeffModP_map_wittVector_truncate] at hx
    obtain ⟨y, rfl⟩ :=
      WittVector.map_constantCoeff_modP_eq_zero_iff_exists_verschiebungModP.mp hx
    exact ⟨_, (map_wittVector_truncate_verschiebungModP y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp

@[simp]
theorem constantCoeffModP_verschiebungModP (x : ModP (TruncatedWittVector p n R) p) :
    constantCoeffModP n (verschiebungModP n x) = 0 :=
  constantCoeffModP_eq_zero_iff_exists_verschiebungModP.mpr ⟨x, rfl⟩

theorem constantCoeffModP_surjective (n : ℕ) :
    Function.Surjective (constantCoeffModP (p := p) (R := R) n) :=
  ModP.map_surjective p constantCoeff_surjective

/-- **The Verschiebung is injective modulo `p`** when `p` is a nonzerodivisor of `R`. It is not
injective for `R = 𝔽_p` and `n = 1`: there `V(1) = p` in `W_2(𝔽_p)`, while `1 ≠ 0` in
`W_1(𝔽_p) / p = 𝔽_p`. -/
theorem verschiebungModP_injective (hp : (p : R) ∈ R⁰) (n : ℕ) :
    Function.Injective (verschiebungModP (p := p) (R := R) n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [verschiebungModP_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  -- The zeroth coordinate of `y` is killed by `p`, so `y` is a Verschiebung.
  have h₀ : y.coeff 0 = 0 := by
    have h := congrArg constantCoeff hy
    rw [map_mul, map_natCast, constantCoeff_apply, constantCoeff_apply,
      verschiebung_coeff_zero] at h
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hp).mp h.symm
  obtain ⟨z, rfl⟩ := coeff_zero_eq_zero_iff_exists_verschiebung.mp h₀
  rw [← nsmul_eq_mul, ← map_nsmul] at hy
  rw [verschiebung_injective n hy, nsmul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- Modulo `p`, the Frobenius `F(x)` only depends on the zeroth coordinate of `x`. -/
theorem map_frobenius_modP_congr {x x' : ModP (TruncatedWittVector p (n + 1) R) p}
    (h : constantCoeffModP n x = constantCoeffModP n x') :
    ModP.map p (frobenius n) x = ModP.map p (frobenius n) x' := by
  obtain ⟨z, hz⟩ := constantCoeffModP_eq_zero_iff_exists_verschiebungModP.mp
    (show constantCoeffModP n (x - x') = 0 by rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← hz, map_frobenius_verschiebungModP]

/-- Modulo `p`, a product `x V(y)` only depends on `y` and on the zeroth coordinate of `x`. -/
theorem mul_verschiebungModP_congr {x x' : ModP (TruncatedWittVector p (n + 1) R) p}
    (h : constantCoeffModP n x = constantCoeffModP n x')
    (y : ModP (TruncatedWittVector p n R) p) :
    x * verschiebungModP n y = x' * verschiebungModP n y := by
  rw [mul_verschiebungModP, mul_verschiebungModP, map_frobenius_modP_congr h]

/-- **Units of `W_(n+1)(R) / p`** are detected by the zeroth coordinate, because the kernel of the
zeroth coordinate has square zero. -/
theorem isUnit_iff_isUnit_constantCoeffModP {x : ModP (TruncatedWittVector p (n + 1) R) p} :
    IsUnit x ↔ IsUnit (constantCoeffModP n x) := by
  have := (constantCoeffModP (p := p) (R := R) n).isLocalHom_of_surjective_of_isNilpotent_ker
    (constantCoeffModP_surjective n) fun x hx ↦ by
      obtain ⟨y, rfl⟩ := constantCoeffModP_eq_zero_iff_exists_verschiebungModP.mp hx
      exact ⟨2, by rw [sq, verschiebungModP_mul_verschiebungModP]⟩
  exact (isUnit_map_iff (constantCoeffModP n) x).symm

end TruncatedWittVector
