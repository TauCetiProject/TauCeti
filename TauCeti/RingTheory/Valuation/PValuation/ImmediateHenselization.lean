/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselization.ValuedField
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.RingTheory.Valuation.PValuation.Henselization
import TauCeti.RingTheory.Valuation.PValuation.PadicClosure
import TauCeti.RingTheory.Valuation.PValuation.SameRank
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The henselization of a p-valued field has the same value group

Let `V` be a p-valuation of p-rank `d` on a field `K`, and `(Kʰ, Vʰ)` its henselization. Every
value of `Vʰ` is the value of an element of `K`.

Since `Kʰ / K` is algebraic, every value of `Kʰ` has a power in the value group of `K`, so it is
enough to treat a value whose `ℓ`-th power is a value of `K`, for a prime `ℓ`. As `Vʰ` is
henselian of the same p-rank as `V`, such a value is the value of some `t ∈ Kʰ` with
`c = t ^ ℓ ∈ K`
(`TauCeti.IsPValuation.exists_valuation_eq_and_pow_eq_algebraMap_of_comap_eq`).

* If `c` has the value of some `b ^ ℓ` in the coarse value group, that of `V[1/p]`, then `t / b` is
  a unit of `Vʰ[1/p]`, so its value is a value of `K`
  (`TauCeti.IsPValuation.exists_valuation_eq_algebraMap_of_valuation_away_eq_one`).
* Otherwise let `π ∈ K` have the largest value below `1`. Then `π c` is not an `ℓ`-th power in the
  coarse value group either, so some p-adic closure `M` of `K` contains an `ℓ`-th root `β` of `π c`
  (`TauCeti.IsPValuation.exists_isPadicallyClosed_mem_of_pow_eq`). By the universal property `Kʰ`
  embeds into `M`, and `β / t` is an `ℓ`-th root of `π` in `M`, which is impossible
  (`TauCeti.IsPValuation.pow_ne_algebraMap_of_forall_valuation_le`).

## Main results

* `TauCeti.IsPValuation.exists_valuation_henselization_eq`: every value of the henselization of a
  p-valued field `K` is the value of an element of `K`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §2.
-/

public section

namespace TauCeti.IsPValuation

open ValuationSubring

variable {K : Type*} [Field K] {p d : ℕ} {V : ValuationSubring K}

/-- If `t ∈ Kʰ` has an `ℓ`-th power `c` in `K`, for a prime `ℓ`, then the image of `c` in the
coarse value group is an `ℓ`-th power. -/
private theorem exists_valuation_away_pow_eq_of_pow_eq_algebraMap (hV : IsPValuation p d V) {ℓ : ℕ}
    (hℓ : ℓ.Prime) {t : V.HenselizationField} {c : K} (ht : t ^ ℓ = algebraMap K _ c) :
    ∃ b : K, (V.away p).valuation b ^ ℓ = (V.away p).valuation c := by
  have := hV.charZero
  by_contra! hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp [hℓ.ne_zero])
  obtain ⟨π, hπ0, hπ1, hπmax⟩ := hV.exists_valuation_lt_one_forall_le
  have hπaway : (V.away p).valuation π = 1 :=
    V.valuation_away_eq_one (by exact_mod_cast hV.prime.ne_zero) hπ1.le
      (by simpa using hπmax p hV.valuation_natCast_lt_one)
  -- A p-adic closure `M` of `K` containing an `ℓ`-th root `β` of `π c`.
  obtain ⟨β, hβ⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (π * c)) hℓ.pos
  obtain ⟨M, W, -, hWV, hW, hβM⟩ := hV.exists_isPadicallyClosed_mem_of_pow_eq hℓ (x := π * c)
    (fun a ↦ by rw [map_mul, hπaway, one_mul]; exact hc a) hβ
  have := hW.henselianLocalRing
  have hβ' : (⟨β, hβM⟩ : M) ^ ℓ = algebraMap K M (π * c) := Subtype.ext (by simp [hβ])
  -- Its quotient by the image of `t` is an `ℓ`-th root of `π`.
  refine hV.pow_ne_algebraMap_of_forall_valuation_le hW.isPValuation hWV hπ0 hπ1 hπmax hℓ.one_lt
    (⟨β, hβM⟩ / henselizationLiftAlgHom hWV t) ?_
  rw [div_pow, ← map_pow, ht, AlgHom.commutes, hβ', map_mul,
    mul_div_cancel_right₀ _ (by simpa using hc0)]

/-- An element of `Kʰ` whose value has an `ℓ`-th power in the value group of `K`, for a prime `ℓ`,
has the value of an element of `K`. -/
private theorem exists_valuation_henselization_eq_of_prime (hV : IsPValuation p d V) {ℓ : ℕ}
    (hℓ : ℓ.Prime) {x : V.HenselizationField} {c : K}
    (hx : V.henselization.valuation (x ^ ℓ) = V.henselization.valuation (algebraMap K _ c)) :
    ∃ a : K, V.henselization.valuation x = V.henselization.valuation (algebraMap K _ a) := by
  have hVh := V.comap_henselization
  obtain ⟨t, htx, c', ht⟩ :=
    hV.exists_valuation_eq_and_pow_eq_algebraMap_of_comap_eq hV.henselization hVh hℓ.ne_zero hx
  rw [← htx]
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨0, by simp⟩
  obtain ⟨b, hb⟩ := hV.exists_valuation_away_pow_eq_of_pow_eq_algebraMap hℓ ht
  have hc' : (V.away p).valuation c' ≠ 0 := (Valuation.ne_zero_iff _).mpr fun h ↦ by
    simp [h, ht0, hℓ.ne_zero] at ht
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hc' (by rw [← hb, Valuation.map_zero, zero_pow hℓ.ne_zero])
  -- The `ℓ`-th power of `t / b` is the unit `c' / b ^ ℓ` of `V[1/p]`, so `t / b` is a unit of
  -- `Vʰ[1/p]`.
  have hle : V.away p ≤ (V.henselization.away p).comap (algebraMap K _) := fun z hz ↦ by
    obtain ⟨n, hn⟩ := mem_away_iff.mp hz
    rw [← hVh, mem_comap] at hn
    exact mem_comap.mpr (mem_away_iff.mpr ⟨n, by simpa using hn⟩)
  have hunit : (V.henselization.away p).valuation (t / algebraMap K _ b) = 1 := by
    rw [← pow_eq_one_iff_of_nonneg zero_le hℓ.ne_zero, ← map_pow, div_pow, ht, ← map_pow,
      ← map_div₀]
    exact valuation_map_eq_one hle (by rw [map_div₀, map_pow, hb, div_self hc'])
  obtain ⟨a, ha⟩ := hV.exists_valuation_eq_algebraMap_of_valuation_away_eq_one hV.henselization
    hVh hunit
  refine ⟨a * b, ?_⟩
  rw [map_mul, map_mul, ← ha, ← map_mul, div_mul_cancel₀ _ (by simpa using hb0)]

/-- **The henselization of a p-valued field has the same value group**: every value of the
henselization `Vʰ` of a p-valuation `V` on `K` is the value of an element of `K`. -/
theorem exists_valuation_henselization_eq (hV : IsPValuation p d V) (x : V.HenselizationField) :
    ∃ a : K, V.henselization.valuation x = V.henselization.valuation (algebraMap K _ a) := by
  obtain ⟨n, c, hn, -, hc⟩ :=
    V.henselization.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  rw [← map_pow] at hc
  -- Take the prime factors of `n` away one at a time.
  induction n using Nat.recOnMul generalizing x c with
  | zero => exact absurd hn (lt_irrefl 0)
  | one => exact ⟨c, by simpa using hc⟩
  | prime ℓ hℓ => exact hV.exists_valuation_henselization_eq_of_prime hℓ hc
  | mul m n ihm ihn =>
    obtain ⟨c', hc'⟩ := ihn (x ^ m) c (Nat.pos_of_mul_pos_left hn) (by rwa [← pow_mul])
    exact ihm x c' (Nat.pos_of_mul_pos_right hn) hc'

end TauCeti.IsPValuation
