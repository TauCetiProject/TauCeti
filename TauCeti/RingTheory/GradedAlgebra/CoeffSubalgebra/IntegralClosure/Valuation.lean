/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.IntegralClosure.Basic

import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Valuative description of the integral closure of `⨁ₙ Iₙ tⁿ`

Let `A` be a domain with fraction field `K` and `I : ℕ → Ideal A` a graded family of ideals
(`I₀ = A` and `I_m I_n ⊆ I_{m+n}`), so that `R = ⨁ₙ Iₙ tⁿ = TauCeti.coeffSubalgebra I` is a graded
subalgebra of `A[t]` with `R₀ = A`. This file describes the integral closure of `R` in `A[t]` by
valuations of `K` (`TauCeti.isIntegral_coeffSubalgebra_iff`): a polynomial `∑ fₙ tⁿ` is integral
over `R` exactly when, for every valuation ring `V ⊇ A` of `K` and every `n ≥ 1`, either `fₙ = 0`
or there are `m ≥ 1` and a nonzero `g ∈ I_m` with `m · v(fₙ) ≥ n · v(g)` in additive notation.
Writing `γ_{R,v}` for the infimum of `v(g) / m` over the nonzero `g tᵐ ∈ R` with `m ≥ 1`, this
says `v(fₙ) ≥ n · γ_{R,v}` whenever the infimum is attained, for instance when `R` is finitely
generated over `A`. Mathlib's valuations are multiplicative and order-reversed with respect to the
additive notation, so the inequality reads `v(fₙ)ᵐ ≤ v(g)ⁿ`.

The two implications have different proofs.

* If `f` is integral over `R`, so is each monomial `fₙ tⁿ`
  (`TauCeti.coeffSubalgebra.isIntegral_monomial_coeff`), and `fₙ` is then a root of a monic
  equation whose coefficient of `X ^ i` lies in `I (n (d - i))`
  (`TauCeti.coeffSubalgebra.isIntegral_monomial_iff`). For any valuation `v` of the coefficient
  ring, the ultrametric inequality makes one of the lower terms at least as large as the leading
  one, `v(fₙ) ^ k ≤ v(g)` for some `k ≥ 1` and `g ∈ I (n k)`
  (`TauCeti.coeffSubalgebra.exists_pow_le_of_isIntegral_monomial`).
* Conversely, the integral closure of `R` in the field `L = Frac(A[t])` is the intersection of the
  valuation rings `W` of `L` containing `R`
  (`ValuationSubring.isIntegral_iff_forall_algebraMap_mem`).
  Such a `W` restricts to a valuation ring `V ⊇ A` of `K`, and the inequality for `V` together with
  `g tᵐ ∈ W` puts `(fₙ tⁿ)ᵐ` in `W`, hence `fₙ tⁿ ∈ W`.

Neither direction uses that `R` is finitely generated over `A`.

## Main results

* `TauCeti.coeffSubalgebra.exists_pow_le_of_isIntegral_monomial`: if `b tⁿ` is integral over
  `⨁ₙ Mₙ tⁿ`, then for every valuation `v` there are `k ≥ 1` and `g ∈ M (n k)` with
  `v(b) ^ k ≤ v(g)`.
* `TauCeti.isIntegral_coeffSubalgebra_iff`: the valuative description of the integral closure of
  `⨁ₙ Iₙ tⁿ` in `A[t]`.

## References

* M. Quek, *Logarithmic resolution via weighted toroidal blow-ups*, Algebr. Geom. 9 (2022),
  Proposition 2.9.
* D. Abramovich, M. Temkin and J. Włodarczyk, *Functorial embedded resolution via weighted
  blowings up*, §§2.1–2.3, for valuative `ℚ`-ideals and idealistic exponents.
-/

public section

open Polynomial

namespace TauCeti

namespace coeffSubalgebra

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {M : ℕ → Submodule R B}
  [SetLike.GradedMonoid M]

/-- If `b tⁿ` is integral over `⨁ₙ Mₙ tⁿ`, then for every valuation `v` of `B` there are `k ≥ 1`
and `g ∈ M (n k)` with `v(b) ^ k ≤ v(g)`: in a homogeneous equation `bᵈ + a₁ bᵈ⁻¹ + ⋯ + a_d = 0`
with `aₖ ∈ M (n k)`, some lower term `aₖ bᵈ⁻ᵏ` is at least as large as `bᵈ`. -/
theorem exists_pow_le_of_isIntegral_monomial {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation B Γ₀) {n : ℕ} {b : B}
    (h : IsIntegral (coeffSubalgebra M) (Polynomial.monomial n b : B[X])) :
    ∃ k, 0 < k ∧ ∃ g ∈ M (n * k), v b ^ k ≤ v g := by
  have : Nontrivial B := ⟨⟨1, 0, fun h ↦ one_ne_zero (α := Γ₀) (by simpa using congrArg v h)⟩⟩
  obtain ⟨p, hp, hcoeff, hb⟩ := isIntegral_monomial_iff.mp h
  obtain ⟨i, hi, hle⟩ := hp.exists_apply_pow_le_apply_coeff_of_eval_eq_zero (f := v)
    (fun _ ↦ zero_le) (fun a c ↦ (v.map_mul a c).le) (MulHomClass.isPowMul v) v.map_add hb
  exact ⟨p.natDegree - i, Nat.sub_pos_of_lt hi, p.coeff i, hcoeff i, hle⟩

end coeffSubalgebra

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  (I : ℕ → Ideal A) [SetLike.GradedMonoid I] {f : A[X]}

/-- The forward implication of `isIntegral_coeffSubalgebra_iff`, from the homogeneous equations
of the monomials of `f` and the ultrametric inequality. -/
private theorem valuation_coeff_pow_le_of_isIntegral (hf : IsIntegral (coeffSubalgebra I) f)
    (V : ValuationSubring K) {n : ℕ} (hn : 1 ≤ n) (h0 : f.coeff n ≠ 0) :
    ∃ m, 1 ≤ m ∧ ∃ g ∈ I m, g ≠ 0 ∧
      V.valuation (algebraMap A K (f.coeff n)) ^ m ≤ V.valuation (algebraMap A K g) ^ n := by
  obtain ⟨k, hk, g, hg, hle⟩ := coeffSubalgebra.exists_pow_le_of_isIntegral_monomial
    (V.valuation.comap (algebraMap A K)) (coeffSubalgebra.isIntegral_monomial_coeff hf n)
  simp only [Valuation.comap_apply] at hle
  refine ⟨n * k, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hk.ne'), g, hg, ?_, ?_⟩
  · rintro rfl
    exact h0 ((map_eq_zero_iff _ (IsFractionRing.injective A K)).mp (by simpa [hk.ne'] using hle))
  · rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ zero_le hle n

/-- The reverse implication of `isIntegral_coeffSubalgebra_iff`: every valuation ring `W` of
`Frac(A[t])` containing `⨁ₙ Iₙ tⁿ` contains `f`, since it restricts to a valuation ring of `K`
containing `A`. -/
private theorem isIntegral_of_forall_valuationSubring
    (h : ∀ V : ValuationSubring K, (∀ a : A, algebraMap A K a ∈ V) →
      ∀ n, 1 ≤ n → f.coeff n = 0 ∨ ∃ m, 1 ≤ m ∧ ∃ g ∈ I m, g ≠ 0 ∧
        V.valuation (algebraMap A K (f.coeff n)) ^ m ≤ V.valuation (algebraMap A K g) ^ n) :
    IsIntegral (coeffSubalgebra I) f := by
  have : IsDomain A := IsDomain.of_faithfulSMul A K
  -- Embed `K` into `L = Frac(A[t])` compatibly with `A → A[t]`.
  let L := FractionRing A[X]
  have hinj : Function.Injective ((algebraMap A[X] L).comp C) :=
    (IsFractionRing.injective A[X] L).comp C_injective
  let φ : K →+* L := IsFractionRing.lift hinj
  have hmon (k : ℕ) (a : A) :
      algebraMap A[X] L (monomial k a) = φ (algebraMap A K a) * algebraMap A[X] L X ^ k := by
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, ← map_pow, ← map_mul,
      C_mul_X_pow_eq_monomial]
  refine (isIntegral_algebraMap_iff (A := A[X]) (B := L)).mp ?_
  refine ValuationSubring.isIntegral_iff_forall_algebraMap_mem.mpr fun W hW ↦ ?_
  have hW' (g : A[X]) (hg : g ∈ coeffSubalgebra I) : algebraMap A[X] L g ∈ W := hW ⟨g, hg⟩
  have hAV (a : A) : algebraMap A K a ∈ W.comap φ := by
    rw [ValuationSubring.mem_comap, IsFractionRing.lift_algebraMap]
    exact hW' _ ((coeffSubalgebra I).algebraMap_mem a)
  rw [← f.sum_monomial_eq, Polynomial.sum_def, map_sum]
  refine sum_mem fun n _ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hW' _ (by simpa using (coeffSubalgebra I).algebraMap_mem (f.coeff 0))
  obtain h0 | ⟨m, hm, g, hg, hg0, hle⟩ := h (W.comap φ) hAV n hn
  · simp [h0]
  -- `u = fₙ ^ m / g ^ n` lies in `W`, and so does `(g tᵐ) ^ n`; their product is `(fₙ tⁿ) ^ m`.
  have hgK : algebraMap A K g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hg0
  have hu : algebraMap A K (f.coeff n) ^ m / algebraMap A K g ^ n ∈ W.comap φ := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_pow]
    exact div_le_one_of_le₀ hle zero_le
  rw [ValuationSubring.mem_comap] at hu
  have hgm := pow_mem (hW' _ (monomial_mem_coeffSubalgebra_iff.mpr hg)) n
  rw [← W.valuation_le_one_iff, ← pow_le_one_iff (by omega : m ≠ 0), ← map_pow,
    W.valuation_le_one_iff]
  convert mul_mem hu hgm using 1
  rw [hmon, hmon, map_div₀, map_pow, map_pow, mul_pow, mul_pow, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero n ((map_ne_zero φ).mpr hgK)), ← pow_mul, ← pow_mul, mul_comm m n]

variable (f) in
/-- **The integral closure of `⨁ₙ Iₙ tⁿ` by valuations** (Quek, Proposition 2.9, in ring form).
Let `A` be a domain with fraction field `K` and `I : ℕ → Ideal A` a graded family of ideals. A
polynomial `f = ∑ fₙ tⁿ ∈ A[t]` is integral over `⨁ₙ Iₙ tⁿ` if and only if for every valuation
ring `V ⊇ A` of `K` and every `n ≥ 1`, either `fₙ = 0` or there are `m ≥ 1` and a nonzero
`g ∈ I m` with `v(fₙ) ^ m ≤ v(g) ^ n`, that is `m · v(fₙ) ≥ n · v(g)` in additive notation. -/
theorem isIntegral_coeffSubalgebra_iff :
    IsIntegral (coeffSubalgebra I) f ↔
      ∀ V : ValuationSubring K, (∀ a : A, algebraMap A K a ∈ V) →
        ∀ n, 1 ≤ n → f.coeff n = 0 ∨ ∃ m, 1 ≤ m ∧ ∃ g ∈ I m, g ≠ 0 ∧
          V.valuation (algebraMap A K (f.coeff n)) ^ m ≤ V.valuation (algebraMap A K g) ^ n :=
  ⟨fun hf V _ _ hn ↦ or_iff_not_imp_left.mpr (valuation_coeff_pow_le_of_isIntegral I hf V hn),
    isIntegral_of_forall_valuationSubring I⟩

end TauCeti
