/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.FieldTheory.Frobenius.PBasis
public import TauCeti.RingTheory.Derivation.PMonomialOperator
public import TauCeti.RingTheory.Kaehler.PBasis
import Mathlib.RingTheory.Localization.Integer
import TauCeti.FieldTheory.Frobenius.Range

/-!
# The Frobenius pushforward of a normal domain is free on `p`-monomials

Let `R` be an integrally closed domain of prime characteristic `p` with fraction field `K`, and let
`x₁, …, x_d ∈ R` and derivations `∂₁, …, ∂_d` of `R` be dual, `∂ᵢ xⱼ = δᵢⱼ`. If the `xⱼ` generate
`K` over its subfield `K ^ p` of `p`-th powers, then every `f ∈ R` is uniquely a sum
`f = ∑_α r_α ^ p x^α` with `r_α ∈ R`, over the exponents `α ∈ {0, …, p - 1}ᵈ`: the map
`(r_α)_α ↦ ∑_α r_α ^ p x^α` is bijective. Read through the Frobenius, this says that `R`, as a
module over itself by `r • f = r ^ p * f`, is free on the `p`-monomials `x^α`.

Injectivity holds for any reduced `R` (`TauCeti.sum_pow_mul_pMonomial_injective`). For
surjectivity, write `f = ∑_α c_α ^ p x^α` with `c_α ∈ K`, as the `p`-monomials span `K` over
`K ^ p`, and clear denominators: `s ^ p f = ∑_α a_α ^ p x^α` with `s ≠ 0` and `a_α = s c_α ∈ R`.
The operators `φ_γ` of `TauCeti.exists_pMonomialOperators` are linear over `p`-th powers and pick
out the coefficient of `x^γ`, so `s ^ p φ_γ(f) = a_γ ^ p`, that is `c_γ ^ p = φ_γ(f) ∈ R`. Hence
`c_γ` is integral over `R`, and lies in `R` as `R` is integrally closed.

Over a perfect ring `k` of characteristic `p` the generation hypothesis is a statement about
differentials: the `xⱼ` generate `K` over `K ^ p` iff the `dxⱼ` span `Ω[K⁄k]`
(`TauCeti.adjoin_fieldRange_frobenius_eq_top_iff_span_D`). This is the form in which the result
enters the theorem of Duarte and Núñez-Betancourt. For the local ring `R` of a normal variety of
dimension `d` over a perfect field `k` with a surjection `Ω[R⁄k] → Rᵈ`, coordinates with dual
derivations come from `KaehlerDifferential.exists_coordinates_of_kaehler_surjection`, and their
differentials span `Ω[K⁄k]` once the kernel of the surjection vanishes at the generic point. Then
`R` is free over its subring of `p`-th powers, so the Frobenius of `R` is flat and `R` is regular
by Kunz's theorem. Duarte and Núñez-Betancourt prove the freeness by comparing ranks at the primes
of height one and using depth at the others; the integrality argument above needs neither a
Noetherian hypothesis nor any finiteness of the Frobenius.

Each hypothesis is needed. Over a perfect field `k` of characteristic `3`, take the cusp
`R = k[t², t³]` with `x = t²` and `∂ = d/dx`, well defined since `∂(y² - x³) = 0` for `y = t³`.
Then `t²` generates `k(t)` over `k(t³)`, but `R` is not integrally closed, and `t³` is not of the
form `r ^ 3 + s ^ 3 x + u ^ 3 x²` with `r, s, u ∈ R`. Over the imperfect field `k = 𝔽_p(u)`, take
`R = k[s]` with `x = s` and `∂ = d/ds`. The field `k(s)` has degree `p²` over its `p`-th powers, so
`s` does not generate it, and `u` is not of the form `∑_{α < p} r_α ^ p s^α`. Over a perfect field
`k` of characteristic `p`, the element `x = s ^ (p + 1)` of `R = k[s]` generates `k(s)` over
`k(s ^ p)`, but has no dual derivation (`∂x = s ^ p ∂s` is never `1`), and `s` is not of the form
`∑_{α < p} r_α ^ p x^α`.

## Main results

* `TauCeti.sum_pow_mul_pMonomial_surjective`: in an integrally closed domain whose fraction field
  is generated over its `p`-th powers by coordinates with dual derivations, every element is
  `∑_α r_α ^ p x^α`.
* `TauCeti.sum_pow_mul_pMonomial_bijective`: under the same hypotheses this representation is
  unique.
* `TauCeti.sum_pow_mul_pMonomial_bijective_of_span_D`: the same conclusion when the differentials
  of the coordinates span the differentials of the fraction field over a perfect ring.

## References

* D. Duarte, L. Núñez-Betancourt, *Nash blowups in prime characteristic*, Rev. Mat. Iberoam.
  38 (2022), proof of Theorem 3.10.
* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 5.
-/

public section

open KaehlerDifferential

namespace TauCeti

/-- A ring with a fraction field `K` of prime exponential characteristic `p` is a domain of
characteristic `p`. -/
private theorem isDomain_and_charP_of_isFractionRing (p : ℕ) [Fact p.Prime] (R K : Type*)
    [CommRing R] [Field K] [ExpChar K p] [Algebra R K] [IsFractionRing R K] :
    IsDomain R ∧ CharP R p :=
  have : CharP K p := (expChar_prime_iff (R := K) Fact.out).mp ‹_›
  ⟨(IsFractionRing.isDomain_iff_isField (R := R) (K := K)).mpr (Field.toIsField K),
    (algebraMap R K).charP (IsFractionRing.injective R K) p⟩

variable {p : ℕ} [Fact p.Prime] {k R K : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [IsIntegrallyClosed R] [Field K] [ExpChar K p] [Algebra R K] [IsFractionRing R K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → R} {δ : ι → Derivation k R R}

/-- **Every element of a normal domain is a sum of `p`-th powers times `p`-monomials.** Let `R` be
an integrally closed domain with fraction field `K` of prime characteristic `p`, and let
`x : ι → R` and `k`-derivations `δ : ι → Derivation k R R`, indexed by a finite type, be dual:
`δ i (x j)` is `1` for `i = j` and `0` otherwise. If the `x j` generate `K` over its subfield of
`p`-th powers, then every `f ∈ R` is `∑_α r_α ^ p x^α` for some `r_α ∈ R`, the sum running over
the exponents `α : ι →₀ Fin p`. -/
theorem sum_pow_mul_pMonomial_surjective (hδ : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (hx : IntermediateField.adjoin (frobenius K p).fieldRange
      (Set.range (algebraMap R K ∘ x)) = ⊤) :
    Function.Surjective fun r : (ι →₀ Fin p) → R ↦ ∑ α, r α ^ p * pMonomial p x α := by
  have hinj := IsFractionRing.injective R K
  obtain ⟨_, _⟩ := isDomain_and_charP_of_isFractionRing p R K
  obtain ⟨φ, hφ, hpow⟩ := exists_pMonomialOperators (p := p) hδ
  intro f
  -- Write `f = ∑_α b_α ^ p x^α` with `b_α ∈ K`, as the `p`-monomials span `K` over `K ^ p`.
  have hf : algebraMap R K f ∈ Submodule.span (frobenius K p).fieldRange
      (Set.range (pMonomial p (algebraMap R K ∘ x))) := by
    rw [(span_range_pMonomial_eq_top_iff _).mpr hx]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hf
  choose b hb using fun α ↦ (c α).property
  replace hc : ∑ α, b α ^ p * algebraMap R K (pMonomial p x α) = algebraMap R K f := by
    rw [← hc]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [Subfield.smul_def, ← hb, frobenius_def]
  -- Clear denominators: `s b_α = a_α` with `s` a nonzero divisor and `a_α ∈ R`, so
  -- `s ^ p f = ∑_α a_α ^ p x^α`.
  obtain ⟨s, hsb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ b
  choose a ha using fun α ↦ hsb α (Finset.mem_univ α)
  have hsum : (s : R) ^ p * f = ∑ α, a α ^ p * pMonomial p x α := by
    apply hinj
    simp only [map_mul, map_pow, map_sum, ha, Algebra.smul_def, mul_pow, ← hc, Finset.mul_sum,
      mul_assoc]
  have hs0 : algebraMap R K s ^ p ≠ 0 :=
    pow_ne_zero p (IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors K le_rfl s.property)
  -- The operator `φ_γ` picks out the coefficient of `x^γ`: `s ^ p φ_γ f = a_γ ^ p`, so
  -- `b_γ ^ p = φ_γ f` lies in `R`.
  have hpow_mem (γ : ι →₀ Fin p) : b γ ^ p = algebraMap R K (φ γ f) := by
    have hφf : (s : R) ^ p * φ γ f = a γ ^ p := by
      rw [← hpow, hsum]
      simp [map_sum, hpow, hφ]
    simpa [ha, Algebra.smul_def, mul_pow, hs0] using congrArg (algebraMap R K) hφf.symm
  -- So each `b_γ` is integral over `R`, hence in `R`.
  have hint (α : ι →₀ Fin p) : ∃ r : R, algebraMap R K r = b α :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (expChar_pos K p)
      (hpow_mem α ▸ isIntegral_algebraMap)
  choose r hr using hint
  refine ⟨r, hinj ?_⟩
  simp [map_sum, hr, ← hc]

/-- **The Frobenius pushforward of a normal domain is free on `p`-monomials.** Under the hypotheses
of `TauCeti.sum_pow_mul_pMonomial_surjective`, every `f ∈ R` is uniquely `∑_α r_α ^ p x^α` with
`r_α ∈ R`: the map `(r_α)_α ↦ ∑_α r_α ^ p x^α` is bijective. -/
theorem sum_pow_mul_pMonomial_bijective (hδ : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (hx : IntermediateField.adjoin (frobenius K p).fieldRange
      (Set.range (algebraMap R K ∘ x)) = ⊤) :
    Function.Bijective fun r : (ι →₀ Fin p) → R ↦ ∑ α, r α ^ p * pMonomial p x α := by
  obtain ⟨_, _⟩ := isDomain_and_charP_of_isFractionRing p R K
  exact ⟨sum_pow_mul_pMonomial_injective hδ, sum_pow_mul_pMonomial_surjective hδ hx⟩

/-- **Freeness of the Frobenius pushforward from differentials.** Let `R` be an integrally closed
domain with fraction field `K` of prime characteristic `p`, let `k` be a perfect ring with
`[Algebra k K]`, and let `x : ι → R` and derivations `δ : ι → Derivation k R R` be dual:
`δ i (x j)` is `1` for `i = j` and `0` otherwise. If the differentials of the `x j` span
`Ω[K⁄k]`, then every `f ∈ R` is uniquely `∑_α r_α ^ p x^α` with `r_α ∈ R`. -/
theorem sum_pow_mul_pMonomial_bijective_of_span_D [Algebra k K] [PerfectRing k p]
    (hδ : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (hx : Submodule.span K (Set.range fun j ↦ D k K (algebraMap R K (x j))) = ⊤) :
    Function.Bijective fun r : (ι →₀ Fin p) → R ↦ ∑ α, r α ^ p * pMonomial p x α :=
  sum_pow_mul_pMonomial_bijective hδ <|
    (adjoin_fieldRange_frobenius_eq_top_iff_span_D
      (algebraMap_mem_fieldRange_frobenius_of_perfectRing p) _).mpr hx

end TauCeti
