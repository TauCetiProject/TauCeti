/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Localization
import TauCeti.RingTheory.LocalRing.Length

/-!
# Lengths of `M ⧸ aM` as sums over the minimal primes

Let `R` be a Noetherian ring of Krull dimension at most one, `a ∈ R` an element outside every
minimal prime of `R`, and `M` a finite `R`-module. Then `M ⧸ aM` and the `a`-torsion `M[a]` have
finite length, and

`ℓ_R(M ⧸ aM) = ℓ_R(M[a]) + Σ_q ℓ_{R_q}(M_q) · ord_{R/q}(a)`,

the sum running over the minimal primes `q` of `R`. In the notation of Fulton, the left-hand side
minus the first term is the multiplicity `e_R(M, a)`, and the formula decomposes it along the
irreducible components of `Spec R`. For `M = R` and a non-zero-divisor `a` it reads

`ord_R(a) = Σ_q ℓ_{R_q}(R_q) · ord_{R/q}(a)`,

and in this form it holds in every Noetherian local ring, of any dimension: when `R ⧸ aR` has
finite length, Krull's principal ideal theorem forces `dim R ≤ 1`, and otherwise both sides are
infinite.

Along a flat local homomorphism `A → B` of local rings, with `B` Noetherian, the length of
`B ⧸ aB` is `ord_A(a) · ℓ_B(B ⧸ m_A B)` (`IsLocalRing.length_quotient_map_comp`), so for a
non-zero-divisor `a` of `A`

`ord_A(a) · ℓ_B(B ⧸ m_A B) = Σ_q ℓ_{B_q}(B_q) · ord_{B/q}(a)`.

This is the local identity behind the compatibility of flat pullback of cycles with principal
divisors, by which flat pullback preserves rational equivalence. Let `f : X → Y` be flat, `W` an
integral closed subscheme of `Y` with preimage `W'`, and `x` a point of `W'` that is a generic
point of its fibre. Take `A = 𝒪_{W, f x}` and `B = 𝒪_{W', x}`, so that `B ⧸ m_A B` is the local
ring of the fibre at `x` and `ℓ_B(B ⧸ m_A B)` is the multiplicity of `x` in the pullback of the
point `f x`. The minimal primes `q` of `B` are the generic points of the irreducible components
`W'_i` of `W'` through `x`, `ℓ_{B_q}(B_q)` is the multiplicity of `W'_i` in the pullback of `W`,
and `B ⧸ q` is the local ring of `W'_i` at `x`. Applied to the numerator and the denominator of a
rational function `r` on `W`, the identity says that the coefficient at `x` of the pullback of
`div r` is that of `Σ_i m_i div (r|_{W'_i})`.

## Main results

* `TauCeti.length_quotSMulTop_eq_length_torsionBy_add_finsum`: the formula for `ℓ_R(M ⧸ aM)`.
* `TauCeti.ord_eq_finsum_length_mul_ord`: the case `M = R`, over a Noetherian local ring of any
  dimension.
* `TauCeti.ord_mul_length_quotient_map_maximalIdeal_eq_finsum`: the formula along a flat local
  homomorphism.

## References

* W. Fulton, *Intersection Theory*, Appendix A.2 and the proof of Theorem 1.7.
* The Stacks Project, Chapter 42 (Chow Homology), Section 42.3, *Calculation of some
  multiplicities*.
-/

public section

open Function Submodule IsLocalRing

open scoped nonZeroDivisors Pointwise

universe u

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The sum `Σ_q ℓ_{R_q}(M_q) · ord_{R/q}(a)` over the minimal primes `q` of `R`. -/
private noncomputable def minimalPrimesSum (a : R) (M : Type*) [AddCommGroup M] [Module R M] :
    ℕ∞ :=
  ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ minimalPrimes R),
    Module.length (Localization.AtPrime q.asIdeal) (LocalizedModule.AtPrime q.asIdeal M) *
      Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a)

private lemma finite_preimage_minimalPrimes [IsNoetherianRing R] :
    (PrimeSpectrum.asIdeal ⁻¹' minimalPrimes R).Finite :=
  (minimalPrimes.finite_of_isNoetherianRing R).preimage fun _ _ _ _ ↦ PrimeSpectrum.ext

private lemma minimalPrimesSum_eq_add_of_exact [IsNoetherianRing R] (a : R) {N M P : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hf : Injective f) (hg : Surjective g) (hfg : Exact f g) :
    minimalPrimesSum a M = minimalPrimesSum a N + minimalPrimesSum a P := by
  have h := finsum_mem_add_distrib (finite_preimage_minimalPrimes (R := R))
    (f := fun q ↦ Module.length (Localization.AtPrime q.asIdeal)
      (LocalizedModule.AtPrime q.asIdeal N) * Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk _ a))
    (g := fun q ↦ Module.length (Localization.AtPrime q.asIdeal)
      (LocalizedModule.AtPrime q.asIdeal P) * Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk _ a))
  simp only [Set.mem_preimage] at h
  rw [minimalPrimesSum, minimalPrimesSum, minimalPrimesSum, ← h]
  refine finsum_congr fun q ↦ finsum_congr fun _ ↦ ?_
  -- Localization at `q` is exact, and length is additive.
  rw [← add_mul, Module.length_eq_add_of_exact (LocalizedModule.map q.asIdeal.primeCompl f)
    (LocalizedModule.map q.asIdeal.primeCompl g) (LocalizedModule.map_injective _ f hf)
    (LocalizedModule.map_surjective _ g hg) (LocalizedModule.map_exact _ f g hfg)]

/-- The formula for the zero module. -/
private lemma length_quotSMulTop_eq_of_subsingleton (a : R) (M : Type*) [AddCommGroup M]
    [Module R M] [Subsingleton M] :
    Module.length R (QuotSMulTop a M) =
      Module.length R (torsionBy R M a) + minimalPrimesSum a M := by
  rw [Module.length_eq_zero, Module.length_eq_zero, minimalPrimesSum, zero_add]
  exact (finsum_eq_zero_of_forall_eq_zero fun q ↦ (finsum_congr fun _ ↦ by
    rw [Module.length_eq_zero, zero_mul]).trans finsum_zero).symm

section Formula

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R] {a : R} (ha : ∀ q ∈ minimalPrimes R, a ∉ q)
include ha

private lemma length_torsionBy_ne_top (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Module.length R (torsionBy R M a) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr <| isFiniteLength_of_mem_annihilator_of_notMem_minimalPrimes
    (Module.mem_annihilator.mpr fun m ↦ Subtype.ext ((mem_torsionBy_iff _ _).mp m.property)) ha

omit [IsNoetherianRing R] in
/-- The formula for a prime quotient `R ⧸ p`. If `p` is minimal, `a` acts injectively and both
sides are `ord_{R/p}(a)`; otherwise `p` is maximal, `R ⧸ p` has finite length and the sum
vanishes. -/
private lemma length_quotSMulTop_quotient_eq (p : PrimeSpectrum R) :
    Module.length R (QuotSMulTop a (R ⧸ p.asIdeal)) =
      Module.length R (torsionBy R (R ⧸ p.asIdeal) a) + minimalPrimesSum a (R ⧸ p.asIdeal) := by
  by_cases hp : p.asIdeal ∈ minimalPrimes R
  · -- `a` is nonzero in the domain `R ⧸ p`, so it has no torsion and `R ⧸ (p + aR)` has length
    -- `ord_{R/p}(a)`; only the term at `q = p` of the sum survives.
    have ha0 : Ideal.Quotient.mk p.asIdeal a ≠ 0 :=
      fun h ↦ ha _ hp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have htor : torsionBy R (R ⧸ p.asIdeal) a = ⊥ := by
      refine eq_bot_iff.mpr fun m hm ↦ ?_
      rw [mem_torsionBy_iff, Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at hm
      exact (mul_eq_zero.mp hm).resolve_left ha0
    have hspan : (Ideal.span {Ideal.Quotient.mk p.asIdeal a}).restrictScalars R =
        a • (⊤ : Submodule R (R ⧸ p.asIdeal)) := by
      ext m
      simp only [Submodule.restrictScalars_mem, Ideal.mem_span_singleton',
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_comm]
    have hsum : minimalPrimesSum a (R ⧸ p.asIdeal) =
        Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a) := by
      classical
      rw [minimalPrimesSum, finsum_eq_single _ p fun q hqp ↦
        (finsum_congr fun hq ↦ ?_).trans finsum_zero, finsum_eq_if, ite_eq_left hp,
        Ideal.length_localizedModule_quotient_eq_one, one_mul]
      -- At a minimal prime `q ≠ p`, `p ⊄ q` by minimality of `q`.
      rw [Ideal.length_localizedModule_quotient_eq_zero fun hle ↦ hqp (PrimeSpectrum.ext
        ((hq.2 ⟨p.isPrime, bot_le⟩ hle).antisymm hle)), zero_mul]
    rw [htor, Module.length_bot, zero_add, hsum, Ring.ord,
      ← Module.length_eq_of_surjective (R := R ⧸ p.asIdeal) (S := R) Ideal.Quotient.mk_surjective,
      ← (Submodule.Quotient.restrictScalarsEquiv R
        (Ideal.span {Ideal.Quotient.mk p.asIdeal a})).length_eq, hspan]
  · -- `p` is maximal, so `R ⧸ p` has finite length and `a` has kernel and cokernel of the same
    -- length on it; no minimal prime contains `p`.
    have hmax : p.asIdeal.IsMaximal :=
      ((Ring.krullDimLE_one_iff.mp ‹_› _ p.isPrime).resolve_left hp)
    have hsum : minimalPrimesSum a (R ⧸ p.asIdeal) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun q ↦
        (finsum_congr fun hq ↦ ?_).trans finsum_zero
      rw [Ideal.length_localizedModule_quotient_eq_zero fun hle ↦ hp ?_, zero_mul]
      rwa [hmax.eq_of_le hq.1.1.ne_top hle]
    have hrange : a • (⊤ : Submodule R (R ⧸ p.asIdeal)) =
        LinearMap.range (DistribSMul.toLinearMap R (R ⧸ p.asIdeal) a) := by
      rw [pointwise_smul_def, Submodule.map_top]
    rw [hsum, add_zero, (Submodule.quotEquivOfEq _ _ hrange).length_eq,
      LinearMap.length_quotient_range_eq_length_ker _ (by
        rw [Ideal.length_quotient_eq_one]; exact ENat.one_ne_top), torsionBy]

private lemma length_quotSMulTop_eq_of_exact {N M P : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module.Finite R N]
    [Module.Finite R P] {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hf : Injective f) (hg : Surjective g)
    (hfg : Exact f g)
    (hN : Module.length R (QuotSMulTop a N) =
      Module.length R (torsionBy R N a) + minimalPrimesSum a N)
    (hP : Module.length R (QuotSMulTop a P) =
      Module.length R (torsionBy R P a) + minimalPrimesSum a P) :
    Module.length R (QuotSMulTop a M) =
      Module.length R (torsionBy R M a) + minimalPrimesSum a M := by
  -- The six-term sequence, stated so that its terms are the ones of `hN`, `hP` and the goal.
  have h : Module.length R (torsionBy R N a) + Module.length R (torsionBy R P a) +
      Module.length R (QuotSMulTop a M) = Module.length R (torsionBy R M a) +
        Module.length R (QuotSMulTop a N) + Module.length R (QuotSMulTop a P) :=
    length_torsionBy_add_length_torsionBy_add_length_quotSMulTop_eq hfg hf hg
  rw [hN, hP] at h
  -- Cancel the finite lengths of the torsion of the outer terms.
  refine WithTop.add_left_cancel (WithTop.add_ne_top.mpr
    ⟨length_torsionBy_ne_top ha N, length_torsionBy_ne_top ha P⟩) (h.trans ?_)
  rw [minimalPrimesSum_eq_add_of_exact a hf hg hfg]
  abel

/-- **The length of `M ⧸ aM` as a sum over the minimal primes.** Let `R` be a Noetherian ring of
Krull dimension at most one and `a ∈ R` an element outside every minimal prime. For a finite
`R`-module `M`,
`ℓ_R(M ⧸ aM) = ℓ_R(M[a]) + Σ_q ℓ_{R_q}(M_q) · ord_{R/q}(a)`, the sum running over the minimal
primes `q` of `R`. All terms are finite. -/
theorem length_quotSMulTop_eq_length_torsionBy_add_finsum (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Finite R M] :
    Module.length R (QuotSMulTop a M) = Module.length R (torsionBy R M a) +
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ minimalPrimes R),
        Module.length (Localization.AtPrime q.asIdeal) (LocalizedModule.AtPrime q.asIdeal M) *
          Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a) := by
  rw [← minimalPrimesSum]
  -- Both sides are additive in short exact sequences, so it suffices to treat prime quotients.
  induction ‹Module.Finite R M› using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R
    with
  | subsingleton N => exact length_quotSMulTop_eq_of_subsingleton a N
  | quotient N p e =>
    -- `N` is the middle term of the short exact sequence `0 → R ⧸ p → N → 0 → 0`.
    exact length_quotSMulTop_eq_of_exact ha e.symm.injective
      (surjective_to_subsingleton (0 : N →ₗ[R] PUnit.{u + 1}))
      ((e.symm.exact_zero_iff_surjective _).2 e.symm.surjective)
      (length_quotSMulTop_quotient_eq ha p) (length_quotSMulTop_eq_of_subsingleton a PUnit.{u + 1})
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    exact length_quotSMulTop_eq_of_exact ha hf hg hfg h₁ h₃

end Formula

/-- The localization of the module `R` at a prime `q` has the length of the ring `R_q` over
itself. -/
private lemma length_localizedModule_self (q : PrimeSpectrum R) :
    Module.length (Localization.AtPrime q.asIdeal) (LocalizedModule.AtPrime q.asIdeal R) =
      Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) :=
  (IsLocalizedModule.length_eq_length_localizedModule q.asIdeal.primeCompl
    (Algebra.linearMap R (Localization.AtPrime q.asIdeal))).symm

/-- The order of a non-zero-divisor as a sum over the minimal primes, over a Noetherian ring of
Krull dimension at most one: the case `M = R` of
`TauCeti.length_quotSMulTop_eq_length_torsionBy_add_finsum`. -/
private lemma ord_eq_finsum_length_mul_ord_of_krullDimLE_one [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] {a : R} (ha : a ∈ R⁰) :
    Ring.ord R a = ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ minimalPrimes R),
      Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) *
        Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a) := by
  have h := length_quotSMulTop_eq_length_torsionBy_add_finsum
    (fun q hq haq ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes haq hq ha) R
  -- `a` has no torsion on `R`, and `R ⧸ aR` is `R ⧸ (a)`.
  have htor : torsionBy R R a = ⊥ := eq_bot_iff.mpr fun m hm ↦
    (mul_left_mem_nonZeroDivisors_eq_zero_iff ha).mp ((mem_torsionBy_iff _ _).mp hm)
  have hspan : Ideal.span {a} = a • (⊤ : Ideal R) := by
    simp [← Submodule.ideal_span_singleton_smul]
  rw [htor, Module.length_bot, zero_add] at h
  simp only [length_localizedModule_self] at h
  rw [Ring.ord, (Submodule.quotEquivOfEq _ _ hspan).length_eq, h]

/-- If `R ⧸ aR` has infinite length, then some minimal prime `q` has `ord_{R/q}(a)` infinite:
a prime `p ∋ a` is not maximal, and so is its image in `R ⧸ q` for a minimal prime `q ⊆ p`. -/
private lemma exists_mem_minimalPrimes_ord_eq_top [IsNoetherianRing R] {a : R}
    (hfin : ¬ IsFiniteLength R (R ⧸ Ideal.span {a})) :
    ∃ q : PrimeSpectrum R, q.asIdeal ∈ minimalPrimes R ∧
      Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a) = ⊤ := by
  -- Some prime `p ∋ a` is not maximal, as `R ⧸ aR` is not Artinian.
  have hnart : ¬ IsArtinianRing (R ⧸ Ideal.span {a}) := fun _ ↦ hfin <|
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨isNoetherian_quotient _,
      isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := .span {a}))⟩
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff] at hnart
  push Not at hnart
  obtain ⟨P, hP, hPmax⟩ := hnart
  let p := P.comap (Ideal.Quotient.mk (Ideal.span {a}))
  have hap : a ∈ p := by
    simp [p, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)]
  have hpmax : ¬ p.IsMaximal := fun h ↦ hPmax <| by
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P]
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (Ideal.comap_mono bot_le)
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p)
  obtain ⟨q, rfl⟩ : ∃ q' : PrimeSpectrum R, q'.asIdeal = q := ⟨⟨q, hq.isPrime⟩, rfl⟩
  -- In `R ⧸ q`, the image of `p` is a prime containing `a` that is not maximal.
  have hker : RingHom.ker (Ideal.Quotient.mk q.asIdeal) ≤ p := by rwa [Ideal.mk_ker]
  have hcomap : (p.map (Ideal.Quotient.mk q.asIdeal)).comap (Ideal.Quotient.mk q.asIdeal) = p := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr hker]
  have : (p.map (Ideal.Quotient.mk q.asIdeal)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  refine ⟨q, hq, ?_⟩
  rw [Ring.ord]
  refine Ideal.length_quotient_eq_top_of_le (fun h ↦ hpmax ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hap))
  rw [← hcomap]
  exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective

/-- **The order of a non-zero-divisor as a sum over the minimal primes**, over a Noetherian local
ring of any dimension: `ord_R(a) = Σ_q ℓ_{R_q}(R_q) · ord_{R/q}(a)`, the sum running over the
minimal primes `q` of `R`. Both sides are finite exactly when `R ⧸ aR` has finite length, which
forces `dim R ≤ 1`. -/
theorem ord_eq_finsum_length_mul_ord [IsNoetherianRing R] [IsLocalRing R] {a : R} (ha : a ∈ R⁰) :
    Ring.ord R a = ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ minimalPrimes R),
      Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) *
        Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a) := by
  by_cases hu : IsUnit a
  · -- Every order of a unit vanishes.
    rw [Ring.ord_of_isUnit hu]
    exact (finsum_eq_zero_of_forall_eq_zero fun q ↦ (finsum_congr fun _ ↦ by
      rw [Ring.ord_of_isUnit (hu.map _), mul_zero]).trans finsum_zero).symm
  by_cases hfin : IsFiniteLength R (R ⧸ Ideal.span {a})
  · -- `R ⧸ aR` is Artinian, so `dim R = dim (R ⧸ aR) + 1 ≤ 1`.
    have : IsArtinianRing (R ⧸ Ideal.span {a}) :=
      isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
    have : Ring.KrullDimLE 1 R := by
      rw [Ring.krullDimLE_iff,
        ← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors ha
          ((mem_maximalIdeal a).mpr hu), Nat.cast_one]
      grw [Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 (R ⧸ Ideal.span {a}))]
      norm_num
    exact ord_eq_finsum_length_mul_ord_of_krullDimLE_one ha
  -- Otherwise some minimal prime `q` has `ord_{R/q}(a) = ⊤`, and the term at `q` is infinite.
  obtain ⟨q, hq, hqa⟩ := exists_mem_minimalPrimes_ord_eq_top hfin
  have hs := finsum_mem_eq_finite_toFinset_sum (fun q : PrimeSpectrum R ↦
    Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) *
      Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a)) (finite_preimage_minimalPrimes)
  simp only [Set.mem_preimage] at hs
  rw [Ring.ord, not_ne_iff.mp (mt Module.length_ne_top_iff.mp hfin), hs, eq_comm, eq_top_iff]
  refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
    ((Set.Finite.mem_toFinset _).mpr hq))
  rw [hqa, ENat.mul_top Module.length_pos.ne']

/-- **Orders along a flat local homomorphism.** Let `A → B` be a flat local homomorphism of local
rings, with `B` Noetherian, and `a` a non-zero-divisor of `A`. Then
`ord_A(a) · ℓ_B(B ⧸ m_A B) = Σ_q ℓ_{B_q}(B_q) · ord_{B/q}(a)`, the sum running over the minimal
primes `q` of `B`. For a flat morphism of schemes this compares, at a point of the preimage of an
integral subscheme, the pullback of a principal cycle with the principal cycles of the pullback of
the function along the components of the preimage, weighted by their multiplicities. -/
theorem ord_mul_length_quotient_map_maximalIdeal_eq_finsum {A B : Type*} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Flat A B] [IsLocalHom (algebraMap A B)] {a : A} (ha : a ∈ A⁰) :
    Ring.ord A a * Module.length B (B ⧸ (maximalIdeal A).map (algebraMap A B)) =
      ∑ᶠ (q : PrimeSpectrum B) (_ : q.asIdeal ∈ minimalPrimes B),
        Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) *
          Ring.ord (B ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal (algebraMap A B a)) := by
  -- By flatness, `a` stays a non-zero-divisor in `B`, and
  -- `ℓ_B(B ⧸ aB) = ord_A(a) · ℓ_B(B ⧸ m_A B)`.
  have hreg : IsSMulRegular B (algebraMap A B a) :=
    (isSMulRegular_algebraMap_iff (A := B) (M := B)).mpr
      (Module.Flat.isSMulRegular_of_nonZeroDivisors ha)
  have hb : algebraMap A B a ∈ B⁰ :=
    mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ hreg.right_eq_zero_of_smul (by
      rw [smul_eq_mul, mul_comm, hx])
  have h := IsLocalRing.length_quotient_map_comp (RingHom.id A) (algebraMap A B)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) (Ideal.span {a})
  rw [RingHom.comp_id, Ideal.map_span, Set.image_singleton, Ideal.map_id] at h
  rw [← ord_eq_finsum_length_mul_ord hb, Ring.ord, Ring.ord, h]

end TauCeti
