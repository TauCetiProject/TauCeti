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
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Intersection.Basic
import TauCeti.RingTheory.KrullDimension.Localization
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Kernel
import TauCeti.RingTheory.Length.Localization
import TauCeti.RingTheory.Length.Quotient
import TauCeti.RingTheory.LocalRing.Length
import TauCeti.RingTheory.OrderOfVanishing.Basic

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

and in this form it holds in every Noetherian local ring, of any dimension: for a unit `a` both
sides are zero; for a non-unit `a`, when `R ⧸ aR` has finite length, Krull's principal ideal
theorem forces `dim R ≤ 1`, and otherwise both sides are infinite.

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
* `TauCeti.ord_eq_finsum_length_mul_ord_of_krullDimLE_one`: the case `M = R`, over a Noetherian
  ring of dimension at most one.
* `TauCeti.ord_eq_finsum_length_mul_ord`: the case `M = R`, over a Noetherian local ring of any
  dimension.
* `Ideal.finsum_minimalPrimes_quotient_length_mul_ord`: the sum for the ring `R ⧸ J`, written
  over the minimal primes of the ideal `J` of `R`.
* `Ideal.length_quotient_sup_span_singleton_eq_finsum`: the length of `R ⧸ (J, a)` for an ideal
  `J` of a local ring `R` and a non-zero-divisor `a` modulo `J`. Only `R ⧸ J` has to be Noetherian.
* `Ideal.length_localization_quotient_map_sup_span_singleton_eq_finsum`: the length of
  `R_p ⧸ (I, a) R_p` at a prime `p` of any ring `R`, in terms of the primes of `R`. Only `R ⧸ I` has
  to be Noetherian.
* `TauCeti.length_localization_quotient_map_sup_span_singleton_ne_top`: that length is finite when
  the components of `R ⧸ I` through `p` have dimension at most one, again for `R ⧸ I` Noetherian.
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

private lemma minimalPrimesSum_eq_add_of_exact [IsNoetherianRing R] (a : R) {N M P : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hf : Injective f) (hg : Surjective g) (hfg : Exact f g) :
    minimalPrimesSum a M = minimalPrimesSum a N + minimalPrimesSum a P := by
  have hfin : (PrimeSpectrum.asIdeal ⁻¹' minimalPrimes R).Finite :=
    (⊥ : Ideal R).finite_setOf_asIdeal_mem_minimalPrimes
  have h := finsum_mem_add_distrib hfin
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
      rw [Ideal.length_localizedModule_quotient_eq_zero _ fun hle ↦ hqp (PrimeSpectrum.ext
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
      rw [Ideal.length_localizedModule_quotient_eq_zero _ fun hle ↦ hp ?_, zero_mul]
      rwa [hmax.eq_of_le hq.1.1.ne_top hle]
    rw [hsum, add_zero]
    exact length_quotSMulTop_eq_length_torsionBy a (by
      rw [Ideal.length_quotient_eq_one]; exact ENat.one_ne_top)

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
    ⟨Module.length_ne_top_iff.mpr (isFiniteLength_torsionBy_of_notMem_minimalPrimes ha),
      Module.length_ne_top_iff.mpr (isFiniteLength_torsionBy_of_notMem_minimalPrimes ha)⟩)
    (h.trans ?_)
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

/-- The order of a non-zero-divisor as a sum over the minimal primes, over a Noetherian ring of
Krull dimension at most one: `ord_R(a) = Σ_q ℓ_{R_q}(R_q) · ord_{R/q}(a)`, the case `M = R` of
`TauCeti.length_quotSMulTop_eq_length_torsionBy_add_finsum`. -/
theorem ord_eq_finsum_length_mul_ord_of_krullDimLE_one [IsNoetherianRing R]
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
  simp only [Ideal.length_localizedModule_self] at h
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
  rw [isArtinianRing_iff_krullDimLE_zero,
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal] at hnart
  push Not at hnart
  obtain ⟨p, hp, hpmax⟩ := hnart
  have : p.IsPrime := hp.1.1
  have hap : a ∈ p := hp.1.2 (Ideal.mem_span_singleton_self a)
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
  refine Ideal.length_quotient_eq_top_of_le _ (fun h ↦ hpmax ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hap))
  rw [← hcomap]
  exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective

/-- **The order of a non-zero-divisor as a sum over the minimal primes**, over a Noetherian local
ring of any dimension: `ord_R(a) = Σ_q ℓ_{R_q}(R_q) · ord_{R/q}(a)`, the sum running over the
minimal primes `q` of `R`. Both sides are finite exactly when `R ⧸ aR` has finite length; for a
non-unit `a`, this forces `dim R ≤ 1`. -/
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
  have hmin : (PrimeSpectrum.asIdeal ⁻¹' minimalPrimes R).Finite :=
    (⊥ : Ideal R).finite_setOf_asIdeal_mem_minimalPrimes
  have hs := finsum_mem_eq_finite_toFinset_sum (fun q : PrimeSpectrum R ↦
    Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) *
      Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a)) hmin
  simp only [Set.mem_preimage] at hs
  rw [Ring.ord, not_ne_iff.mp (mt Module.length_ne_top_iff.mp hfin), hs, eq_comm, eq_top_iff]
  refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
    ((Set.Finite.mem_toFinset _).mpr hq))
  rw [hqa, ENat.mul_top Module.length_pos.ne']

/-- **The cycle of `R ⧸ J`, computed in `R` or in `R ⧸ J`.** The minimal primes of `R ⧸ J` are the
images of the minimal primes `q` of `J`, and there `R ⧸ J` has local length `ℓ_{R_q}(R_q ⧸ J R_q)`.
Weighting these lengths with the orders of `a` on `R ⧸ q` therefore gives the same sum in both
rings. -/
theorem _root_.Ideal.finsum_minimalPrimes_quotient_length_mul_ord (J : Ideal R) (a : R) :
    ∑ᶠ (q : PrimeSpectrum (R ⧸ J)) (_ : q.asIdeal ∈ minimalPrimes (R ⧸ J)),
        Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) *
          Ring.ord ((R ⧸ J) ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal (Ideal.Quotient.mk J a)) =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ J.minimalPrimes),
        Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
            J.map (algebraMap R (Localization.AtPrime q.asIdeal))) *
          Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a) := by
  let π := Ideal.Quotient.mk J
  have hπ : Surjective π := Ideal.Quotient.mk_surjective
  refine finsum_mem_eq_of_bijOn (M := ℕ∞) (s := {q | q.asIdeal ∈ minimalPrimes (R ⧸ J)})
    (t := {q | q.asIdeal ∈ J.minimalPrimes}) (PrimeSpectrum.comap π)
    ⟨fun q hq ↦ Ideal.minimalPrimes_eq_comap.superset ⟨q.asIdeal, hq, rfl⟩,
      (PrimeSpectrum.comap_injective_of_surjective π hπ).injOn, fun q hq ↦ ?_⟩ fun q _ ↦ ?_
  · obtain ⟨q', hq', h⟩ := Ideal.minimalPrimes_eq_comap (I := J) ▸ hq
    exact ⟨⟨q', hq'.1.1⟩, hq', PrimeSpectrum.ext h⟩
  · congr 1
    · exact Ideal.length_localization_quotient _ q.asIdeal
    · let σ : R ⧸ q.asIdeal.comap π ≃+* (R ⧸ J) ⧸ q.asIdeal :=
        RingEquiv.ofBijective (Ideal.quotientMap q.asIdeal π le_rfl)
          ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hπ⟩
      have hσ : σ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk q.asIdeal (π a) :=
        Ideal.quotientMap_mk (I := q.asIdeal) (f := π) (H := le_rfl)
      rw [← hσ]
      exact TauCeti.Ring.ord_ringEquiv σ _

/-- **The length of `R ⧸ (J, a)` as a sum over the minimal primes of `J`**, for an ideal `J` of a
local ring `R` such that `R ⧸ J` is Noetherian: if `a` is a non-zero-divisor modulo `J`, then
`ℓ_R(R ⧸ (J, a)) = Σ_q ℓ_{R_q}(R_q ⧸ J R_q) · ord_{R/q}(a)`, the sum running over the minimal
primes `q` of `J`. Both sides may be infinite. When `R ⧸ J` has dimension at most one they are
finite, and for the ideal `J` of a closed subscheme `Z` of dimension one they are the degree at the
closed point of the divisor of `a` on the cycle of `Z`. -/
theorem _root_.Ideal.length_quotient_sup_span_singleton_eq_finsum [IsLocalRing R]
    (J : Ideal R) [IsNoetherianRing (R ⧸ J)] {a : R} (ha : Ideal.Quotient.mk J a ∈ (R ⧸ J)⁰) :
    Module.length R (R ⧸ J ⊔ Ideal.span {a}) =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ J.minimalPrimes),
        Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
            J.map (algebraMap R (Localization.AtPrime q.asIdeal))) *
          Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a) := by
  rw [← ord_mk_eq_length_quotient_sup_span,
    ← Ideal.finsum_minimalPrimes_quotient_length_mul_ord]
  rcases subsingleton_or_nontrivial (R ⧸ J) with hJ | hJ
  · -- both sides vanish over the zero ring
    rw [Ring.ord_of_isUnit (isUnit_of_subsingleton _)]
    exact (finsum_eq_zero_of_forall_eq_zero fun q ↦
      (q.isPrime.ne_top (Subsingleton.elim _ _)).elim).symm
  · have : IsLocalRing (R ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
    exact ord_eq_finsum_length_mul_ord ha

/-- **The length of `R_p ⧸ (I, a) R_p` as a sum over the minimal primes of `I` below `p`**, for a
prime `p` of `R`, an ideal `I` such that `R ⧸ I` is Noetherian, and an element `a` whose image is a
non-zero-divisor in `R_p ⧸ I R_p`:
`ℓ(R_p ⧸ (I, a) R_p) = Σ_q ℓ_{R_q}(R_q ⧸ I R_q) · ord_{R_p ⧸ q R_p}(a)`, the sum running over the
minimal primes `q ⊆ p` of `I`. -/
theorem _root_.Ideal.length_localization_quotient_map_sup_span_singleton_eq_finsum
    (I p : Ideal R) [IsNoetherianRing (R ⧸ I)] [p.IsPrime] {a : R}
    (ha : Ideal.Quotient.mk (I.map (algebraMap R (Localization.AtPrime p)))
      (algebraMap R (Localization.AtPrime p) a) ∈
        (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)))⁰) :
    Module.length (Localization.AtPrime p) (Localization.AtPrime p ⧸
        (I ⊔ Ideal.span {a}).map (algebraMap R (Localization.AtPrime p))) =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ I.minimalPrimes ∧ q.asIdeal ≤ p),
        Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
            I.map (algebraMap R (Localization.AtPrime q.asIdeal))) *
          Ring.ord (Localization.AtPrime p ⧸ q.asIdeal.map (algebraMap R (Localization.AtPrime p)))
            (Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime p) a)) := by
  have : IsNoetherianRing (Localization.AtPrime p ⧸
      I.map (algebraMap R (Localization.AtPrime p))) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (R ⧸ I) p.primeCompl) _
      inferInstance
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    Ideal.length_quotient_sup_span_singleton_eq_finsum _ ha]
  set S := Localization.AtPrime p
  have hmin := IsLocalization.minimalPrimes_map p.primeCompl S I
  refine finsum_mem_eq_of_bijOn (M := ℕ∞)
    (s := {q | q.asIdeal ∈ (I.map (algebraMap R S)).minimalPrimes})
    (t := {q | q.asIdeal ∈ I.minimalPrimes ∧ q.asIdeal ≤ p}) (PrimeSpectrum.comap (algebraMap R S))
    ⟨fun q hq ↦ ⟨hmin.subset hq, ?_⟩,
      (PrimeSpectrum.localization_comap_injective S p.primeCompl).injOn, fun q hq ↦ ?_⟩ fun q _ ↦ ?_
  · exact (Ideal.comap_mono (le_maximalIdeal q.isPrime.ne_top)).trans
      (IsLocalization.AtPrime.under_maximalIdeal S p).le
  · obtain ⟨q', rfl⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
      rw [PrimeSpectrum.localization_comap_range S p.primeCompl]
      exact Set.disjoint_left.mpr fun x hx hxq ↦ hx (hq.2 hxq)
    exact ⟨q', hmin.superset hq.1, rfl⟩
  · congr 1
    · let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization p.primeCompl q.asIdeal
      have hI : (I.map (algebraMap R (Localization.AtPrime (q.asIdeal.comap (algebraMap R S))))).map
          (e.toRingEquiv : _ →+* Localization.AtPrime q.asIdeal) =
            (I.map (algebraMap R S)).map (algebraMap S (Localization.AtPrime q.asIdeal)) := by
        rw [Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
          ← AlgEquiv.toRingHom_toAlgHom, AlgHom.comp_algebraMap]
      rw [← hI]
      exact Ideal.length_quotient_map_ringEquiv _ e.toRingEquiv
    · have h : (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.map (algebraMap R S) = q.asIdeal :=
        IsLocalization.map_under p.primeCompl S q.asIdeal
      rw [← Ideal.quotEquivOfEq_mk h, Ring.ord_ringEquiv]

/-- **Finiteness of the length of `R_p ⧸ (I, a) R_p`.** Let `p` be a prime of `R` and `I` an ideal
such that `R ⧸ I` is Noetherian and `R_p ⧸ q R_p` has dimension at most one for every minimal prime
`q ⊆ p` of `I`; by `TauCeti.ringKrullDim_quotient_map_algebraMap_le`, this holds when `R ⧸ q` has
dimension at most one. If the image of `a` is a non-zero-divisor in `R_p ⧸ I R_p`, then
`R_p ⧸ (I, a) R_p` has finite length. -/
theorem length_localization_quotient_map_sup_span_singleton_ne_top {I p : Ideal R}
    [IsNoetherianRing (R ⧸ I)] [p.IsPrime] (hI : ∀ q ∈ I.minimalPrimes, q ≤ p →
      ringKrullDim (Localization.AtPrime p ⧸ q.map (algebraMap R (Localization.AtPrime p))) ≤ 1)
    {a : R} (ha : Ideal.Quotient.mk (I.map (algebraMap R (Localization.AtPrime p)))
      (algebraMap R (Localization.AtPrime p) a) ∈
        (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)))⁰) :
    Module.length (Localization.AtPrime p) (Localization.AtPrime p ⧸
      (I ⊔ Ideal.span {a}).map (algebraMap R (Localization.AtPrime p))) ≠ ⊤ := by
  have : IsNoetherianRing (Localization.AtPrime p ⧸
      I.map (algebraMap R (Localization.AtPrime p))) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (R ⧸ I) p.primeCompl) _
      inferInstance
  have : Ring.KrullDimLE 1
      (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p))) :=
    Ring.krullDimLE_iff.mpr <|
      p.primeCompl.ringKrullDim_quotient_map_algebraMap_le_of_forall_minimalPrimes
        fun q hq hqp ↦ hI q hq fun x hxq ↦
          not_not.mp fun hxp ↦ Set.disjoint_left.mp hqp hxp hxq
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, ← ord_mk_eq_length_quotient_sup_span]
  exact Ring.ord_ne_top ha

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
  have hb : algebraMap A B a ∈ B⁰ := Module.Flat.algebraMap_mem_nonZeroDivisors ha
  have h := IsLocalRing.length_quotient_map_comp (RingHom.id A) (algebraMap A B)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) (Ideal.span {a})
  rw [RingHom.comp_id, Ideal.map_span, Set.image_singleton, Ideal.map_id] at h
  rw [← ord_eq_finsum_length_mul_ord hb, Ring.ord, Ring.ord, h]

end TauCeti
