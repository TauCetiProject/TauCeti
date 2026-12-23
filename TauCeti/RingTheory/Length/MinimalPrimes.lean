/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Data.ENat.BigOperators
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Kernel
import TauCeti.RingTheory.Length.Localization
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.LocalRing.Length
import TauCeti.RingTheory.OrderOfVanishing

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

Applied to the ring `R ⧸ (a)` for a non-zero-divisor `a` of a Noetherian ring `R` of dimension at
most two, the formula computes `ℓ_R(R ⧸ (a, b))` as a torsion length plus
`Σ_q ord_{R_q}(a) · ord_{R/q}(b)`, the sum running over the primes `q` of height one. Both lengths
are symmetric in `a` and `b`, and so is the sum. This is the local form of the commutativity of
intersections with principal divisors.

## Main results

* `TauCeti.length_quotSMulTop_eq_length_torsionBy_add_finsum`: the formula for `ℓ_R(M ⧸ aM)`.
* `TauCeti.ord_eq_finsum_length_mul_ord_of_krullDimLE_one`: the case `M = R`, over a Noetherian
  ring of dimension at most one.
* `TauCeti.ord_eq_finsum_length_mul_ord`: the case `M = R`, over a Noetherian local ring of any
  dimension.
* `TauCeti.ord_mul_length_quotient_map_maximalIdeal_eq_finsum`: the formula along a flat local
  homomorphism.
* `TauCeti.finsum_ord_localization_mul_ord_quotient_comm`: in dimension at most two, the sum
  `Σ_q ord_{R_q}(a) · ord_{R/q}(b)` over the primes of height one is symmetric in `a` and `b`;
  `TauCeti.finsum_toNat_ord_localization_mul_toNat_ord_quotient_comm` is its version in `ℕ`.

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
  have hb : algebraMap A B a ∈ B⁰ := Module.Flat.algebraMap_mem_nonZeroDivisors ha
  have h := IsLocalRing.length_quotient_map_comp (RingHom.id A) (algebraMap A B)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) (Ideal.span {a})
  rw [RingHom.comp_id, Ideal.map_span, Set.image_singleton, Ideal.map_id] at h
  rw [← ord_eq_finsum_length_mul_ord hb, Ring.ord, Ring.ord, h]

/-! ### Two non-zero-divisors in dimension two -/

section Comm

variable {a b : R}

/-- Multiplication by `b` identifies the `b`-torsion of `R ⧸ (a)` with `((a) ⊓ (b)) ⧸ (ab)`. -/
private lemma length_torsionBy_quotient_span_singleton (a : R) (hb : b ∈ R⁰) :
    Module.length R (torsionBy R (R ⧸ Ideal.span {a}) b) =
      Module.length R (Submodule.map (b • Ideal.span {a}).mkQ
        (Ideal.span {a} ⊓ Ideal.span {b})) := by
  have hcomap : (torsionBy R (R ⧸ Ideal.span {a}) b).comap (Ideal.span {a}).mkQ =
      Submodule.comap (LinearMap.mul R R b) (Ideal.span {a}) := by
    ext x
    rw [mem_comap, mem_torsionBy_iff, ← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_comap, LinearMap.mul_apply_apply, smul_eq_mul]
  have hcomp : Ideal.mulQuot b (Ideal.span {a}) ∘ₗ (Ideal.span {a}).mkQ =
      (b • Ideal.span {a}).mkQ ∘ₗ LinearMap.mul R R b := mapQ_mkQ _ _ _
  have h : (torsionBy R (R ⧸ Ideal.span {a}) b).map (Ideal.mulQuot b (Ideal.span {a})) =
      Submodule.map (b • Ideal.span {a}).mkQ (Ideal.span {a} ⊓ Ideal.span {b}) := by
    rw [← map_comap_eq_of_surjective (mkQ_surjective (Ideal.span {a})) (torsionBy R _ b), hcomap,
      ← map_comp, hcomp, map_comp, map_comap_eq, Ideal.range_mul', inf_comm]
  rw [← h, (Submodule.equivMapOfInjective _ (Ideal.mulQuot_injective _ hb) _).length_eq]

/-- For non-zero-divisors `a` and `b`, the `b`-torsion of `R ⧸ (a)` has the same length as the
`a`-torsion of `R ⧸ (b)`: both are the length of `((a) ⊓ (b)) ⧸ (ab)`. -/
theorem length_torsionBy_quotient_span_singleton_comm (ha : a ∈ R⁰) (hb : b ∈ R⁰) :
    Module.length R (torsionBy R (R ⧸ Ideal.span {a}) b) =
      Module.length R (torsionBy R (R ⧸ Ideal.span {b}) a) := by
  have h : b • Ideal.span {a} = a • Ideal.span {b} := by
    simp only [← Submodule.ideal_span_singleton_smul, smul_eq_mul, mul_comm]
  rw [length_torsionBy_quotient_span_singleton a hb, length_torsionBy_quotient_span_singleton b ha,
    h, inf_comm]

private lemma notMem_of_mem_minimalPrimes (ha : a ∈ R⁰) (q : Ideal R) (hq : q ∈ minimalPrimes R) :
    a ∉ q :=
  fun h ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h hq ha

/-- A prime that does not contain `a` contributes zero to `Σ_q ord_{R_q}(a) · ord_{R/q}(b)`. -/
private lemma ord_localization_eq_zero (q : PrimeSpectrum R) (hq : a ∉ q.asIdeal) :
    Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ a) = 0 :=
  Ring.ord_of_isUnit (IsLocalization.map_units (M := q.asIdeal.primeCompl) _ ⟨a, hq⟩)

private lemma krullDimLE_quotient_span_singleton [Ring.KrullDimLE 2 R] (ha : a ∈ R⁰) :
    Ring.KrullDimLE 1 (R ⧸ Ideal.span {a}) := by
  rw [Ring.KrullDimLE, Order.krullDimLE_iff, ← ENat.WithBot.add_le_add_one_right_iff]
  exact (ringKrullDim_quotient_span_singleton_succ_le_of_notMem_minimalPrimes
    (notMem_of_mem_minimalPrimes ha)).trans Order.KrullDimLE.krullDim_le

variable [IsNoetherianRing R]

/-- The minimal primes of `R ⧸ (a)` are the primes of height one of `R` containing `a`. -/
private lemma image_comap_minimalPrimes_quotient_span_singleton (ha : a ∈ R⁰) :
    PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {a})) ''
        {q | q.asIdeal ∈ minimalPrimes (R ⧸ Ideal.span {a})} =
      {q | q.asIdeal.height = 1 ∧ a ∈ q.asIdeal} := by
  ext q
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h : (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {a})) q).asIdeal ∈
        (Ideal.span {a}).minimalPrimes := by
      rw [Ideal.minimalPrimes_eq_comap]
      exact ⟨_, hq, rfl⟩
    exact ⟨Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton
      (notMem_of_mem_minimalPrimes ha) h, h.le (Ideal.mem_span_singleton_self a)⟩
  · rintro ⟨hq, haq⟩
    have h := Ideal.mem_minimalPrimes_span_singleton_of_height_eq_one
      (notMem_of_mem_minimalPrimes ha) haq hq
    rw [Ideal.minimalPrimes_eq_comap] at h
    obtain ⟨p, hp, hpq⟩ := h
    exact ⟨⟨p, hp.isPrime⟩, hp, PrimeSpectrum.ext hpq⟩

/-- The sum over the minimal primes of `R ⧸ (a)` in the length formula for `R ⧸ (a)`, written as a
sum over the primes of height one of `R`. -/
private lemma finsum_minimalPrimes_quotient_span_singleton (ha : a ∈ R⁰) (b : R) :
    ∑ᶠ (q : PrimeSpectrum (R ⧸ Ideal.span {a}))
        (_ : q.asIdeal ∈ minimalPrimes (R ⧸ Ideal.span {a})),
        Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) *
          Ring.ord ((R ⧸ Ideal.span {a}) ⧸ q.asIdeal)
            (Ideal.Quotient.mk q.asIdeal (Ideal.Quotient.mk _ b)) =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
        Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ a) *
          Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b) := by
  let π := Ideal.Quotient.mk (Ideal.span {a})
  have hπ : Surjective π := Ideal.Quotient.mk_surjective
  trans ∑ᶠ q ∈ PrimeSpectrum.comap π '' {q | q.asIdeal ∈ minimalPrimes (R ⧸ Ideal.span {a})},
    Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ a) *
      Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b)
  · rw [finsum_mem_image (PrimeSpectrum.comap_injective_of_surjective π hπ).injOn]
    refine finsum_congr fun q ↦ finsum_congr fun _ ↦ ?_
    congr 1
    · rw [Ideal.length_localization_quotient, Ideal.map_span, Set.image_singleton]
      rfl
    · let e : (R ⧸ q.asIdeal.comap π) ≃+* (R ⧸ Ideal.span {a}) ⧸ q.asIdeal :=
        RingEquiv.ofBijective (Ideal.quotientMap q.asIdeal π le_rfl)
          ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hπ⟩
      exact TauCeti.Ring.ord_ringEquiv e (Ideal.Quotient.mk _ b)
  · rw [image_comap_minimalPrimes_quotient_span_singleton ha]
    refine finsum_congr fun q ↦ ?_
    by_cases haq : a ∈ q.asIdeal <;> simp [haq, ord_localization_eq_zero]

/-- The length of `R ⧸ (a, b)` in a ring of dimension at most two, as the length formula for the
ring `R ⧸ (a)` of dimension at most one. -/
private lemma length_quotient_span_sup_span [Ring.KrullDimLE 2 R] (ha : a ∈ R⁰)
    (hab : ∀ q : Ideal R, q.IsPrime → q.height = 1 → a ∈ q → b ∉ q) :
    Module.length R (R ⧸ Ideal.span {a} ⊔ Ideal.span {b}) =
        Module.length R (torsionBy R (R ⧸ Ideal.span {a}) b) +
          ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
            Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ a) *
              Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b) ∧
      Module.length R (torsionBy R (R ⧸ Ideal.span {a}) b) ≠ ⊤ := by
  let B := R ⧸ Ideal.span {a}
  let π : R →+* B := Ideal.Quotient.mk (Ideal.span {a})
  have : Ring.KrullDimLE 1 B := krullDimLE_quotient_span_singleton ha
  have hb (q : Ideal B) (hq : q ∈ minimalPrimes B) : π b ∉ q := by
    obtain ⟨h1, haq⟩ := (image_comap_minimalPrimes_quotient_span_singleton ha).le
      ⟨⟨q, hq.isPrime⟩, hq, rfl⟩
    exact hab _ (PrimeSpectrum.isPrime _) h1 haq
  -- Lengths over `R` and over its quotient `B` agree.
  have htor : Module.length R (torsionBy R B b) = Module.length B (torsionBy B B (π b)) := by
    let e : torsionBy R B b ≃ₗ[R] torsionBy B B (π b) :=
      LinearEquiv.ofEq _ ((torsionBy B B (π b)).restrictScalars R) (Submodule.ext fun _ ↦ Iff.rfl)
    rw [e.length_eq,
      Module.length_eq_of_surjective (R := B) (S := R) Ideal.Quotient.mk_surjective]
  have hquot : Module.length R (R ⧸ Ideal.span {a} ⊔ Ideal.span {b}) =
      Module.length B (QuotSMulTop (π b) B) := by
    have h : (Ideal.span {b} • ⊤ : Submodule R B) =
        (π b • ⊤ : Submodule B B).restrictScalars R := by
      rw [Submodule.ideal_span_singleton_smul]
      ext x
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.restrictScalars_mem]
      rfl
    rw [← Ideal.length_quotient_quotient_smul_top, (Submodule.quotEquivOfEq _ _ h).length_eq,
      (Submodule.Quotient.restrictScalarsEquiv R _).length_eq,
      Module.length_eq_of_surjective (R := B) (S := R) Ideal.Quotient.mk_surjective]
  rw [htor, hquot, ← finsum_minimalPrimes_quotient_span_singleton ha]
  refine ⟨?_, Module.length_ne_top_iff.mpr (isFiniteLength_torsionBy_of_notMem_minimalPrimes hb)⟩
  simpa only [Ideal.length_localizedModule_self] using
    length_quotSMulTop_eq_length_torsionBy_add_finsum hb B

/-- **Symmetry of the intersection of two principal divisors.** Let `R` be a Noetherian ring of
Krull dimension at most two, and `a` and `b` non-zero-divisors of `R` that no prime of height one
contains simultaneously. Then
`Σ_q ord_{R_q}(a) · ord_{R/q}(b) = Σ_q ord_{R_q}(b) · ord_{R/q}(a)`,
the sums running over the primes `q` of height one.

For `R` the local ring of an integral scheme at a point of codimension two, the left-hand side is
the multiplicity of that point in the cycle cut out by `b` on the divisor of `a`. -/
theorem finsum_ord_localization_mul_ord_quotient_comm [Ring.KrullDimLE 2 R]
    (ha : a ∈ R⁰) (hb : b ∈ R⁰)
    (hab : ∀ q : Ideal R, q.IsPrime → q.height = 1 → a ∈ q → b ∉ q) :
    ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
        Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ a) *
          Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b) =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
        Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ b) *
          Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a) := by
  -- Both sums are `ℓ(R ⧸ (a, b))` minus a finite torsion length, and both lengths are symmetric.
  obtain ⟨h₁, hfin⟩ := length_quotient_span_sup_span ha hab
  obtain ⟨h₂, -⟩ := length_quotient_span_sup_span hb fun q hq h1 hbq haq ↦ hab q hq h1 haq hbq
  refine WithTop.add_left_cancel hfin (h₁.symm.trans ?_)
  rw [sup_comm, h₂, length_torsionBy_quotient_span_singleton_comm hb ha]
  rfl

/-- In the sum `Σ_q ord_{R_q}(a) · ord_{R/q}(b)` over the primes of height one, only the finitely
many primes containing `a` contribute, and their terms are finite. So the sum may be computed in
`ℕ`. -/
private lemma toNat_finsum_ord_localization_mul_ord_quotient [Ring.KrullDimLE 2 R] (ha : a ∈ R⁰)
    (hab : ∀ q : Ideal R, q.IsPrime → q.height = 1 → a ∈ q → b ∉ q) :
    (∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
        Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ a) *
          Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b)).toNat =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
        (Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ a)).toNat *
          (Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b)).toNat := by
  have hfin : {q : PrimeSpectrum R | q.asIdeal.height = 1 ∧ a ∈ q.asIdeal}.Finite := by
    rw [← image_comap_minimalPrimes_quotient_span_singleton ha]
    exact ((minimalPrimes.finite_of_isNoetherianRing _).preimage
      fun _ _ _ _ ↦ PrimeSpectrum.ext).image _
  -- Only the primes containing `a` contribute.
  have hs {M : Type} [AddCommMonoid M] (F : PrimeSpectrum R → M)
      (hF : ∀ q : PrimeSpectrum R, a ∉ q.asIdeal → F q = 0) :
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1), F q = ∑ q ∈ hfin.toFinset, F q := by
    rw [← finsum_mem_eq_finite_toFinset_sum F hfin]
    refine finsum_congr fun q ↦ ?_
    by_cases haq : a ∈ q.asIdeal <;> simp [haq, hF]
  rw [hs _ fun q hq ↦ by rw [ord_localization_eq_zero q hq, zero_mul],
    hs _ fun q hq ↦ by rw [ord_localization_eq_zero q hq, ENat.toNat_zero, zero_mul],
    ENat.toNat_sum]
  · exact Finset.sum_congr rfl fun q _ ↦ ENat.toNat_mul _ _
  intro q hq
  obtain ⟨h1, haq⟩ := hfin.mem_toFinset.mp hq
  have : Ring.KrullDimLE 1 (Localization.AtPrime q.asIdeal) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal, h1]
    rfl
  have : Ring.KrullDimLE 1 (R ⧸ q.asIdeal) := by
    have := krullDimLE_quotient_span_singleton ha
    exact Ring.krullDimLE_iff.mpr ((ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).mpr haq))).trans
        (Ring.krullDimLE_iff.mp this))
  refine WithTop.mul_ne_top (Ring.ord_ne_top ?_) (Ring.ord_ne_top ?_)
  · exact IsLocalization.map_nonZeroDivisors_le q.asIdeal.primeCompl _
      (Submonoid.mem_map_of_mem _ ha)
  · exact mem_nonZeroDivisors_of_ne_zero
      (Ideal.Quotient.eq_zero_iff_mem.not.mpr (hab _ q.isPrime h1 haq))
/-- **Symmetry of the intersection of two principal divisors, in natural numbers.** All orders at
the primes of height one containing `a` or `b` are finite, so
`TauCeti.finsum_ord_localization_mul_ord_quotient_comm` holds for the multiplicities in `ℕ`. -/
theorem finsum_toNat_ord_localization_mul_toNat_ord_quotient_comm [Ring.KrullDimLE 2 R]
    (ha : a ∈ R⁰) (hb : b ∈ R⁰)
    (hab : ∀ q : Ideal R, q.IsPrime → q.height = 1 → a ∈ q → b ∉ q) :
    ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
        (Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ a)).toNat *
          (Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b)).toNat =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
        (Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ b)).toNat *
          (Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a)).toNat := by
  rw [← toNat_finsum_ord_localization_mul_ord_quotient ha hab,
    ← toNat_finsum_ord_localization_mul_ord_quotient hb fun q hq h1 hbq haq ↦ hab q hq h1 haq hbq,
    finsum_ord_localization_mul_ord_quotient_comm ha hb hab]

end Comm

end TauCeti
