/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Module.Presentation.Quadratic
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Height
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Length
import TauCeti.RingTheory.Localization.AtPrime.Basic
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# The divisorial characteristic ideal of a torsion module

Let `M` be a finitely generated torsion module over a noetherian normal domain `A`, with
characteristic divisor `div_A(M) = Σ_𝔭 length_{A_𝔭}(M_𝔭) [𝔭]` (`TauCeti.Iwasawa.charDivisor`).
Its *divisorial characteristic ideal* is the ideal of `A` cut out by the localizations at the
height-one primes:

  `Ch_A(M) = { a ∈ A | a ∈ 𝔪_𝔭 ^ length_{A_𝔭}(M_𝔭) in A_𝔭 for every prime 𝔭 of height one }`,

the intersection of the symbolic powers `𝔭 ^ (n_𝔭)` of the primes of `div_A(M)`. Over a unique
factorization domain such as `ℤ_p⟦T⟧` it is the principal characteristic ideal
`TauCeti.Iwasawa.charIdeal`, the product `∏_𝔭 𝔭 ^ n_𝔭`. Over a normal domain which is not
factorial, such as the normal coefficient ring of a Hida family, the height-one primes need not be
principal and the product `∏_𝔭 𝔭 ^ n_𝔭` need not be the intersection of its localizations at the
height-one primes. There `Ch_A(M)` is the characteristic ideal against which `p`-adic `L`-functions
are compared: its order at every height-one prime `𝔭` is the length of `M_𝔭`.

## Main definitions

* `TauCeti.Iwasawa.divisorialCharIdeal A M`: the divisorial characteristic ideal of `M`.

## Main results

* `TauCeti.Iwasawa.mem_divisorialCharIdeal_iff`: the membership criterion at the localizations.
* `TauCeti.Iwasawa.map_divisorialCharIdeal_of_height_eq_one`: at a prime `𝔭` of height one,
  `Ch_A(M) A_𝔭 = 𝔪_𝔭 ^ length_{A_𝔭}(M_𝔭)`.
* `TauCeti.Iwasawa.divisorialCharIdeal_eq_iInf_comap_map`: `Ch_A(M)` is divisorial, the
  intersection of its localizations at the primes of height one.
* `TauCeti.Iwasawa.divisorialCharIdeal_eq_of_exact`: in a short exact sequence
  `0 → M → N → P → 0`, `Ch_A(N)` is the divisorial hull of `Ch_A(M) Ch_A(P)`.
* `TauCeti.Iwasawa.charIdeal_le_divisorialCharIdeal` and
  `TauCeti.Iwasawa.divisorialCharIdeal_eq_charIdeal`: the product ideal is contained in `Ch_A(M)`,
  with equality over a unique factorization domain.
* `TauCeti.Iwasawa.fittingIdeal_le_divisorialCharIdeal`: over a noetherian normal domain the
  zeroth Fitting ideal is contained in `Ch_A(M)`.
* `TauCeti.Iwasawa.divisorialCharIdeal_eq_iInf_comap_map_fittingIdeal`: for torsion `M`, `Ch_A(M)`
  is the divisorial hull of `Fitt₀(M)`, so it lies in every divisorial ideal containing `Fitt₀(M)`
  (`TauCeti.Iwasawa.divisorialCharIdeal_le_of_fittingIdeal_le`).
* `TauCeti.Iwasawa.divisorialCharIdeal_eq_top_iff`: `Ch_A(M) = A` iff `M` is pseudo-null.
* `TauCeti.IsQuadraticallyPresented.of_hasProjectiveDimensionLE_one` and
  `TauCeti.Iwasawa.fittingIdeal_eq_divisorialCharIdeal`: over a noetherian integrally closed local
  domain, a finitely generated torsion module of projective dimension at most one has a square
  presentation, and `Fitt₀(M) = Ch_A(M)`.

## References

* N. Bourbaki, *Commutative Algebra*, Chapter VII, §4.
* C. Skinner and E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014),
  §3.1.8.
-/

public section

open IsLocalRing

namespace TauCeti.Iwasawa

variable (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

/-- The *divisorial characteristic ideal* of a module `M` over a commutative ring `A`: the
elements of `A` whose image in `A_𝔭` lies in `𝔪_𝔭 ^ div_A(M)(𝔭)` for every prime `𝔭`. Only the
primes of height one in the support of the characteristic divisor `div_A(M)` impose a condition.
It is meant for finitely generated torsion modules over a noetherian normal domain, and agrees
with `TauCeti.Iwasawa.charIdeal` over a unique factorization domain
(`divisorialCharIdeal_eq_charIdeal`). -/
noncomputable def divisorialCharIdeal : Ideal A :=
  ⨅ 𝔭 : PrimeSpectrum A, (maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭).comap
    (algebraMap A (Localization.AtPrime 𝔭.asIdeal))

variable {A M}

/-- The divisorial characteristic ideal as an intersection over all primes. -/
theorem divisorialCharIdeal_def : divisorialCharIdeal A M = ⨅ 𝔭 : PrimeSpectrum A,
    (maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭).comap
      (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) :=
  (rfl)

/-- An element lies in the divisorial characteristic ideal iff its image in each localization
`A_𝔭` lies in `𝔪_𝔭 ^ div_A(M)(𝔭)`. -/
theorem mem_divisorialCharIdeal_iff {a : A} :
    a ∈ divisorialCharIdeal A M ↔ ∀ 𝔭 : PrimeSpectrum A,
      algebraMap A (Localization.AtPrime 𝔭.asIdeal) a ∈
        maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭 := by
  simp only [divisorialCharIdeal_def, Ideal.mem_iInf, Ideal.mem_comap]

/-- A prime outside the support of the characteristic divisor imposes no condition. -/
private theorem comap_maximalIdeal_pow_charDivisor_eq_top {𝔭 : PrimeSpectrum A}
    (h : charDivisor A M 𝔭 = 0) :
    (maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭).comap
      (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) = ⊤ := by
  rw [h, pow_zero, Ideal.one_eq_top, Ideal.comap_top]

/-- The divisorial characteristic ideal as an intersection over the primes of height one. -/
theorem divisorialCharIdeal_eq_iInf_height_eq_one :
    divisorialCharIdeal A M = ⨅ (𝔭 : PrimeSpectrum A) (_ : 𝔭.asIdeal.height = 1),
      (maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭).comap
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  refine le_antisymm (le_iInf₂ fun 𝔭 _ ↦ iInf_le _ 𝔭) (le_iInf fun 𝔭 ↦ ?_)
  by_cases h : 𝔭.asIdeal.height = 1
  · exact iInf₂_le 𝔭 h
  · rw [comap_maximalIdeal_pow_charDivisor_eq_top (charDivisor_apply_of_height_ne_one h)]
    exact le_top

/-- The divisorial characteristic ideal is the finite intersection over the support of the
characteristic divisor. -/
private theorem divisorialCharIdeal_eq_finsetInf : divisorialCharIdeal A M =
    (charDivisor A M).support.inf fun 𝔭 ↦
      (maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭).comap
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  rw [Finset.inf_eq_iInf]
  refine le_antisymm (le_iInf₂ fun 𝔭 _ ↦ iInf_le _ 𝔭) (le_iInf fun 𝔭 ↦ ?_)
  by_cases h : 𝔭 ∈ (charDivisor A M).support
  · exact iInf₂_le 𝔭 h
  · rw [comap_maximalIdeal_pow_charDivisor_eq_top (Finsupp.notMem_support_iff.mp h)]
    exact le_top

/-- At a prime `𝔭` of height one, the divisorial characteristic ideal generates
`𝔪_𝔭 ^ div_A(M)(𝔭)` in `A_𝔭`: its order at `𝔭` is the multiplicity of `𝔭` in `div_A(M)`, which
is the length of `M_𝔭` when `M` is finitely generated and torsion over a noetherian ring. -/
theorem map_divisorialCharIdeal_of_height_eq_one {𝔭 : PrimeSpectrum A}
    (h : 𝔭.asIdeal.height = 1) :
    (divisorialCharIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭 := by
  refine le_antisymm ((Ideal.map_mono (iInf_le _ 𝔭)).trans_eq
    (IsLocalization.map_under 𝔭.asIdeal.primeCompl _ _)) ?_
  rw [divisorialCharIdeal_eq_finsetInf,
    ← IsLocalization.mapFrameHom_apply 𝔭.asIdeal.primeCompl, map_finset_inf]
  refine Finset.le_inf fun 𝔮 h𝔮 ↦ ?_
  rw [Function.comp_apply, IsLocalization.mapFrameHom_apply]
  obtain rfl | hne := eq_or_ne 𝔮 𝔭
  · exact (IsLocalization.map_under 𝔮.asIdeal.primeCompl _ _).ge
  -- A prime `𝔮 ≠ 𝔭` of height one is not contained in `𝔭`; a power of `x ∈ 𝔮 \ 𝔭` lies in the
  -- `𝔮`-term and becomes a unit in `A_𝔭`.
  have h𝔮1 := height_eq_one_of_mem_support_charDivisor h𝔮
  have : 𝔮.asIdeal.FiniteHeight := (Ideal.finiteHeight_iff _).mpr (.inr (by simp [h𝔮1]))
  obtain ⟨x, hx𝔮, hx𝔭⟩ := Set.not_subset.mp fun hle : 𝔮.asIdeal ≤ 𝔭.asIdeal ↦
    hne (PrimeSpectrum.ext (Ideal.eq_of_le_of_height_le _ hle (h.trans h𝔮1.symm).le))
  have hmem : x ^ charDivisor A M 𝔮 ∈ (maximalIdeal (Localization.AtPrime 𝔮.asIdeal) ^
      charDivisor A M 𝔮).comap (algebraMap A (Localization.AtPrime 𝔮.asIdeal)) := by
    rw [Ideal.mem_comap, map_pow]
    refine Ideal.pow_mem_pow ?_ _
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx𝔮
  rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmem)
    (IsLocalization.map_units _ (⟨_, fun hx ↦ hx𝔭 (𝔭.isPrime.mem_of_pow_mem _ hx)⟩ :
      𝔭.asIdeal.primeCompl))]
  exact le_top

/-- **The divisorial characteristic ideal is divisorial**: it is the intersection of its
localizations at the primes of height one. -/
theorem divisorialCharIdeal_eq_iInf_comap_map :
    divisorialCharIdeal A M = ⨅ (𝔭 : PrimeSpectrum A) (_ : 𝔭.asIdeal.height = 1),
      ((divisorialCharIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal))).comap
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  conv_lhs => rw [divisorialCharIdeal_eq_iInf_height_eq_one]
  exact iInf_congr fun 𝔭 ↦ iInf_congr fun h ↦ by rw [map_divisorialCharIdeal_of_height_eq_one h]

/-- The divisorial characteristic ideal is the unit ideal exactly when the characteristic divisor
vanishes. -/
theorem divisorialCharIdeal_eq_top_iff_charDivisor_eq_zero :
    divisorialCharIdeal A M = ⊤ ↔ charDivisor A M = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun 𝔭 ↦ ?_, fun h ↦ ?_⟩
  · have h1 := mem_divisorialCharIdeal_iff.mp (h ▸ Submodule.mem_top : (1 : A) ∈ _) 𝔭
    rw [map_one] at h1
    by_contra hne
    exact (maximalIdeal.isMaximal _).ne_top
      ((Ideal.eq_top_iff_one _).mpr (Ideal.pow_le_self hne h1))
  · simp [divisorialCharIdeal_def, h]

/-- The divisorial characteristic ideal of a pseudo-null module is the unit ideal. -/
@[simp]
theorem IsPseudoNull.divisorialCharIdeal_eq_top (h : IsPseudoNull A M) :
    divisorialCharIdeal A M = ⊤ :=
  divisorialCharIdeal_eq_top_iff_charDivisor_eq_zero.mpr h.charDivisor_eq_zero

/-- The divisorial characteristic ideal of the zero module is the unit ideal. -/
@[simp]
theorem divisorialCharIdeal_of_subsingleton [Subsingleton M] : divisorialCharIdeal A M = ⊤ :=
  IsPseudoNull.of_subsingleton.divisorialCharIdeal_eq_top

/-- A finitely generated torsion module over a noetherian ring has divisorial characteristic
ideal `A` iff it is pseudo-null. -/
theorem divisorialCharIdeal_eq_top_iff [IsNoetherianRing A] [Module.Finite A M]
    (hM : Module.IsTorsion A M) : divisorialCharIdeal A M = ⊤ ↔ IsPseudoNull A M := by
  rw [divisorialCharIdeal_eq_top_iff_charDivisor_eq_zero, charDivisor_eq_zero_iff hM]

variable {N P : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

/-- The divisorial characteristic ideal is invariant under pseudo-isomorphism. -/
theorem IsPseudoIsomorphism.divisorialCharIdeal_eq {f : M →ₗ[A] N}
    (hf : IsPseudoIsomorphism f) : divisorialCharIdeal A M = divisorialCharIdeal A N := by
  rw [divisorialCharIdeal_def, divisorialCharIdeal_def, hf.charDivisor_eq]

/-- **The divisorial characteristic ideal in a short exact sequence.** For a short exact sequence
`0 → M → N → P → 0` of finitely generated torsion modules over a noetherian ring, `Ch_A(N)` is the
divisorial hull of the product `Ch_A(M) Ch_A(P)`: the intersection of its localizations at the
primes of height one. -/
theorem divisorialCharIdeal_eq_of_exact [IsNoetherianRing A] [Module.Finite A N]
    (hN : Module.IsTorsion A N) {f : M →ₗ[A] N} {g : N →ₗ[A] P} (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    divisorialCharIdeal A N = ⨅ (𝔭 : PrimeSpectrum A) (_ : 𝔭.asIdeal.height = 1),
      ((divisorialCharIdeal A M * divisorialCharIdeal A P).map
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal))).comap
          (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  rw [divisorialCharIdeal_eq_iInf_height_eq_one]
  refine iInf_congr fun 𝔭 ↦ iInf_congr fun h ↦ ?_
  rw [Ideal.map_mul, map_divisorialCharIdeal_of_height_eq_one h,
    map_divisorialCharIdeal_of_height_eq_one h, ← pow_add,
    charDivisor_eq_add_of_exact hN hfg hf hg, add_apply]

/-- In a short exact sequence `0 → M → N → P → 0` of finitely generated torsion modules over a
noetherian ring, `Ch_A(M) Ch_A(P) ≤ Ch_A(N)`. -/
theorem mul_divisorialCharIdeal_le_of_exact [IsNoetherianRing A] [Module.Finite A N]
    (hN : Module.IsTorsion A N) {f : M →ₗ[A] N} {g : N →ₗ[A] P} (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    divisorialCharIdeal A M * divisorialCharIdeal A P ≤ divisorialCharIdeal A N := by
  rw [divisorialCharIdeal_eq_of_exact hN hfg hf hg]
  exact le_iInf₂ fun _ _ ↦ Ideal.le_comap_map

/-- The characteristic ideal `∏_𝔭 𝔭 ^ n_𝔭` is contained in the divisorial characteristic
ideal. -/
theorem charIdeal_le_divisorialCharIdeal : charIdeal A M ≤ divisorialCharIdeal A M :=
  le_iInf fun 𝔭 ↦ Ideal.map_le_iff_le_comap.mp <|
    (Ideal.map_mono (charIdeal_le_pow_charDivisor 𝔭)).trans_eq
      (by rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal])

/-- For a prime `𝔭` of height one, the divisorial characteristic ideal of `A ⧸ 𝔭` is `𝔭`. -/
@[simp]
theorem divisorialCharIdeal_quotient_of_height_eq_one {𝔭 : Ideal A} [𝔭.IsPrime]
    (h : 𝔭.height = 1) : divisorialCharIdeal A (A ⧸ 𝔭) = 𝔭 := by
  refine le_antisymm ?_ ((charIdeal_quotient_of_height_eq_one h).symm.trans_le
    charIdeal_le_divisorialCharIdeal)
  refine (iInf_le _ ⟨𝔭, inferInstance⟩).trans_eq ?_
  rw [charDivisor_quotient_of_height_eq_one h, Finsupp.single_eq_same, pow_one]
  exact Localization.AtPrime.under_maximalIdeal

/-- **Agreement with the characteristic ideal over a unique factorization domain.** Over a unique
factorization domain every prime `𝔭` of height one is principal, generated by a prime element
`π_𝔭`, and the divisorial characteristic ideal is the principal ideal
`charIdeal A M = (∏_𝔭 π_𝔭 ^ n_𝔭)`. -/
theorem divisorialCharIdeal_eq_charIdeal [IsDomain A] [UniqueFactorizationMonoid A] :
    divisorialCharIdeal A M = charIdeal A M := by
  classical
  refine le_antisymm (fun a ha ↦ ?_) charIdeal_le_divisorialCharIdeal
  -- Choose a prime generator `π 𝔭` of every prime `𝔭` in the support of the divisor.
  obtain ⟨π, hπ, hchar⟩ := exists_prime_charIdeal_eq_span_prod (A := A) (M := M)
  rw [hchar, Finsupp.prod, Ideal.mem_span_singleton]
  refine Finset.prod_dvd_of_isRelPrime (fun 𝔭 h𝔭 𝔮 h𝔮 hne ↦ IsRelPrime.pow ?_) fun 𝔭 h𝔭 ↦ ?_
  · -- Generators of distinct primes of height one are not associated.
    refine (hπ 𝔭 h𝔭).1.irreducible.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hne ?_
    refine PrimeSpectrum.ext ?_
    rw [(hπ 𝔭 h𝔭).2, (hπ 𝔮 h𝔮).2, Ideal.span_singleton_eq_span_singleton]
    exact (hπ 𝔭 h𝔭).1.associated_of_dvd (hπ 𝔮 h𝔮).1 hdvd
  · have h := mem_divisorialCharIdeal_iff.mp ha 𝔭
    rwa [← Ideal.mem_comap, ← Ideal.under_def,
      Localization.AtPrime.under_maximalIdeal_pow_eq_span_pow (hπ 𝔭 h𝔭).1
        (hπ 𝔭 h𝔭).2, Ideal.mem_span_singleton] at h

/-- At a prime `𝔭` of height one, the zeroth Fitting ideal and the divisorial characteristic ideal
of a finitely generated torsion module over a noetherian normal domain generate the same ideal
`𝔪_𝔭 ^ length_{A_𝔭}(M_𝔭)` of the discrete valuation ring `A_𝔭`. -/
theorem map_fittingIdeal_eq_map_divisorialCharIdeal [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Module.Finite A M] (hM : Module.IsTorsion A M) {𝔭 : PrimeSpectrum A}
    (h : 𝔭.asIdeal.height = 1) :
    (fittingIdeal A M 0).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      (divisorialCharIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  have : IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h _
  have hbc := IsLocalizedModule.isBaseChange 𝔭.asIdeal.primeCompl (Localization.AtPrime 𝔭.asIdeal)
    (LocalizedModule.mkLinearMap 𝔭.asIdeal.primeCompl M)
  rw [← hbc.fittingIdeal_eq_map, map_divisorialCharIdeal_of_height_eq_one h,
    fittingIdeal_zero_eq_maximalIdeal_pow_of_length_eq (coe_charDivisor_apply hM h).symm]

/-- **The zeroth Fitting ideal lies in the divisorial characteristic ideal.** For a finitely
generated module `M` over a noetherian normal domain, `Fitt₀(M) ≤ Ch_A(M)`. -/
theorem fittingIdeal_le_divisorialCharIdeal [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Module.Finite A M] :
    fittingIdeal A M 0 ≤ divisorialCharIdeal A M := by
  by_cases hM : Module.IsTorsion A M
  swap
  · rw [← fittingIdeal_zero_ne_bot_iff_isTorsion, not_not] at hM
    exact hM ▸ bot_le
  rw [divisorialCharIdeal_eq_iInf_comap_map]
  exact le_iInf₂ fun 𝔭 h ↦ Ideal.map_le_iff_le_comap.mp
    (map_fittingIdeal_eq_map_divisorialCharIdeal hM h).le

/-- **The divisorial characteristic ideal is the divisorial hull of the zeroth Fitting ideal.**
For a finitely generated torsion module `M` over a noetherian normal domain, `Ch_A(M)` is the
intersection of the localizations of `Fitt₀(M)` at the primes of height one. -/
theorem divisorialCharIdeal_eq_iInf_comap_map_fittingIdeal [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Module.Finite A M] (hM : Module.IsTorsion A M) :
    divisorialCharIdeal A M = ⨅ (𝔭 : PrimeSpectrum A) (_ : 𝔭.asIdeal.height = 1),
      ((fittingIdeal A M 0).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal))).comap
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  conv_lhs => rw [divisorialCharIdeal_eq_iInf_comap_map]
  exact iInf_congr fun 𝔭 ↦ iInf_congr fun h ↦ by
    rw [map_fittingIdeal_eq_map_divisorialCharIdeal hM h]

/-- **`Ch_A(M)` is the least divisorial ideal containing `Fitt₀(M)`.** Let `M` be a finitely
generated torsion module over a noetherian normal domain and `I` an ideal containing the
intersection of its localizations at the primes of height one. If `Fitt₀(M) ≤ I`, then
`Ch_A(M) ≤ I`. -/
theorem divisorialCharIdeal_le_of_fittingIdeal_le [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Module.Finite A M] (hM : Module.IsTorsion A M) {I : Ideal A}
    (hI : ⨅ (𝔭 : PrimeSpectrum A) (_ : 𝔭.asIdeal.height = 1),
      (I.map (algebraMap A (Localization.AtPrime 𝔭.asIdeal))).comap
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) ≤ I)
    (hFI : fittingIdeal A M 0 ≤ I) : divisorialCharIdeal A M ≤ I := by
  rw [divisorialCharIdeal_eq_iInf_comap_map_fittingIdeal hM]
  exact (iInf₂_mono fun _ _ ↦ Ideal.comap_mono (Ideal.map_mono hFI)).trans hI

end TauCeti.Iwasawa

/-- The divisorial characteristic ideal is invariant under linear equivalence. -/
theorem LinearEquiv.divisorialCharIdeal_eq {A M N : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    TauCeti.Iwasawa.divisorialCharIdeal A M = TauCeti.Iwasawa.divisorialCharIdeal A N :=
  (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective e.bijective).divisorialCharIdeal_eq

namespace TauCeti

universe u

open CategoryTheory

/-- **Projective dimension at most one gives a square presentation.** A finitely presented
torsion module `M` of projective dimension at most one over a local domain is quadratically
presented. The kernel of a surjection `A^n → M` is projective, hence free, and of rank `n`
because `M` has rank zero. -/
theorem IsQuadraticallyPresented.of_hasProjectiveDimensionLE_one {A : Type u} {M : Type u}
    [CommRing A] [IsDomain A] [IsLocalRing A] [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] (hM : Module.IsTorsion A M)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of A M) 1) : IsQuadraticallyPresented A M := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A M
  have hK := (π.hasProjectiveDimensionLE_succ_iff_ker hπ 0).mp hpd
  have : Module.Projective A (LinearMap.ker π) :=
    (IsProjective.iff_projective _).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr hK)
  have : Module.Finite A (LinearMap.ker π) :=
    Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker π hπ)
  have : Module.Free A (LinearMap.ker π) := Module.free_of_flat_of_isLocalRing
  have h := LinearMap.rank_range_add_rank_ker π
  rw [LinearMap.range_eq_top.mpr hπ, rank_top, Module.rank_eq_zero_iff_isTorsion.mpr hM,
    zero_add, rank_fin_fun] at h
  exact of_exact (Module.finBasisOfFinrankEq A _ (Module.finrank_eq_of_rank_eq h))
    (Pi.basisFun A (Fin n)) (LinearMap.exact_subtype_ker_map π) hπ

namespace Iwasawa

/-- **Fitting ideal equals characteristic ideal in projective dimension at most one.** For a
finitely generated torsion module `M` of projective dimension at most one over a noetherian
integrally closed local domain, `Fitt₀(M) = Ch_A(M)`. -/
theorem fittingIdeal_eq_divisorialCharIdeal {A : Type u} {M : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [IsLocalRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] (hM : Module.IsTorsion A M)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of A M) 1) :
    fittingIdeal A M 0 = divisorialCharIdeal A M := by
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  obtain ⟨⟨b, hb⟩⟩ :=
    (IsQuadraticallyPresented.of_hasProjectiveDimensionLE_one hM hpd).isPrincipal_fittingIdeal
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact fittingIdeal_zero_ne_bot_iff_isTorsion.mpr hM (by simpa using hb)
  rw [divisorialCharIdeal_eq_iInf_comap_map_fittingIdeal hM, hb]
  exact span_singleton_eq_iInf_comap_map hb0

end Iwasawa

end TauCeti

end
