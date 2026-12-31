/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.Etale.Reduced
import TauCeti.RingTheory.Localization.GenericFinitePresentation
import TauCeti.RingTheory.Smooth.Locus

/-!
# Étaleness at a prime: flatness, unramifiedness, and localizations

Let `S` be an `R`-algebra. For `S` finitely presented over `R`, Mathlib's `Algebra.IsEtaleAt R q` is
equivalent to flatness of `S_q` over `R` together with `Algebra.IsUnramifiedAt R q`
(`Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt`). Only flatness at the single prime `q` is
assumed; Mathlib's `Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat` asks for flatness of all of `S`.

Étaleness also spreads out: if a localization `S_M` is formally étale over `R` and `S` is finitely
presented, then `S[1/δ]` is étale over `R` for some `δ ∈ M`. Over a domain `R` it is enough that `S`
is of finite type and that `M` contains the nonzero elements of `R`, as for the generic fibre of
`S`.

## Main results

* `Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt`: for `S` finitely presented over `R`, `S` is
  étale over `R` at `q` iff `S_q` is flat over `R` and `S` is unramified over `R` at `q`.
* `Algebra.isEtaleAt_localization_iff`: for a formally étale base change `R → R'` and a
  localization `Sₘ` of `S` at a submonoid `N`, `Sₘ` is étale over `R'` at a prime `q` iff `S` is
  étale over `R` at `q ∩ S`.
* `Algebra.isEtaleAt_bot_iff_formallyEtale`: a domain `S` is étale over `R` at `⊥` iff its
  fraction ring is formally étale over `R`; `Algebra.isEtaleAt_bot_of_isSeparable` is the case of
  a separable extension of fraction fields.
* `Algebra.exists_etale_away_of_formallyEtale`: if `S` is finitely presented over `R` and its
  localization at `M` is formally étale over `R`, then `S[1/δ]` is étale over `R` for some `δ ∈ M`.
* `Algebra.exists_etale_away_of_formallyEtale_of_isDomain`: the same for `S` of finite type over a
  domain `R`, when `M` contains the image of `R ∖ {0}`.
* `Algebra.exists_etale_away_of_isAlgebraic`: for a domain `R` with perfect fraction field (for
  instance of characteristic zero) and a reduced `R`-algebra `S` of finite type and algebraic over
  `R`, `S[1/r]` is étale over `R` for some nonzero `r : R`.
* `Algebra.isEtaleAt_of_formallyEtale_away_of_notMem`: if `S_f` is formally étale over `R`, then
  `S` is étale over `R` at every prime not containing `f`.

## References

* [The Stacks Project, Lemma 10.151.8 (08WD)](https://stacks.math.columbia.edu/tag/08WD), the
  global form: étale is flat, unramified and of finite presentation.
* `Algebra.isEtaleAt_bot_iff_formallyEtale`, `Algebra.isEtaleAt_bot_of_isSeparable`,
  `Algebra.exists_etale_away_of_formallyEtale` and `Algebra.exists_etale_away_of_isAlgebraic` are
  adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/PointClass/LinearIndependence.lean`
  (`exists_etale_away_of_isAlgebraic`), through the closed TauCetiProject/TauCeti#52226 by
  weiwensangsang.
-/

public section

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A finitely presented `R`-algebra `S` is étale over `R` at a prime `q` if and only if `S_q` is
flat over `R` and `S` is unramified over `R` at `q`. -/
theorem isEtaleAt_iff_flat_and_isUnramifiedAt [FinitePresentation R S] (q : Ideal S)
    [q.IsPrime] :
    IsEtaleAt R q ↔ Module.Flat R (Localization.AtPrime q) ∧ IsUnramifiedAt R q :=
  ⟨fun _ ↦ ⟨IsSmoothAt.flat_localization q, inferInstance⟩,
    fun ⟨_, _⟩ ↦ FormallyEtale.of_flat_of_formallyUnramified⟩

section Localization

variable {R' Sₘ : Type*} [CommRing R'] [CommRing Sₘ] [Algebra R R'] [Algebra S Sₘ]
  [Algebra R' Sₘ] [Algebra R Sₘ] [IsScalarTower R R' Sₘ] [IsScalarTower R S Sₘ]

variable (R) in
/-- Let `R'` be formally étale over `R` (for instance a localization of `R`) and `Sₘ` the
localization of an `R`-algebra `S` at a submonoid `N`, equipped with a compatible `R'`-algebra
structure. Then `Sₘ` is étale over `R'` at a prime `q` if and only if `S` is étale over `R` at
the prime `q ∩ S`. -/
theorem isEtaleAt_localization_iff (N : Submonoid S) [FormallyEtale R R']
    [IsLocalization N Sₘ] (q : Ideal Sₘ) [q.IsPrime] :
    IsEtaleAt R' q ↔ IsEtaleAt R (q.under S) := by
  -- The local ring of `Sₘ` at `q` is the local ring of `S` at `q ∩ S`, as an `S`-algebra.
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    N (Localization.AtPrime q) q
  let e : Localization.AtPrime (q.under S) ≃ₐ[R] Localization.AtPrime q :=
    (IsLocalization.algEquiv (q.under S).primeCompl _ _).restrictScalars R
  exact (FormallyEtale.iff_restrictScalars (R := R) (A := R')).symm.trans
    (FormallyEtale.iff_of_equiv e.symm)

end Localization

/-- A domain `S` over `R` is étale over `R` at the zero ideal if and only if its fraction ring `L`
is formally étale over `R`. -/
theorem isEtaleAt_bot_iff_formallyEtale (L : Type*) [IsDomain S] [CommRing L] [Algebra S L]
    [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L] :
    IsEtaleAt R (⊥ : Ideal S) ↔ FormallyEtale R L := by
  have : IsLocalization (nonZeroDivisors S) (Localization (⊥ : Ideal S).primeCompl) := by
    rw [← Ideal.primeCompl_bot]; infer_instance
  exact FormallyEtale.iff_of_equiv ((IsLocalization.algEquiv (nonZeroDivisors S)
    (Localization (⊥ : Ideal S).primeCompl) L).restrictScalars R)

/-- Let `R` be a domain with fraction ring `K`. A domain `S` over `R` whose fraction ring `L` is
separable over `K` is étale over `R` at the zero ideal. -/
theorem isEtaleAt_bot_of_isSeparable (K L : Type*) [IsDomain R] [IsDomain S] [CommRing K]
    [CommRing L] [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L] [Algebra R L]
    [IsScalarTower R S L] [Algebra K L] [IsScalarTower R K L] [Algebra.IsSeparable K L] :
    IsEtaleAt R (⊥ : Ideal S) := by
  let : Field K := IsFractionRing.toField R
  let : Field L := IsFractionRing.toField S
  have : FormallyEtale R K := .of_isLocalization (nonZeroDivisors R)
  have : FormallyEtale K L := .of_isSeparable K L
  have : FormallyEtale R L := .comp R K L
  exact (isEtaleAt_bot_iff_formallyEtale L).mpr ‹_›

/-- **Étaleness spreads out from a localization.** Let `S` be a finitely presented `R`-algebra and
`L` its localization at a submonoid `M`, for instance its total fraction ring. If `L` is formally
étale over `R`, then `S[1/δ]` is étale over `R` for some `δ ∈ M`. -/
theorem exists_etale_away_of_formallyEtale [FinitePresentation R S] (M : Submonoid S) (L : Type*)
    [CommRing L] [Algebra S L] [IsLocalization M L] [Algebra R L] [IsScalarTower R S L]
    [FormallyEtale R L] : ∃ δ ∈ M, Etale R (Localization.Away δ) := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (isOpen_etaleLocus (R := R) (A := S)).isClosed_compl
  -- The ideal `I` of the complement of the étale locus meets `M`: a prime of `S` disjoint from `M`
  -- comes from a prime of `L`, so it lies in the étale locus.
  obtain ⟨δ, hδI, hδM⟩ : ∃ δ ∈ I, δ ∈ M := by
    by_contra! H
    obtain ⟨p, hp, hIp, hdisj⟩ := Ideal.exists_le_prime_disjoint I M (Set.disjoint_left.mpr H)
    obtain ⟨q, _, rfl⟩ : ∃ q : Ideal L, ∃ _ : q.IsPrime, q.under S = p :=
      ⟨_, IsLocalization.isPrime_of_isPrime_disjoint M L p hp hdisj.symm,
        IsLocalization.under_map_of_isPrime_disjoint M L hp hdisj.symm⟩
    have : IsEtaleAt R q :=
      FormallyEtale.comp R L (Localization.AtPrime q)
    exact (hI.ge ((PrimeSpectrum.mem_zeroLocus ⟨_, hp⟩ _).mpr hIp) :)
      ((isEtaleAt_localization_iff R M q).mp ‹_›)
  exact ⟨δ, hδM, basicOpen_subset_etaleLocus_iff_etale.mp <| Set.compl_subset_compl.mp <|
    hI.trans_subset fun p hp ↦ Set.notMem_compl_iff.mpr (hp hδI)⟩

/-- Étaleness spreads out from a localization, for a finite type algebra `S` over a domain `R`. Let
`L` be the localization of `S` at a submonoid `M` containing the image of `R ∖ {0}`, for instance
the generic fibre of `S`. If `L` is formally étale over `R`, then `S[1/δ]` is étale over `R` for
some `δ ∈ M`. -/
theorem exists_etale_away_of_formallyEtale_of_isDomain [IsDomain R] [FiniteType R S]
    (M : Submonoid S) (hM : algebraMapSubmonoid S (nonZeroDivisors R) ≤ M) (L : Type*)
    [CommRing L] [Algebra S L] [IsLocalization M L] [Algebra R L] [IsScalarTower R S L]
    [FormallyEtale R L] : ∃ δ ∈ M, Etale R (Localization.Away δ) := by
  -- Inverting a nonzero `r : R` makes `S` finitely presented.
  obtain ⟨r, hr, _⟩ := TauCeti.exists_finitePresentation_away_of_finiteType (R := R) (S := S)
  let rS : S := algebraMap R S r
  have hrM : rS ∈ M := hM (mem_algebraMapSubmonoid_of_mem ⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩)
  let B := Localization.Away rS
  have hle : Submonoid.powers rS ≤ M := Submonoid.powers_le.mpr hrM
  let : Algebra B L := IsLocalization.localizationAlgebraOfSubmonoidLe B L _ M hle
  have : IsScalarTower S B L :=
    IsLocalization.localization_isScalarTower_of_submonoid_le B L _ M hle
  have : IsLocalization (M.map (algebraMap S B)) L :=
    IsLocalization.isLocalization_of_submonoid_le B L _ M hle
  have : IsScalarTower R B L := .to₁₃₄ _ S _ _
  obtain ⟨_, ⟨m, hm, rfl⟩, _⟩ :=
    exists_etale_away_of_formallyEtale (R := R) (M.map (algebraMap S B)) L
  have : IsLocalization.Away (rS * m) (Localization.Away (algebraMap S B m)) :=
    IsLocalization.Away.mul' B _ rS m
  exact ⟨rS * m, mul_mem hrM hm, .of_equiv ((IsLocalization.algEquiv (.powers (rS * m))
    (Localization.Away (algebraMap S B m)) (Localization.Away _)).restrictScalars R)⟩

/-- Let `R` be a domain whose fraction field is perfect, for instance of characteristic zero. A
reduced `R`-algebra `S` of finite type and algebraic over `R` becomes étale over `R` after
inverting a nonzero `r : R`. -/
theorem exists_etale_away_of_isAlgebraic [IsDomain R] [PerfectField (FractionRing R)]
    [IsReduced S] [FiniteType R S] (h_alg : Algebra.IsAlgebraic R S) :
    ∃ r : R, r ≠ 0 ∧ Etale R (Localization.Away (algebraMap R S r)) := by
  let K := FractionRing R
  let L := Localization (algebraMapSubmonoid S (nonZeroDivisors R))
  have : IsPushout R K S L := (isPushout_of_isLocalization (nonZeroDivisors R) K S L).symm
  have : FiniteType K L := .equiv inferInstance (IsPushout.equiv R K S L)
  have : Algebra.IsIntegral K L := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨s, ⟨_, r, hr, rfl⟩, rfl⟩ :=
      IsLocalization.exists_mk'_eq (algebraMapSubmonoid S (nonZeroDivisors R)) x
    have hs : IsAlgebraic K (algebraMap S L s) :=
      ((h_alg.isAlgebraic s).algHom (IsScalarTower.toAlgHom R S L)).extendScalars
        (IsFractionRing.injective R K)
    have hr0 : algebraMap R K r ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr
    convert hs.isIntegral.smul (algebraMap R K r)⁻¹
    rw [IsLocalization.mk'_eq_iff_eq_mul, smul_mul_assoc, eq_inv_smul_iff₀ hr0, algebraMap_smul K r,
      Algebra.smul_def, ← IsScalarTower.algebraMap_apply R S L, mul_comm]
  have : Module.Finite K L := Algebra.IsIntegral.finite
  have : Etale K L := TauCeti.algebraEtale_of_isReduced K L
  have : FormallyEtale R K := .of_isLocalization (nonZeroDivisors R)
  have : FormallyEtale R L := .comp R K L
  obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := exists_etale_away_of_formallyEtale_of_isDomain
    (algebraMapSubmonoid S (nonZeroDivisors R)) le_rfl L
  exact ⟨r, nonZeroDivisors.ne_zero hr, h⟩

/-- If `S_f` is formally étale over `R`, then `S` is étale over `R` at every prime not containing
`f`. -/
theorem isEtaleAt_of_formallyEtale_away_of_notMem {f : S} [FormallyEtale R (Localization.Away f)]
    (q : Ideal S) [q.IsPrime] (hq : f ∉ q) : IsEtaleAt R q :=
  mem_etaleLocus_iff.mp (basicOpen_subset_etaleLocus_iff.mpr ‹_›
    ((PrimeSpectrum.mem_basicOpen _ ⟨q, ‹_›⟩).mpr hq))

end Algebra
