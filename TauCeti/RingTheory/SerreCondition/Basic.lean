/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.RegularLocalRing.Locus
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.CohenMacaulay.Localization
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Serre's conditions `(S_n)` and `(R_n)`

Let `R` be a Noetherian ring. A finite `R`-module `M` satisfies *Serre's condition* `(S_n)` if
`depth M_p ≥ min (n, dim Supp M_p)` for every prime `p` of `R`, and `R` satisfies `(R_n)` if the
local ring `R_p` is regular for every prime `p` of height at most `n` (Stacks, Definition 10.157.1
(031P)). These are the two halves of Serre's criterion for normality, `(R_1) + (S_2)`, and the
depth condition `(S_2)` is what lets sections of a module extend across closed subsets of
codimension at least two. Serre's criterion itself is proved in
`TauCeti.RingTheory.SerreCondition.Normal`.

Depth is Mathlib's `IsLocalRing.depth` and the dimension of the support is Mathlib's
`Module.supportDim`. The zero module has depth `⊤` and support dimension `⊥`, so a prime outside
the support of `M` imposes no condition.

## Main definitions

* `Module.SatisfiesSerreS n R M`: the `R`-module `M` satisfies `(S_n)`.
* `Ring.SatisfiesSerreR n R`: every prime of `R` of height at most `n` lies in the regular locus
  `TauCeti.Excellence.regularLocus R`.

## Main results

* `Module.satisfiesSerreS_zero` and `Module.SatisfiesSerreS.mono`: every module satisfies `(S_0)`,
  and `(S_n)` implies `(S_m)` for `m ≤ n`; likewise `Ring.SatisfiesSerreR.mono`, and a regular
  ring satisfies `(R_n)` and `(S_n)` for every `n` (`IsRegularRing.satisfiesSerreR` and
  `IsRegularRing.satisfiesSerreS`).
* `Module.satisfiesSerreS_self_iff`: a ring satisfies `(S_n)` as a module over itself exactly when
  `depth R_p ≥ min (n, dim R_p)` for every prime `p`.
* `Ring.SatisfiesSerreR.localization`: `(R_n)` passes to every localization, whose local rings
  are local rings of `R`. Localization of `(S_n)` for modules is proved in
  `TauCeti.RingTheory.SerreCondition.Localization`.
* `Module.forall_satisfiesSerreS_iff_forall_isCohenMacaulay`: a finite module satisfies `(S_n)`
  for every `n` if and only if all of its localizations at primes are Cohen–Macaulay; in
  particular a finite Cohen–Macaulay module over a Noetherian local ring satisfies every `(S_n)`
  (`Module.IsCohenMacaulay.satisfiesSerreS`).
* `Module.satisfiesSerreS_one_iff`: a finite module satisfies `(S_1)` if and only if it has no
  embedded primes, that is, its associated primes are the minimal primes of its support (Stacks,
  Lemma 10.157.2 (031Q)).
* `TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one`: a Noetherian ring is
  reduced if and only if it satisfies `(R_0)` and `(S_1)` (Stacks, Lemma 10.157.3 (031R)); the
  forward half of `(R_0)` is `IsReduced.satisfiesSerreR_zero`, which needs no Noetherian
  hypothesis. More precisely `(R_0)` says that the localizations at the minimal primes are reduced
  (`Ring.satisfiesSerreR_zero_iff`), so under `(S_1)` reducedness can be checked there
  (`Module.SatisfiesSerreS.isReduced_iff_forall_mem_minimalPrimes`).

The dimension input to `Module.satisfiesSerreS_one_iff` is
`Module.supportDim_localizedModule_nonpos_iff`, in `TauCeti.RingTheory.KrullDimension.Module`:
`M_p` has zero-dimensional support exactly when `p` is a minimal prime of the support of `M`.

## References

* [Stacks Project, Section 10.157](https://stacks.math.columbia.edu/tag/031O)
-/

public section

universe u v

open IsLocalRing

namespace Module

variable (n : ℕ) (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- An `R`-module `M` satisfies *Serre's condition* `(S_n)` if for every prime `p` of `R` the depth
of `M_p` over `R_p` is at least `min (n, dim Supp M_p)`. This is meant for finite modules over a
Noetherian ring. Since the zero module has depth `⊤`, primes outside the support impose nothing.
Stacks, Definition 10.157.1 (031P). -/
@[stacks 031P]
def SatisfiesSerreS : Prop :=
  ∀ (p : Ideal R) [p.IsPrime],
    min (n : WithBot ℕ∞) (supportDim (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) ≤
      (depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) :
        WithBot ℕ∞)

variable {n R M}

/-- Unfolds `Module.SatisfiesSerreS`. -/
theorem satisfiesSerreS_iff : SatisfiesSerreS n R M ↔ ∀ (p : Ideal R) [p.IsPrime],
    min (n : WithBot ℕ∞) (supportDim (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) ≤
      (depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) :
        WithBot ℕ∞) :=
  Iff.rfl

/-- Every module satisfies `(S_0)`. -/
@[simp]
theorem satisfiesSerreS_zero : SatisfiesSerreS 0 R M := fun _ _ ↦
  (min_le_left _ _).trans (by exact_mod_cast zero_le)

/-- The zero module satisfies `(S_n)` for every `n`. -/
@[simp]
theorem satisfiesSerreS_of_subsingleton [Subsingleton M] : SatisfiesSerreS n R M := fun _ _ ↦ by
  rw [depth_eq_top_of_subsingleton]
  exact le_top

/-- Serre's condition `(S_n)` implies `(S_m)` for `m ≤ n`. -/
theorem SatisfiesSerreS.mono {m : ℕ} (h : SatisfiesSerreS n R M) (hmn : m ≤ n) :
    SatisfiesSerreS m R M := fun p _ ↦
  (min_le_min_right _ (by exact_mod_cast hmn)).trans (h p)

/-- A finite module over a Noetherian ring satisfies `(S_n)` for every `n` if and only if its
localization at every prime is Cohen–Macaulay. -/
theorem forall_satisfiesSerreS_iff_forall_isCohenMacaulay [IsNoetherianRing R]
    [Module.Finite R M] :
    (∀ n, SatisfiesSerreS n R M) ↔ ∀ (p : Ideal R) [p.IsPrime],
      IsCohenMacaulay (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := by
  refine ⟨fun h p _ ↦ ?_, fun h n p _ ↦ ?_⟩ <;>
    rcases subsingleton_or_nontrivial (LocalizedModule p.primeCompl M) with _ | _
  · exact isCohenMacaulay_of_subsingleton
  · -- The support of `M_p` has finite dimension, bounded by that of the Noetherian local `R_p`.
    obtain ⟨k, hk⟩ := exists_supportDim_eq_natCast (R := Localization.AtPrime p)
      (M := LocalizedModule p.primeCompl M)
    rw [isCohenMacaulay_iff_supportDim_le_depth, hk]
    simpa [hk] using h k p
  · rw [depth_eq_top_of_subsingleton]
    exact le_top
  · exact (min_le_right _ _).trans (h p).depth_eq.ge

/-- A finite Cohen–Macaulay module over a Noetherian local ring satisfies `(S_n)` for every `n`,
since its localizations at primes are Cohen–Macaulay (`Module.IsCohenMacaulay.localizedModule`). -/
theorem IsCohenMacaulay.satisfiesSerreS [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    [Module.Finite R M] (h : IsCohenMacaulay R M) : SatisfiesSerreS n R M :=
  forall_satisfiesSerreS_iff_forall_isCohenMacaulay.2 (fun p _ ↦ h.localizedModule p) n

/-- A finite module over a Noetherian ring satisfies `(S_1)` if and only if it has no embedded
primes: its associated primes are exactly the minimal primes of its support. Stacks,
Lemma 10.157.2 (031Q). -/
@[stacks 031Q]
theorem satisfiesSerreS_one_iff [IsNoetherianRing R] [Module.Finite R M] :
    SatisfiesSerreS 1 R M ↔ associatedPrimes R M = (annihilator R M).minimalPrimes := by
  refine ⟨fun h ↦ Set.Subset.antisymm (fun p hp ↦ ?_)
    (associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R M), fun h p _ ↦ ?_⟩
  · -- At an associated prime the depth of `M_p` is zero, so `(S_1)` forces `dim Supp M_p ≤ 0`.
    have := hp.isPrime
    have hann : annihilator R M ≤ p :=
      Submodule.annihilator_top (R := R) (M := M) ▸ hp.annihilator_le
    refine (supportDim_localizedModule_nonpos_iff hann).1 ?_
    have h1 := h p
    rw [(Ideal.FG.depth_localizedModule_eq_zero_iff (IsNoetherian.noetherian p)).2 hp,
      min_le_iff] at h1
    exact h1.resolve_left (by decide)
  · by_cases hp : p ∈ associatedPrimes R M
    · rw [h] at hp
      exact (min_le_right _ _).trans <|
        ((supportDim_localizedModule_nonpos_iff hp.1.2).2 hp).trans (by exact_mod_cast zero_le)
    · refine (min_le_left _ _).trans ?_
      exact_mod_cast (Ideal.FG.one_le_depth_localizedModule_iff (IsNoetherian.noetherian p)).2 hp

/-- For the ring itself, Serre's condition `(S_n)` compares the depth of each local ring `R_p` with
its dimension: `R` satisfies `(S_n)` exactly when `depth R_p ≥ min (n, dim R_p)` for every prime
`p` of `R`. -/
theorem satisfiesSerreS_self_iff : SatisfiesSerreS n R R ↔ ∀ (p : Ideal R) [p.IsPrime],
    min (n : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
      (depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) : WithBot ℕ∞) := by
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ ?_
  let e := LocalizedModule.equivLocalization p.primeCompl
  rw [supportDim_eq_of_equiv e, supportDim_self_eq_ringKrullDim, depth_eq_of_linearEquiv e]

/-- In a domain `R` satisfying Serre's condition `(S₂)`, any open subset of `Spec R`
containing the generic point and all primes of height one has depth at least two at every point
outside it. -/
theorem SatisfiesSerreS.two_le_depth_of_forall_height_eq_one [IsDomain R]
    (hS₂ : Module.SatisfiesSerreS 2 R R) (W : TopologicalSpace.Opens (PrimeSpectrum R))
    (hbot : (⊥ : PrimeSpectrum R) ∈ W)
    (hheight : ∀ (p : Ideal R) (hp : p.IsPrime), p.height = 1 → (⟨p, hp⟩ : PrimeSpectrum R) ∈ W) :
    ∀ p : PrimeSpectrum R, p ∉ W →
      2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal)) := by
  intro p hp
  have hp_ne_bot : p.asIdeal ≠ ⊥ := fun h ↦
    hp (PrimeSpectrum.ext (h.trans (PrimeSpectrum.asIdeal_bot).symm) ▸ hbot)
  have hp_ht_ne_zero : p.asIdeal.height ≠ 0 := by
    rwa [ne_eq, Ideal.height_eq_zero_iff_eq_bot]
  have hp_ht_ne_one : p.asIdeal.height ≠ 1 := fun h ↦ hp (hheight p.asIdeal p.isPrime h)
  have hp_ht_ge_two : 2 ≤ p.asIdeal.height := by
    rcases lt_trichotomy p.asIdeal.height 1 with h0 | h1 | h2
    · exact absurd (Order.lt_one_iff.mp h0) hp_ht_ne_zero
    · exact absurd h1 hp_ht_ne_one
    · exact Order.add_one_le_of_lt h2
  have hdim : (2 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p.asIdeal) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal]
    exact WithBot.coe_le_coe.mpr hp_ht_ge_two
  have hserre := (Module.satisfiesSerreS_self_iff.mp hS₂ p.asIdeal)
  rw [min_eq_left (by exact_mod_cast hdim), ← WithBot.coe_natCast, WithBot.coe_le_coe] at hserre
  exact_mod_cast hserre

end Module

namespace Ring

variable (n : ℕ) (R : Type u) [CommRing R]

/-- A ring `R` satisfies *Serre's condition* `(R_n)` if every prime of height at most `n` lies in
the regular locus, that is, `R_p` is a regular local ring whenever `ht p ≤ n`. Stacks,
Definition 10.157.1 (031P). -/
@[stacks 031P]
def SatisfiesSerreR : Prop :=
  ∀ p : PrimeSpectrum R, p.asIdeal.height ≤ n → p ∈ TauCeti.Excellence.regularLocus R

variable {n R}

/-- Restates `Ring.SatisfiesSerreR` in terms of the localizations at primes. -/
theorem satisfiesSerreR_iff : SatisfiesSerreR n R ↔
    ∀ (p : Ideal R) [p.IsPrime], p.height ≤ n → IsRegularLocalRing (Localization.AtPrime p) :=
  ⟨fun h p _ hp ↦ TauCeti.Excellence.mem_regularLocus.1 (h ⟨p, ‹_›⟩ hp),
    fun h p hp ↦ TauCeti.Excellence.mem_regularLocus.2 (h p.asIdeal hp)⟩

/-- Serre's condition `(R_n)` implies `(R_m)` for `m ≤ n`. -/
theorem SatisfiesSerreR.mono {m : ℕ} (h : SatisfiesSerreR n R) (hmn : m ≤ n) :
    SatisfiesSerreR m R := fun p hp ↦
  h p (hp.trans (by exact_mod_cast hmn))

/-- Serre's condition `(R_n)` passes to localizations: a prime of a localization `S` of `R` has
the same height as its contraction to `R`, and the same local ring. -/
theorem SatisfiesSerreR.localization (h : SatisfiesSerreR n R) (T : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization T S] : SatisfiesSerreR n S := by
  rw [satisfiesSerreR_iff] at h ⊢
  intro Q _ hQ
  let P := Q.comap (algebraMap R S)
  have : IsLocalization.AtPrime (Localization.AtPrime Q) P :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization T _ Q
  have := h P ((IsLocalization.height_under T Q).trans_le hQ)
  exact .of_ringEquiv (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
    (Localization.AtPrime Q)).toRingEquiv

end Ring

/-- A regular ring satisfies `(R_n)` for every `n`. -/
theorem IsRegularRing.satisfiesSerreR {R : Type u} [CommRing R] [IsRegularRing R] (n : ℕ) :
    Ring.SatisfiesSerreR n R := fun p _ ↦
  TauCeti.Excellence.regularLocus_eq_univ R ▸ Set.mem_univ p

/-- A regular ring satisfies `(S_n)` for every `n`: its local rings are regular, hence
Cohen–Macaulay, so their depth equals their dimension. -/
theorem IsRegularRing.satisfiesSerreS {R : Type u} [CommRing R] [IsRegularRing R] (n : ℕ) :
    Module.SatisfiesSerreS n R R :=
  Module.satisfiesSerreS_self_iff.2 fun _ _ ↦
    (min_le_right _ _).trans TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim.ge

/-- A ring satisfies `(R_0)` if and only if its localizations at the minimal primes are reduced:
these localizations have dimension zero, where reduced local rings are fields. -/
theorem Ring.satisfiesSerreR_zero_iff {R : Type u} [CommRing R] : Ring.SatisfiesSerreR 0 R ↔
    ∀ (p : Ideal R) [p.IsPrime], p ∈ minimalPrimes R → IsReduced (Localization.AtPrime p) := by
  refine ⟨fun h p _ hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have := Ring.satisfiesSerreR_iff.1 h p (Ideal.height_eq_zero_iff.2 hp).le
    infer_instance
  · have := h p.asIdeal (Ideal.height_eq_zero_iff.1 (by simpa using hp))
    have : Ring.KrullDimLE 0 (Localization.AtPrime p.asIdeal) := Ring.krullDimLE_iff.2 <| by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal]
      exact_mod_cast hp
    have hfield := Ring.KrullDimLE.isField_of_isReduced (R := Localization.AtPrime p.asIdeal)
    have := hfield.isDomain
    have := hfield.isPrincipalIdealRing
    exact TauCeti.Excellence.mem_regularLocus.2 inferInstance

/-- A reduced ring satisfies `(R_0)`: its localizations at minimal primes are fields. -/
theorem IsReduced.satisfiesSerreR_zero {R : Type u} [CommRing R] [IsReduced R] :
    Ring.SatisfiesSerreR 0 R :=
  Ring.satisfiesSerreR_zero_iff.2 fun _ _ _ ↦ inferInstance

namespace TauCeti

/-- A Noetherian ring is reduced if and only if it satisfies `(R_0)` and `(S_1)`: its localizations
at minimal primes are fields and it has no embedded primes. Stacks, Lemma 10.157.3 (031R). -/
@[stacks 031R]
theorem isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one {R : Type u} [CommRing R]
    [IsNoetherianRing R] :
    IsReduced R ↔ Ring.SatisfiesSerreR 0 R ∧ Module.SatisfiesSerreS 1 R R := by
  have hann : Module.annihilator R R = ⊥ := Module.annihilator_eq_bot.2 inferInstance
  rw [Module.satisfiesSerreS_one_iff, hann]
  constructor
  · intro _
    refine ⟨IsReduced.satisfiesSerreR_zero, Set.Subset.antisymm
      (fun _ hp ↦ IsAssociatedPrime.mem_minimalPrimes_of_isReduced hp) (by simpa [hann]
        using Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R R)⟩
  · -- An associated prime `P ⊇ ann x` is minimal by `(S_1)`, so `R_P` is regular by `(R_0)` and
    -- the nilpotent `x` dies in `R_P`: some `s ∉ P` kills `x`, contradicting `ann x ⊆ P`.
    rintro ⟨hR, hS⟩
    refine ⟨fun x hx ↦ by_contra fun hx0 ↦ ?_⟩
    obtain ⟨P, hP, hxP⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R x hx0
    have hPmin : P ∈ (⊥ : Ideal R).minimalPrimes := hS ▸ hP
    have := hP.isPrime
    have hreg := hR ⟨P, ‹_›⟩ (Ideal.height_eq_zero_iff.2 hPmin).le
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ x).1 <|
      TauCeti.Excellence.algebraMap_eq_zero_of_mem_regularLocus_of_isNilpotent hreg
        (Localization.AtPrime P) hx
    exact hs (hxP (Submodule.mem_colon_singleton.2 (by simpa using hsx)))

end TauCeti

/-- A Noetherian ring satisfying `(S_1)`, that is, without embedded primes, is reduced if and only
if its localizations at the minimal primes are reduced. -/
theorem Module.SatisfiesSerreS.isReduced_iff_forall_mem_minimalPrimes {R : Type u} [CommRing R]
    [IsNoetherianRing R] (h : Module.SatisfiesSerreS 1 R R) :
    IsReduced R ↔ ∀ (p : Ideal R) [p.IsPrime], p ∈ minimalPrimes R →
      IsReduced (Localization.AtPrime p) := by
  rw [TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one, and_iff_left h,
    Ring.satisfiesSerreR_zero_iff]

/-- A Noetherian domain, such as `ℤ` or a polynomial ring over a field, has no embedded primes. -/
example {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] :
    Module.SatisfiesSerreS 1 R R :=
  (TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.1 inferInstance).2

/-- A Dedekind domain is regular, so it satisfies `(R_n)` for every `n`. -/
example {R : Type u} [CommRing R] [IsDedekindDomain R] (n : ℕ) : Ring.SatisfiesSerreR n R :=
  IsRegularRing.satisfiesSerreR n
