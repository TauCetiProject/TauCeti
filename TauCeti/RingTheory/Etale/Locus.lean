/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Integral
import TauCeti.RingTheory.Flat.Tower
import TauCeti.RingTheory.Localization.GenericFinitePresentation
import TauCeti.RingTheory.Smooth.Locus
import TauCeti.RingTheory.Unramified.LocalRing

/-!
# Étaleness at a prime: flatness, unramifiedness, and localizations

Let `S` be an `R`-algebra. An essentially finite type, flat, formally unramified `R`-algebra is
formally étale (`Algebra.FormallyEtale.of_flat_of_formallyUnramified`), without any finite
presentation hypothesis. Applying this to `S_q` together with `Algebra.IsSmoothAt.flat_localization`
characterizes Mathlib's `Algebra.IsEtaleAt R q` for a finitely presented `R`-algebra `S` as
flatness of `S_q` over `R` together with `Algebra.IsUnramifiedAt R q`
(`Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt`). Only flatness at the single prime `q` is
assumed; Mathlib's `Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat` asks for flatness of all of `S`.

## Main results

* `Algebra.FormallyEtale.of_flat_of_formallyUnramified`: an essentially finite type, flat, formally
  unramified `R`-algebra is formally étale over `R`.
* `Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt`: for `S` finitely presented over `R`, `S` is
  étale over `R` at `q` iff `S_q` is flat over `R` and `S` is unramified over `R` at `q`.
* `Algebra.IsEtaleAt.of_isUnramifiedAt_of_valuationRing`: if `R_p` is a valuation ring of
  dimension at most one (for instance a discrete valuation ring) and `S_q` is essentially of
  finite type over `R` and a domain that is not a field, then flatness is automatic, so `S` is
  étale over `R` at `q` as soon as it is unramified there. This is the case of dimension one of
  purity of the branch locus.
* `Algebra.isEtaleAt_bot_iff_formallyEtale`: a domain `S` is étale over `R` at `⊥` iff its
  fraction ring is formally étale over `R`; `Algebra.isEtaleAt_bot_of_isSeparable` is the case of
  a separable extension of fraction fields.
* `Algebra.exists_etale_away_of_formallyEtale`: if moreover `S` is finitely presented over `R`,
  then `S[1/δ]` is étale over `R` for some nonzero `δ : S`.
* `Algebra.exists_etale_away_of_isAlgebraic`: for a domain `R` with perfect fraction field (for
  instance of characteristic zero) and a domain `S` of finite type, algebraic and faithful over
  `R`, `S[1/δ]` is étale over `R` for some nonzero `δ : S`.
* `Algebra.isEtaleAt_of_formallyEtale_away_of_notMem`: if `S_f` is formally étale over `R`, then
  `S` is étale over `R` at every prime not containing `f`.
* `Algebra.isEtaleAt_localization_iff`: for a formally étale base change `R → R'` and a
  localization `Sₘ` of `S` at a submonoid `N`, `Sₘ` is étale over `R'` at a prime `q` iff `S` is
  étale over `R` at `q ∩ S`.

## References

* [The Stacks Project, Lemma 10.151.8 (08WD)](https://stacks.math.columbia.edu/tag/08WD), the
  global form: étale is flat, unramified and of finite presentation.
* [The Stacks Project, Lemma 58.21.4 (0BMB)](https://stacks.math.columbia.edu/tag/0BMB), purity of
  the branch locus, whose proof starts from the case of dimension one.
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

/-- An essentially finite type, flat, formally unramified `R`-algebra is formally étale over `R`.
In particular, applying this to `S_q` shows that an essentially finite type `R`-algebra `S` is
étale over `R` at `q` whenever `S_q` is flat over `R` and `S` is unramified over `R` at `q`. -/
theorem FormallyEtale.of_flat_of_formallyUnramified [EssFiniteType R S] [Module.Flat R S]
    [FormallyUnramified R S] : FormallyEtale R S := by
  refine etaleLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun ⟨q, _⟩ ↦ ?_)
  let T := Localization.AtPrime q
  have : Module.Flat R T := .trans R S T
  have : FormallyUnramified R T := .comp R S T
  obtain ⟨P, Q, _, θ, hsurj⟩ :=
    FormallyUnramified.exists_standardEtale_localization_surjective (R := R) (S := T)
  algebraize [θ.toRingHom]
  have : IsScalarTower R (Localization.AtPrime Q) T := .of_algebraMap_eq' θ.comp_algebraMap.symm
  have : Module.Flat (Localization.AtPrime Q) T :=
    .of_formallyUnramified R (Localization.AtPrime Q) T
  have : IsLocalHom (algebraMap (Localization.AtPrime Q) T) := .of_surjective _ hsurj
  have : Module.FaithfullyFlat (Localization.AtPrime Q) T := .of_flat_of_isLocalHom
  have hinj : Function.Injective θ := FaithfulSMul.algebraMap_injective (Localization.AtPrime Q) T
  exact FormallyEtale.of_equiv (AlgEquiv.ofBijective θ ⟨hinj, hsurj⟩)

/-- A finitely presented `R`-algebra `S` is étale over `R` at a prime `q` if and only if `S_q` is
flat over `R` and `S` is unramified over `R` at `q`. -/
theorem isEtaleAt_iff_flat_and_isUnramifiedAt [FinitePresentation R S] (q : Ideal S)
    [q.IsPrime] :
    IsEtaleAt R q ↔ Module.Flat R (Localization.AtPrime q) ∧ IsUnramifiedAt R q :=
  ⟨fun _ ↦ ⟨IsSmoothAt.flat_localization q, inferInstance⟩,
    fun ⟨_, _⟩ ↦ FormallyEtale.of_flat_of_formallyUnramified⟩

/-- **Purity in dimension one.** Let `S` be an `R`-algebra and `q` a prime of `S` over `p` such
that `S_q` is essentially of finite type over `R`, `R_p` is a valuation ring of dimension at most
one (for instance a discrete valuation ring), and `S_q` is a domain but not a field. If `S` is
unramified over `R` at `q`, then it is étale over `R` at `q`. -/
theorem IsEtaleAt.of_isUnramifiedAt_of_valuationRing (q : Ideal S) [q.IsPrime]
    [EssFiniteType R (Localization.AtPrime q)]
    [IsDomain (Localization.AtPrime (q.under R))]
    [ValuationRing (Localization.AtPrime (q.under R))]
    [Ring.DimensionLEOne (Localization.AtPrime (q.under R))]
    [IsDomain (Localization.AtPrime q)] (hq : ¬IsField (Localization.AtPrime q))
    [IsUnramifiedAt R q] : IsEtaleAt R q := by
  let Rp := Localization.AtPrime (q.under R)
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  have : FormallyUnramified Rp (Localization.AtPrime q) := .of_restrictScalars R _ _
  have : EssFiniteType Rp (Localization.AtPrime q) := .of_comp R _ _
  -- `S_q` is torsion-free over the valuation ring `R_p`, hence flat over it and so over `R`.
  have := FormallyUnramified.faithfulSMul_of_not_isField (R := Rp) hq
  have : Module.Flat Rp (Localization.AtPrime q) :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have : Module.Flat R (Localization.AtPrime q) := .trans R Rp _
  exact FormallyEtale.of_flat_of_formallyUnramified

/-- A domain `S` over `R` is étale over `R` at the zero ideal if and only if its fraction ring `L`
is formally étale over `R`. -/
theorem isEtaleAt_bot_iff_formallyEtale (L : Type*) [IsDomain S] [CommRing L] [Algebra S L]
    [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L] :
    IsEtaleAt R (⊥ : Ideal S) ↔ FormallyEtale R L := by
  have : IsLocalization (nonZeroDivisors S) (Localization (⊥ : Ideal S).primeCompl) := by
    rw [← Ideal.primeCompl_bot]; infer_instance
  exact FormallyEtale.iff_of_equiv ((IsLocalization.algEquiv (nonZeroDivisors S)
    (Localization (⊥ : Ideal S).primeCompl) L).restrictScalars R)

/-- A domain `S` over `R` whose fraction ring `L` is separable over a fraction field `K` of `R` is
étale over `R` at the zero ideal. -/
theorem isEtaleAt_bot_of_isSeparable (K L : Type*) [IsDomain S] [Field K] [CommRing L]
    [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L] [Algebra R L]
    [IsScalarTower R S L] [Algebra K L] [IsScalarTower R K L] [Algebra.IsSeparable K L] :
    IsEtaleAt R (⊥ : Ideal S) := by
  let e : L ≃ₐ[S] FractionRing S := IsLocalization.algEquiv (nonZeroDivisors S) L (FractionRing S)
  let : Algebra K (FractionRing S) := (e.toRingHom.comp (algebraMap K L)).toAlgebra
  let eK : L ≃ₐ[K] FractionRing S := AlgEquiv.ofCommutes e.toRingEquiv fun _ ↦ rfl
  have : Algebra.IsSeparable K (FractionRing S) := _root_.AlgEquiv.Algebra.isSeparable (e := eK)
  have : FormallyEtale K (FractionRing S) := .of_isSeparable K (FractionRing S)
  have : FormallyEtale K L := .of_equiv eK.symm
  have : FormallyEtale R K := .of_isLocalization (nonZeroDivisors R)
  have : FormallyEtale R L := .comp R K L
  exact (isEtaleAt_bot_iff_formallyEtale L).mpr ‹_›

/-- A finitely presented domain `S` over `R` whose fraction ring `L` is formally étale over `R`
has a nonzero `δ : S` with `S[1/δ]` étale over `R`. -/
theorem exists_etale_away_of_formallyEtale (L : Type*) [FinitePresentation R S] [IsDomain S]
    [CommRing L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [FormallyEtale R L] : ∃ δ : S, δ ≠ 0 ∧ Etale R (Localization.Away δ) := by
  have : IsEtaleAt R (⊥ : Ideal S) := (isEtaleAt_bot_iff_formallyEtale L).mpr ‹_›
  obtain ⟨δ, hδ, het⟩ := exists_etale_of_isEtaleAt (R := R) (⊥ : Ideal S)
  exact ⟨δ, by simpa [Ideal.mem_bot] using hδ, het⟩

attribute [local instance] FractionRing.liftAlgebra in
/-- Over a domain `R` whose fraction field is perfect (for instance of characteristic zero), a
domain `S` of finite type, algebraic and faithful over `R`, becomes étale over `R` after inverting
a nonzero `δ : S`. -/
theorem exists_etale_away_of_isAlgebraic [IsDomain R] [PerfectField (FractionRing R)]
    [IsDomain S] [FaithfulSMul R S] [FiniteType R S] (h_alg : Algebra.IsAlgebraic R S) :
    ∃ δ : S, δ ≠ 0 ∧ Etale R (Localization.Away δ) := by
  obtain ⟨r, hr, _⟩ := TauCeti.exists_finitePresentation_away_of_finiteType (R := R) (S := S)
  let rS : S := algebraMap R S r
  have hrS : rS ≠ 0 := by simpa [rS] using (FaithfulSMul.algebraMap_injective R S).ne hr
  let B := Localization.Away rS
  have hle : Submonoid.powers rS ≤ nonZeroDivisors S :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hrS
  have : IsDomain B := Localization.Away.isDomain hrS
  have : FaithfulSMul S B :=
    (faithfulSMul_iff_algebraMap_injective S B).mpr (IsLocalization.injective B hle)
  have : FaithfulSMul R B := .trans R S B
  let : Algebra B (FractionRing S) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe B (FractionRing S) (Submonoid.powers rS)
      (nonZeroDivisors S) hle
  have : IsScalarTower S B (FractionRing S) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le B (FractionRing S)
      (Submonoid.powers rS) (nonZeroDivisors S) hle
  have : IsScalarTower R B (FractionRing S) := .to₁₃₄ R S B (FractionRing S)
  have : IsFractionRing B (FractionRing S) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers rS) B _
  have : Algebra.IsAlgebraic (FractionRing R) (FractionRing S) :=
    IsFractionRing.comap_isAlgebraic_iff.mp
      ((IsFractionRing.isAlgebraic_iff' R S (FractionRing S)).mp h_alg)
  have : IsEtaleAt R (⊥ : Ideal B) :=
    isEtaleAt_bot_of_isSeparable (FractionRing R) (FractionRing S)
  obtain ⟨b, hb, _⟩ := exists_etale_of_isEtaleAt (R := R) (⊥ : Ideal B)
  have hb0 : b ≠ 0 := by simpa [Ideal.mem_bot] using hb
  let a : S := (IsLocalization.Away.sec rS b).1
  have hassoc : Associated (algebraMap S B a) b := IsLocalization.Away.associated_sec_fst rS b
  have ha : a ≠ 0 :=
    (FaithfulSMul.algebraMap_eq_zero_iff S B).not.mp (hassoc.ne_zero_iff.mpr hb0)
  have : IsLocalization.Away (rS * a) (Localization.Away b) :=
    IsLocalization.Away.mul_of_associated rS a b hassoc
  let e : Localization.Away b ≃ₐ[R] Localization.Away (rS * a) :=
    (IsLocalization.algEquiv (Submonoid.powers (rS * a)) (Localization.Away b)
      (Localization.Away (rS * a))).restrictScalars R
  exact ⟨rS * a, mul_ne_zero hrS ha, Etale.of_equiv e⟩

/-- If `S_f` is formally étale over `R`, then `S` is étale over `R` at every prime not containing
`f`. -/
theorem isEtaleAt_of_formallyEtale_away_of_notMem {f : S} [FormallyEtale R (Localization.Away f)]
    (q : Ideal S) [q.IsPrime] (hq : f ∉ q) : IsEtaleAt R q :=
  mem_etaleLocus_iff.mp (basicOpen_subset_etaleLocus_iff.mpr ‹_›
    ((PrimeSpectrum.mem_basicOpen _ ⟨q, ‹_›⟩).mpr hq))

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

end Algebra
