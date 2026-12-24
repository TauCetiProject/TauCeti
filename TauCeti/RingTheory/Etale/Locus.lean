/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Smooth.Flat
public import TauCeti.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Flat.Localization
import TauCeti.RingTheory.Smooth.Fiber.Basic

/-!
# Étaleness at a prime: flatness and unramifiedness of the local ring

Let `S` be a finitely presented `R`-algebra and `q` a prime of `S`. Mathlib's
`Algebra.IsEtaleAt R q` asks that `S_q` be formally étale over `R`. This file shows that this is
exactly flatness of `S_q` over `R` together with Mathlib's `Algebra.IsUnramifiedAt R q`
(`Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt`). Only flatness at the single prime `q` is
assumed; Mathlib's `Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat` asks for flatness of all of `S`.

The forward direction spreads étaleness to some `S_f` with `f ∉ q`
(`Algebra.exists_etale_of_isEtaleAt`), which is flat, and localizes. For the reverse direction,
put `p = q ∩ R`. The local ring `S_q` is flat over `R_p`, and its closed fibre
`κ(p) ⊗[R_p] S_q` is formally unramified and essentially of finite type over the field `κ(p)`,
hence formally étale. The local criterion
`Algebra.IsSmoothAt.of_flat_of_formallySmooth_residueField_tensor` then makes `S` smooth over `R`
at `q`; with formal unramifiedness it is étale over `R` at `q`.

## Main results

* `Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt`: for `S` finitely presented over `R`, `S` is
  étale over `R` at `q` iff `S_q` is flat over `R` and `S` is unramified over `R` at `q`.
* `Algebra.IsEtaleAt.flat_localization`: the flatness half of the forward direction.
* `Algebra.IsEtaleAt.of_flat_of_isUnramifiedAt`: the reverse direction, the pointwise form of
  Mathlib's `Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat`.
* `Algebra.isEtaleAt_of_formallyEtale_away_of_notMem`: if `S_f` is formally étale over `R`, then
  `S` is étale over `R` at every prime not containing `f`.
* `Algebra.isEtaleAt_localization_iff`: after localizing the base at a submonoid `M`, `Sₘ` is
  étale over `Rₘ` at a prime `q` iff `S` is étale over `R` at `q ∩ S`, the étale counterpart
  of `Algebra.isUnramifiedAt_localization_iff`.
* `Algebra.IsEtaleAt.of_isUnramifiedAt_of_isDedekindDomain`: if `R_p` is a Dedekind domain, for
  instance a discrete valuation ring, and `S_q` is a domain but not a field, then flatness is
  automatic, so `S` is étale over `R` at `q` as soon as it is unramified there. This is the case of
  dimension one of purity of the branch locus.
* `Algebra.isEtaleAt_bot_of_formallyEtale`: a domain `S` whose fraction field is formally étale
  over `R` is étale over `R` at `⊥`; `Algebra.isEtaleAt_bot_of_isSeparable` is the case of a
  domain `R` and a separable extension of fraction fields.
* `Algebra.exists_etale_away_of_formallyEtale`: if moreover `S` is finitely presented over `R`,
  then `S[1/δ]` is étale over `R` for some nonzero `δ : S`.
* `Algebra.exists_etale_away_of_isAlgebraic`: in characteristic zero, this holds for a domain `S`
  algebraic and faithful over `R`, since the extension of fraction fields is separable.

## References

* [The Stacks Project, Lemma 10.151.8 (08WD)](https://stacks.math.columbia.edu/tag/08WD), the
  global form: étale is flat, unramified and of finite presentation.
* [The Stacks Project, Tag 00TF](https://stacks.math.columbia.edu/tag/00TF), smoothness at a prime
  from flatness and a smooth fibre.
* [The Stacks Project, Lemma 58.21.4 (0BMB)](https://stacks.math.columbia.edu/tag/0BMB), purity of
  the branch locus, whose proof starts from the case of dimension one.
* `Algebra.isEtaleAt_bot_of_formallyEtale`, `Algebra.isEtaleAt_bot_of_isSeparable`,
  `Algebra.exists_etale_away_of_formallyEtale` and `Algebra.exists_etale_away_of_isAlgebraic` are
  adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/PointClass/LinearIndependence.lean`
  (`exists_etale_away_of_isAlgebraic`), through the closed TauCetiProject/TauCeti#52226 by
  weiwensangsang.
-/

public section

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If `S` is finitely presented over `R` and étale at a prime `q`, then `S_q` is flat over
`R`. -/
theorem IsEtaleAt.flat_localization [FinitePresentation R S] (q : Ideal S) [q.IsPrime]
    [IsEtaleAt R q] : Module.Flat R (Localization.AtPrime q) := by
  obtain ⟨f, hfq, _⟩ := exists_etale_of_isEtaleAt (R := R) q
  have h : Submonoid.powers f ≤ q.primeCompl := Submonoid.powers_le.mpr hfq
  exact .of_isLocalization_of_le h (Localization.Away f) (Localization.AtPrime q)

attribute [local instance] FormallyEtale.of_formallyUnramified_of_field in
/-- If `S` is finitely presented over `R`, unramified at a prime `q`, and `S_q` is flat over `R`,
then `S` is étale over `R` at `q`. -/
theorem IsEtaleAt.of_flat_of_isUnramifiedAt [FinitePresentation R S] (q : Ideal S)
    [q.IsPrime] [Module.Flat R (Localization.AtPrime q)] [IsUnramifiedAt R q] :
    IsEtaleAt R q := by
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  -- The closed fibre of `R_p → S_q` is formally étale, so `S` is smooth over `R` at `q`.
  have : Module.Flat Rp Sq := (Module.flat_iff_of_isLocalization Rp p.primeCompl Sq).mpr ‹_›
  have : FormallyUnramified Rp Sq := .of_restrictScalars R _ _
  have : EssFiniteType Rp Sq := .of_comp R _ _
  have : IsSmoothAt R q := .of_flat_of_formallySmooth_residueField_tensor p q
  exact FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr ⟨‹_›, ‹_›⟩

/-- A finitely presented `R`-algebra `S` is étale over `R` at a prime `q` if and only if `S_q` is
flat over `R` and `S` is unramified over `R` at `q`. -/
theorem isEtaleAt_iff_flat_and_isUnramifiedAt [FinitePresentation R S] (q : Ideal S)
    [q.IsPrime] :
    IsEtaleAt R q ↔ Module.Flat R (Localization.AtPrime q) ∧ IsUnramifiedAt R q :=
  ⟨fun _ ↦ ⟨IsEtaleAt.flat_localization q, inferInstance⟩,
    fun ⟨_, _⟩ ↦ IsEtaleAt.of_flat_of_isUnramifiedAt q⟩

/-- **Purity in dimension one.** Let `S` be finitely presented over `R`, and `q` a prime of `S`
over `p` such that `R_p` is a Dedekind domain, for instance a discrete valuation ring, and `S_q`
is a domain but not a field. If `S` is unramified over `R` at `q`, then it is étale over `R` at
`q`. -/
theorem IsEtaleAt.of_isUnramifiedAt_of_isDedekindDomain [FinitePresentation R S] (q : Ideal S)
    [q.IsPrime] [IsDedekindDomain (Localization.AtPrime (q.under R))]
    [IsDomain (Localization.AtPrime q)] (hq : ¬IsField (Localization.AtPrime q))
    [IsUnramifiedAt R q] : IsEtaleAt R q := by
  let Rp := Localization.AtPrime (q.under R)
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  have : FormallyUnramified Rp (Localization.AtPrime q) := .of_restrictScalars R _ _
  have : EssFiniteType Rp (Localization.AtPrime q) := .of_comp R _ _
  -- `S_q` is torsion-free over the Dedekind domain `R_p`, hence flat over it and so over `R`.
  have := FormallyUnramified.faithfulSMul_of_not_isField (R := Rp) hq
  have : Module.Flat R (Localization.AtPrime q) := .trans R Rp _
  exact .of_flat_of_isUnramifiedAt q

/-- A domain `S` over `R` whose fraction field `L` is formally étale over `R` is étale over `R` at
the zero ideal. -/
theorem isEtaleAt_bot_of_formallyEtale (L : Type*) [IsDomain S] [Field L] [Algebra S L]
    [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L] [FormallyEtale R L] :
    IsEtaleAt R (⊥ : Ideal S) := by
  -- the local ring of `S` at `⊥` is the fraction field `L`
  have : IsLocalization (nonZeroDivisors S) (Localization (⊥ : Ideal S).primeCompl) := by
    rw [← Ideal.primeCompl_bot]; infer_instance
  exact FormallyEtale.of_equiv ((IsLocalization.algEquiv (nonZeroDivisors S) L
    (Localization (⊥ : Ideal S).primeCompl)).restrictScalars R)

/-- A domain `S` over a domain `R` whose fraction field `L` is separable over the fraction field `K`
of `R` is étale over `R` at the zero ideal. -/
theorem isEtaleAt_bot_of_isSeparable (K L : Type*) [IsDomain S] [Field K] [Field L] [Algebra R K]
    [IsFractionRing R K] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra K L] [IsScalarTower R K L] [Algebra.IsSeparable K L] : IsEtaleAt R (⊥ : Ideal S) := by
  have : FormallyEtale R K := .of_isLocalization (nonZeroDivisors R)
  have : FormallyEtale K L := .of_isSeparable K L
  have : FormallyEtale R L := .comp R K L
  exact isEtaleAt_bot_of_formallyEtale L

/-- A finitely presented domain `S` over `R` whose fraction field `L` is formally étale over `R`
has a nonzero `δ : S` with `S[1/δ]` étale over `R`. -/
theorem exists_etale_away_of_formallyEtale (L : Type*) [FinitePresentation R S] [IsDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [FormallyEtale R L] : ∃ δ : S, δ ≠ 0 ∧ Etale R (Localization.Away δ) := by
  have : IsEtaleAt R (⊥ : Ideal S) := isEtaleAt_bot_of_formallyEtale L
  obtain ⟨δ, hδ, het⟩ := exists_etale_of_isEtaleAt (R := R) (⊥ : Ideal S)
  exact ⟨δ, by simpa [Ideal.mem_bot] using hδ, het⟩

attribute [local instance] FractionRing.liftAlgebra in
/-- In characteristic zero, a domain `S` of finite presentation, algebraic and faithful over `R`,
becomes étale over `R` after inverting a nonzero `δ : S`: the extension of fraction fields is
separable. Faithfulness makes `R` a domain. -/
theorem exists_etale_away_of_isAlgebraic [CharZero R] [IsDomain S] [FaithfulSMul R S]
    [FinitePresentation R S] (h_alg : Algebra.IsAlgebraic R S) :
    ∃ δ : S, δ ≠ 0 ∧ Etale R (Localization.Away δ) := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R S).isDomain (algebraMap R S)
  have : Algebra.IsAlgebraic (FractionRing R) (FractionRing S) :=
    IsFractionRing.comap_isAlgebraic_iff.mp
      ((IsFractionRing.isAlgebraic_iff' R S (FractionRing S)).mp h_alg)
  have : FormallyEtale (FractionRing R) (FractionRing S) := .of_isSeparable _ _
  have : FormallyEtale R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  have : FormallyEtale R (FractionRing S) := .comp R (FractionRing R) _
  exact exists_etale_away_of_formallyEtale (FractionRing S)

/-- If `S_f` is formally étale over `R`, then `S` is étale over `R` at every prime not containing
`f`. -/
theorem isEtaleAt_of_formallyEtale_away_of_notMem {f : S} [FormallyEtale R (Localization.Away f)]
    (q : Ideal S) [q.IsPrime] (hq : f ∉ q) : IsEtaleAt R q :=
  mem_etaleLocus_iff.mp (basicOpen_subset_etaleLocus_iff.mpr ‹_›
    ((PrimeSpectrum.mem_basicOpen _ ⟨q, ‹_›⟩).mpr hq))

section Localization

variable {Rₘ Sₘ : Type*} [CommRing Rₘ] [CommRing Sₘ] [Algebra R Rₘ] [Algebra S Sₘ]
  [Algebra Rₘ Sₘ] [Algebra R Sₘ] [IsScalarTower R Rₘ Sₘ] [IsScalarTower R S Sₘ]

/-- Let `Sₘ` be the localization of an `R`-algebra `S` at the image of a submonoid `M` of `R`,
an algebra over the localization `Rₘ` of `R` at `M`. Then `Sₘ` is étale over `Rₘ` at a prime `q`
if and only if `S` is étale over `R` at the prime `q ∩ S`. -/
theorem isEtaleAt_localization_iff (M : Submonoid R) [IsLocalization M Rₘ]
    [IsLocalization (algebraMapSubmonoid S M) Sₘ] (q : Ideal Sₘ) [q.IsPrime] :
    IsEtaleAt Rₘ q ↔ IsEtaleAt R (q.under S) := by
  -- The local ring of `Sₘ` at `q` is the local ring of `S` at `q ∩ S`, as an `S`-algebra.
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (algebraMapSubmonoid S M) (Localization.AtPrime q) q
  let e : Localization.AtPrime (q.under S) ≃ₐ[R] Localization.AtPrime q :=
    (IsLocalization.algEquiv (q.under S).primeCompl _ _).restrictScalars R
  have : FormallyEtale R Rₘ := .of_isLocalization M
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := FormallyEtale.comp R Rₘ (Localization.AtPrime q)
    exact .of_equiv e.symm
  · have : FormallyEtale R (Localization.AtPrime q) := .of_equiv e
    exact FormallyEtale.localization_base M

end Localization

end Algebra
