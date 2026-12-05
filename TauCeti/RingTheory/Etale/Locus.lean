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
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree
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
* `Algebra.IsEtaleAt.of_isUnramifiedAt_of_isDedekindDomain`: if `R_p` is a Dedekind domain, for
  instance a discrete valuation ring, and `S_q` is a domain but not a field, then flatness is
  automatic, so `S` is étale over `R` at `q` as soon as it is unramified there. This is the case of
  dimension one of purity of the branch locus.
* `Algebra.isEtaleAt_bot_of_isSeparable`, `Algebra.exists_etale_away_of_isSeparable`: a domain `A`
  over `S` with separable fraction-field extension over `Frac(S)` is étale at `⊥`, and when
  finitely presented over `S` becomes étale after inverting a nonzero element `δ : A`.

## References

* [The Stacks Project, Lemma 10.151.8 (08WD)](https://stacks.math.columbia.edu/tag/08WD), the
  global form: étale is flat, unramified and of finite presentation.
* [The Stacks Project, Tag 00TF](https://stacks.math.columbia.edu/tag/00TF), smoothness at a prime
  from flatness and a smooth fibre.
* [The Stacks Project, Lemma 58.21.4 (0BMB)](https://stacks.math.columbia.edu/tag/0BMB), purity of
  the branch locus, whose proof starts from the case of dimension one.
* `Algebra.isEtaleAt_bot_of_isSeparable` and `Algebra.exists_etale_away_of_isSeparable` are
  adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/PointClass/LinearIndependence.lean`
  (`exists_etale_away_of_isAlgebraic`).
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
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away f)
    (Localization.AtPrime q) _ _ h
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away f)
    (Localization.AtPrime q) _ _ h
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away f)
    (Localization.AtPrime q) _ _ h
  have : Module.Flat (Localization.Away f) (Localization.AtPrime q) :=
    IsLocalization.flat _ (q.primeCompl.map (algebraMap S (Localization.Away f)))
  have : IsScalarTower R (Localization.Away f) (Localization.AtPrime q) := .to₁₃₄ _ S _ _
  exact .trans R (Localization.Away f) _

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


/-- An integral domain `A` over `S` with separable fraction-field extension over `K = Frac(S)` is
étale at `⊥`. -/
theorem isEtaleAt_bot_of_isSeparable (S A K L : Type*) [CommRing S] [CommRing A] [IsDomain A]
    [Algebra S A] [Field K] [Field L] [Algebra S K] [IsFractionRing S K] [Algebra A L]
    [IsFractionRing A L] [Algebra S L] [IsScalarTower S A L] [Algebra K L] [IsScalarTower S K L]
    [Algebra.IsSeparable K L] : Algebra.IsEtaleAt S (⊥ : Ideal A) := by
  have : Algebra.FormallyEtale S K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have : Algebra.FormallyEtale S L := Algebra.FormallyEtale.comp S K L
  have : IsLocalization (nonZeroDivisors A) (Localization (⊥ : Ideal A).primeCompl) := by
    rw [← Ideal.primeCompl_bot]; infer_instance
  exact Algebra.FormallyEtale.of_equiv ((IsLocalization.algEquiv (nonZeroDivisors A) L
    (Localization (⊥ : Ideal A).primeCompl)).restrictScalars S)

/-- A finitely presented domain `A` over `S` whose fraction-field extension over `K = Frac(S)` is
separable becomes étale after inverting some nonzero element `δ : A`. -/
theorem exists_etale_away_of_isSeparable (S A K L : Type*) [CommRing S] [CommRing A] [IsDomain A]
    [Algebra S A] [Algebra.FinitePresentation S A] [Field K] [Field L] [Algebra S K]
    [IsFractionRing S K] [Algebra A L] [IsFractionRing A L] [Algebra S L] [IsScalarTower S A L]
    [Algebra K L] [IsScalarTower S K L] [Algebra.IsSeparable K L] :
    ∃ δ : A, δ ≠ 0 ∧ Algebra.Etale S (Localization.Away δ) := by
  have : Algebra.IsEtaleAt S (⊥ : Ideal A) := isEtaleAt_bot_of_isSeparable S A K L
  obtain ⟨δ, hδ, het⟩ := Algebra.exists_etale_of_isEtaleAt (R := S) (⊥ : Ideal A)
  exact ⟨δ, by simpa [Ideal.mem_bot] using hδ, het⟩

end Algebra
