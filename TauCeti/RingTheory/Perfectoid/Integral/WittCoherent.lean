/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.Topology.Algebra.Valued.NormedValued

import TauCeti.RingTheory.Coherent.ArtinRees
import TauCeti.RingTheory.Coherent.Bezout
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Integral.FiniteFontaineTheta
import TauCeti.RingTheory.Perfectoid.Integral.Reduced
import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.WittVector.Truncated.Coherent
import TauCeti.RingTheory.WittVector.Truncated.GhostLattice

/-!
# Coherence of truncated Witt vectors of integral perfectoid valuation rings

Let `A` be an integral perfectoid valuation ring, of any rank and any characteristic, for instance
the valuation ring `O_C` of a complete algebraically closed nonarchimedean field `C` with
`|p| < 1`. Then the ring `W_r(A)` of Witt vectors of finite length `r` is coherent: every finitely
generated ideal is finitely presented, so the finitely presented `W_r(A)`-modules form an abelian
category, although `W_r(A)` is usually not noetherian.

If `p = 0` in `A`, then `A` is perfect, and this is `TruncatedWittVector.isCoherentRing`.
Otherwise `p` is a nonzerodivisor of `A` and of `W_r(A)`, and the criterion
`TauCeti.IsCoherentRing.of_isArtinRees` applies to `p ∈ W_r(A)`:

* the generic fibre `W_r(A)[1/p]` is `Frac(A) ^ r`, through the ghost components
  (`TruncatedWittVector.isLocalization_away_of_algebraMap_eq_ghostComponent`), hence noetherian;
* the special fibre `W_r(A) ⧸ p` is the quotient of the tilt `A♭`, a valuation ring, by a principal
  ideal, through the finite Fontaine map `θ_r`
  (`TauCeti.Perfectoid.IsIntegralPerfectoid.isCoherentRing_truncatedWittVector_quotient_span_natCast`);
* `(p)` has the Artin–Rees property, since the bounded `p`-power torsion of finitely generated
  modules passes from `A` to `W_r(A)` (`TruncatedWittVector.hasBoundedPowTorsion_natCast`).

Bhatt–Morrow–Scholze treat the special fibre by induction on `r`, along square-zero extensions; the
presentation of `W_r(A) ⧸ p` as a quotient of `A♭` makes the induction unnecessary.

## Main results

* `TauCeti.Perfectoid.IsIntegralPerfectoid.isCoherentRing_truncatedWittVector`: `W_r(A)` is
  coherent for an integral perfectoid valuation ring `A`.
* `TauCeti.Perfectoid.isCoherentRing_truncatedWittVector_integer`: `W_r(O_C)` is coherent for a
  complete algebraically closed nonarchimedean field `C` with `|p| < 1`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), Proposition 3.24.
-/

public section

open Ideal
open scoped NormedField Valued

namespace TauCeti.Perfectoid

variable (p : ℕ) [hp : Fact p.Prime]

/-- An integral perfectoid ring in which divisibility is total is a domain if it is nonzero, since
it is reduced and `a ∣ b`, `a * b = 0` force `b ^ 2 = 0`. -/
private theorem IsIntegralPerfectoid.isDomain_of_preValuationRing (A : Type*) [CommRing A]
    [Nontrivial A] [PreValuationRing A] [IsIntegralPerfectoid p A] : IsDomain A := by
  have : IsReduced A := isReduced p
  have : NoZeroDivisors A := by
    refine ⟨fun {a b} hab ↦ ?_⟩
    rcases ValuationRing.dvd_total a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact .inr (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination c * hab))
    · exact .inl (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination c * hab))
  exact NoZeroDivisors.to_isDomain A

/-- **Coherence of the Witt vectors of an integral perfectoid valuation ring.** If `A` is an
integral perfectoid ring in which divisibility is total, that is, the zero ring or a valuation ring
of any rank, then the ring `W_r(A)` of Witt vectors of length `r` is coherent for every `r`
(Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*, Proposition 3.24). -/
theorem IsIntegralPerfectoid.isCoherentRing_truncatedWittVector (A : Type*) [CommRing A]
    [PreValuationRing A] [IsIntegralPerfectoid p A] (r : ℕ) :
    IsCoherentRing (TruncatedWittVector p r A) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · infer_instance
  have : IsDomain A := isDomain_of_preValuationRing p A
  have : ValuationRing A := {}
  by_cases h₀ : (p : A) = 0
  · have : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h₀
    have : PerfectRing A p := perfectRing
    infer_instance
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  have := isCoherentRing_truncatedWittVector_quotient_span_natCast p A r
  have : IsLocalization.Away (p : A) (FractionRing A) :=
    PreValuationRing.isLocalization_away_of_isFractionRing h₀ _
  let := (RingHom.pi fun i : Fin r ↦ (algebraMap A (FractionRing A)).comp
    (TruncatedWittVector.ghostComponent (p := p) i)).toAlgebra
  have : IsLocalization.Away (p : TruncatedWittVector p r A) (Fin r → FractionRing A) :=
    TruncatedWittVector.isLocalization_away_of_algebraMap_eq_ghostComponent _ fun _ _ ↦ rfl
  exact .of_isArtinRees (Fin r → FractionRing A)
    (TruncatedWittVector.natCast_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h₀))
    (TruncatedWittVector.hasBoundedPowTorsion_natCast
      (hasBoundedPowTorsion_of_valuationRing _)).isArtinRees

/-- **Coherence of `W_r(O_C)`.** Let `C` be a complete algebraically closed nonarchimedean field in
whose valuation ring `O_C` the prime `p` is not a unit. Then the ring `W_r(O_C)` of Witt vectors of
length `r` is coherent for every `r` (Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*,
Proposition 3.24). -/
instance isCoherentRing_truncatedWittVector_integer (C : Type*) [NontriviallyNormedField C]
    [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [Fact ¬IsUnit (p : 𝒪[C])] (r : ℕ) :
    IsCoherentRing (TruncatedWittVector p r 𝒪[C]) := by
  have : IsAbsolutelyIntegrallyClosed 𝒪[C] := .of_isIntegrallyClosed_of_isAlgClosed C
  exact IsIntegralPerfectoid.isCoherentRing_truncatedWittVector p 𝒪[C] r

end TauCeti.Perfectoid
