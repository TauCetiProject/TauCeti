/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Coherent.ArtinRees
public import TauCeti.RingTheory.Ideal.BoundedPowTorsion
public import TauCeti.RingTheory.Perfectoid.FiniteFontaineTheta.Kernel
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing

import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.RingTheory.Coherent.Bezout
import TauCeti.RingTheory.Localization.Tower
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.RingTheory.WittVector.Truncated.Coherent
import TauCeti.RingTheory.WittVector.Truncated.Ghost

/-!
# Coherence of truncated Witt vectors of perfectoid rings

Let `R` be an integral perfectoid ring in which `p` is a nonzerodivisor. If `R` and its tilt `R♭`
are coherent rings and `p` has bounded power torsion in `R`, then `W_r(R)` is a coherent ring for
every finite length `r`
(`TauCeti.Perfectoid.IsIntegralPerfectoid.isCoherentRing_truncatedWittVector`).
In particular, for a valuation ring `V` that is integral perfectoid, such as the ring of integers
`O_C` of a complete algebraically closed extension `C` of `ℚ_p`, every `W_r(V)` is coherent
(`TruncatedWittVector.isCoherentRing_of_valuationRing`). This is the mixed-characteristic half of
Bhatt–Morrow–Scholze, Proposition 3.24; the half for `W_r(O_C♭)` is
`TruncatedWittVector.isCoherentRing`.

The proof is Bhatt–Morrow–Scholze's, by the criterion `TauCeti.IsCoherentRing.of_isArtinRees`
(their Lemma 3.27) for the nonzerodivisor `p` of `W_r(R)`, which needs three inputs.

* *The quotient by `p`.* The finite Fontaine map `θ_r` presents `W_r(R)` as `A_inf(R) ⧸ (ξ_r)`,
  where `ξ_r` is the product of the first `r` inverse Frobenius translates of a generator `ξ` of
  `ker θ`. So `W_r(R) ⧸ (p)` is `A_inf(R) ⧸ (p, ξ_r)`, that is `R♭ ⧸ (ξ_r)`, which is coherent as a
  quotient of the coherent ring `R♭` by a principal ideal
  (`IsIntegralPerfectoid.isCoherentRing_truncatedWittVector_quotient_span_natCast`).
* *The localization at `p`.* The ghost map `W_r(R) → R ^ r` is injective, because `p` is a
  nonzerodivisor of `R`, and its cokernel is killed by `p ^ (r - 1)`
  (`TruncatedWittVector.exists_ghostMap_eq_pow_smul`). So inverting `p` identifies `W_r(R)[1/p]`
  with a localization of the coherent ring `R ^ r`
  (`IsLocalization.iff_of_isLocalization_algebraMapSubmonoid`).
* *The Artin–Rees property of `(p)`.* Bounded power torsion of `p` passes from `R` to `R ^ r` and
  then, along the ghost map, to `W_r(R)` (`TauCeti.hasBoundedPowTorsion_algebraMap_iff`, the form
  of their Lemma 3.28 used here), and it implies the Artin–Rees property.

## Main results

* `IsIntegralPerfectoid.isCoherentRing_truncatedWittVector_quotient_span_natCast`: for an
  integral perfectoid ring `R` with coherent tilt, `W_r(R) ⧸ (p)` is a coherent ring.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.isCoherentRing_truncatedWittVector`: for an integral
  perfectoid ring `R` that is coherent with coherent tilt, in which `p` is a nonzerodivisor with
  bounded power torsion, `W_r(R)` is a coherent ring.
* `TruncatedWittVector.isCoherentRing_of_valuationRing`: for an integral perfectoid valuation
  ring `V`, such as `O_C`, every `W_r(V)` is a coherent ring.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), Lemmas 3.12, 3.27 and 3.28 and Proposition 3.24.
-/

public section

open Ideal _root_.WittVector TauCeti.WittVector
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsIntegralPerfectoid p R]

local notation "R♭" => PreTilt R p
local notation "𝕎" => _root_.WittVector p
local notation "φ" => _root_.WittVector.frobeniusEquiv p R♭

/-- **The reduction modulo `p` of `W_r(R)` is coherent.** For an integral perfectoid ring `R` whose
tilt `R♭` is a coherent ring, `W_r(R) ⧸ (p)` is a coherent ring for every `r`: the map `θ_r`
identifies it with `A_inf(R) ⧸ (p, ξ_r)`, which is the quotient of `R♭` by a principal ideal. -/
theorem isCoherentRing_truncatedWittVector_quotient_span_natCast [IsCoherentRing R♭] (r : ℕ) :
    IsCoherentRing (TruncatedWittVector p r R ⧸ span {(p : TruncatedWittVector p r R)}) := by
  obtain ⟨ξ, hker⟩ := (isPrincipal_ker_fontaineTheta (p := p) (A := R)).principal
  set a := ∏ j ∈ Finset.range r, (φ).symm^[j] ξ
  -- `(A_inf(R) ⧸ (ξ_r)) ⧸ (p) ≃ R♭ ⧸ (ξ_r mod p)` is coherent as a quotient of `R♭` by a
  -- principal ideal; transport it along `θ_r : A_inf(R) ⧸ (ξ_r) ≃ W_r(R)`.
  have h : IsCoherentRing (R♭ ⧸ (span {a}).map (WittVector.constantCoeff (p := p))) :=
    IsCoherentRing.quotient (Ideal.FG.map (Submodule.fg_span_singleton a) _)
  have h' := (RingEquiv.isCoherentRing_iff (wittVectorQuotientPEquiv (span {a}))).mpr h
  refine (RingEquiv.isCoherentRing_iff (Ideal.quotientEquiv _ _
    (quotientSpanProdFrobeniusSymmEquiv hker r) ?_)).mp h'
  rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe, map_natCast]

/-- **Coherence of truncated Witt vectors of a perfectoid ring**
(Bhatt–Morrow–Scholze, Proposition 3.24). Let `R` be an integral perfectoid ring in which `p` is a
nonzerodivisor with bounded power torsion. If `R` and its tilt `R♭` are coherent rings, then
`W_r(R)` is a coherent ring for every `r`. -/
theorem isCoherentRing_truncatedWittVector (hp : (p : R) ∈ R⁰) (hb : HasBoundedPowTorsion (p : R))
    [IsCoherentRing R] [IsCoherentRing R♭] (r : ℕ) :
    IsCoherentRing (TruncatedWittVector p r R) := by
  -- View `R ^ r` as a `W_r(R)`-algebra along the ghost map, a bounded isogeny for `p`.
  let : Algebra (TruncatedWittVector p r R) (Fin r → R) :=
    TruncatedWittVector.ghostMap.toAlgebra
  have hinj : Function.Injective (algebraMap (TruncatedWittVector p r R) (Fin r → R)) :=
    TruncatedWittVector.ghostMap_injective hp
  have hc (s : Fin r → R) : (p : TruncatedWittVector p r R) ^ (r - 1) • s ∈
      Set.range (algebraMap (TruncatedWittVector p r R) (Fin r → R)) := by
    obtain ⟨x, hx⟩ := TruncatedWittVector.exists_ghostMap_eq_pow_smul (p := p) s
    refine ⟨x, ?_⟩
    rw [Algebra.smul_def, map_pow, map_natCast, ← Nat.cast_pow, ← nsmul_eq_mul]
    exact hx
  have hpS : algebraMap (TruncatedWittVector p r R) (Fin r → R) p = algebraMap R (Fin r → R) p := by
    rw [map_natCast, map_natCast]
  -- `p` is a nonzerodivisor with bounded power torsion in `W_r(R)`, as it is in `R ^ r`.
  have hpW : (p : TruncatedWittVector p r R) ∈ (TruncatedWittVector p r R)⁰ := by
    refine mem_nonZeroDivisors_of_injective (f := algebraMap _ (Fin r → R)) hinj ?_
    rw [hpS]
    refine Pi.mem_nonZeroDivisors_iff.mpr fun _ ↦ ?_
    simpa using hp
  have hbW : HasBoundedPowTorsion (p : TruncatedWittVector p r R) :=
    (hasBoundedPowTorsion_algebraMap_iff hinj hc).mp (hpS ▸ hb.algebraMap_of_finite)
  have : IsCoherentRing (Fin r → R) := .of_finitePresentation R (Fin r → R)
  have : IsLocalization (Algebra.algebraMapSubmonoid (Fin r → R)
      (.powers (p : TruncatedWittVector p r R)))
      (Localization.Away (algebraMap (TruncatedWittVector p r R) (Fin r → R) p)) := by
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  have : IsLocalization.Away (p : TruncatedWittVector p r R)
      (Localization.Away (algebraMap (TruncatedWittVector p r R) (Fin r → R) p)) :=
    (IsLocalization.iff_of_isLocalization_algebraMapSubmonoid (B := Fin r → R) _).mpr
      ⟨fun s ↦ have ⟨x, hx⟩ := hc s; ⟨_, ⟨r - 1, rfl⟩, x, by rw [← Algebra.smul_def, hx]⟩,
        fun _ _ h ↦ ⟨1, one_mem _, by rw [hinj h]⟩⟩
  have := isCoherentRing_truncatedWittVector_quotient_span_natCast (R := R) (p := p) r
  exact IsCoherentRing.of_isArtinRees
    (Localization.Away (algebraMap (TruncatedWittVector p r R) (Fin r → R) p)) hpW hbW.isArtinRees

end TauCeti.Perfectoid.IsIntegralPerfectoid

namespace TruncatedWittVector

open TauCeti TauCeti.Perfectoid

/-- **Truncated Witt vectors of a perfectoid valuation ring are coherent**
(Bhatt–Morrow–Scholze, Proposition 3.24). If a valuation ring `V` is integral perfectoid, as is the
ring of integers `O_C` of a complete algebraically closed extension `C` of `ℚ_p`, then `W_r(V)` is
a coherent ring for every `r`, although `V` need not be noetherian. If `p = 0` in `V`, then `V` is
perfect and this is `TruncatedWittVector.isCoherentRing`. -/
instance isCoherentRing_of_valuationRing {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V]
    [IsDomain V] [ValuationRing V] [IsIntegralPerfectoid p V] (r : ℕ) :
    IsCoherentRing (TruncatedWittVector p r V) := by
  by_cases hp0 : (p : V) = 0
  · have : CharP V p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp0
    have : PerfectRing V p := IsIntegralPerfectoid.perfectRing
    infer_instance
  · have : Fact ¬IsUnit (p : V) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
    exact IsIntegralPerfectoid.isCoherentRing_truncatedWittVector
      (mem_nonZeroDivisors_of_ne_zero hp0) (hasBoundedPowTorsion_of_valuationRing _) r

end TruncatedWittVector
