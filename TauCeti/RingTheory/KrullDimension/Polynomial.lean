/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KrullDimension.FiniteType
public import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Height of the maximal ideals of a polynomial ring

In a polynomial ring over a Noetherian ring, a maximal ideal lying over an ideal `p` of the base
has height equal to the height of `p` plus the number of variables. The ideal `p` is prime, and it
need not be maximal. An example is the inverse image of a maximal ideal `p` under constant
coefficient. This computes the dimension of the ambient
local ring used for hypersurface singularities over a local base.

## References

* H. Matsumura, *Commutative Algebra*, §13, Theorem 19: the height formula for flat algebras.
* Mathlib, `Mathlib.RingTheory.KrullDimension.Polynomial`: `Polynomial.height_eq_height_add_one` and
  its helper `Polynomial.height_eq_height_add_one_of_isMaximal` for a maximal ideal of the base are
  the case of one variable. The statements and the two steps of the proof here follow them.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*} [CommRing R] [IsNoetherianRing R] [Finite σ]

/-- The case of `MvPolynomial.height_eq_height_add_natCard` in which `p` is maximal. -/
private theorem height_eq_height_add_natCard_of_isMaximal (p : Ideal R) [p.IsMaximal]
    (P : Ideal (MvPolynomial σ R)) [P.IsMaximal] [P.LiesOver p] :
    P.height = p.height + Nat.card σ := by
  let Q := P.map (Ideal.Quotient.mk (p.map (algebraMap R (MvPolynomial σ R))))
  have : Q.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker, Ideal.LiesOver.over (P := P) (p := p)]
      exact Ideal.map_comap_le)
  let e : MvPolynomial σ (R ⧸ p) ≃+*
      (MvPolynomial σ R ⧸ p.map (algebraMap R (MvPolynomial σ R))) :=
    (quotientEquivQuotientMvPolynomial (σ := σ) p).toRingEquiv
  have : (Q.comap (e : MvPolynomial σ (R ⧸ p) →+* _)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ e.surjective
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  have hQ : Q.height = Nat.card σ := by
    rw [← e.height_comap Q]
    exact height_eq_natCard_of_isMaximal (k := R ⧸ p) (Q.comap (e : MvPolynomial σ (R ⧸ p) →+* _))
  calc
    _ = p.height + Q.height := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P
    _ = _ := by rw [hQ]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- A maximal ideal of a polynomial ring over a Noetherian ring that lies over `p` has height the
height of `p` plus the number of polynomial variables. The ideal `p` need not be maximal. -/
theorem _root_.MvPolynomial.height_eq_height_add_natCard (p : Ideal R)
    (P : Ideal (MvPolynomial σ R)) [P.IsMaximal] [P.LiesOver p] :
    P.height = p.height + Nat.card σ := by
  have : p.IsPrime := P.over_def p ▸ Ideal.IsPrime.under R P
  -- Localize at `p`, which becomes maximal.
  let L := MvPolynomial σ (Localization.AtPrime p)
  let M : Submonoid (MvPolynomial σ R) := p.primeCompl.map C
  have : IsLocalization M L := MvPolynomial.isLocalization p.primeCompl _
  have hd : Disjoint (M : Set (MvPolynomial σ R)) P := Ideal.disjoint_primeCompl_of_liesOver P p
  let p' := p.map (algebraMap R (Localization.AtPrime p))
  let P' := P.map (algebraMap (MvPolynomial σ R) L)
  have : P'.IsMaximal := IsLocalization.isMaximal_of_isMaximal_disjoint M L P hd
  have : P'.LiesOver p' := IsLocalization.liesOver_of_isPrime_of_disjoint p.primeCompl M p hd
  rw [← IsLocalization.height_map_of_disjoint (S := L) M P hd,
    height_eq_height_add_natCard_of_isMaximal p' P',
    IsLocalization.height_map_of_disjoint p.primeCompl p disjoint_compl_left]

/-- The origin over a closed point has height the height of that point plus the number of
polynomial variables. -/
theorem _root_.Ideal.height_comap_mvPolynomial_constantCoeff (p : Ideal R) [p.IsMaximal] :
    (p.comap (constantCoeff : MvPolynomial σ R →+* R)).height = p.height + Nat.card σ := by
  have hsurj : Function.Surjective (constantCoeff : MvPolynomial σ R →+* R) :=
    fun r ↦ ⟨C r, constantCoeff_C σ r⟩
  have : (p.comap (constantCoeff : MvPolynomial σ R →+* R)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hsurj
  have : (p.comap (constantCoeff : MvPolynomial σ R →+* R)).LiesOver p :=
    ⟨by ext r; simp [Ideal.under_def]⟩
  exact MvPolynomial.height_eq_height_add_natCard p _

/-- Adjoining polynomial coordinates and localizing at the closed origin raises local
Krull dimension by the number of coordinates. -/
theorem ringKrullDim_localization_comap_mvPolynomial_constantCoeff [IsLocalRing R] :
    ringKrullDim (Localization.AtPrime ((IsLocalRing.maximalIdeal R).comap
      (constantCoeff : MvPolynomial σ R →+* R))) = ringKrullDim R + Nat.card σ := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
      ((IsLocalRing.maximalIdeal R).comap (constantCoeff : MvPolynomial σ R →+* R)),
    Ideal.height_comap_mvPolynomial_constantCoeff, WithBot.coe_add,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim, WithBot.coe_natCast]

end TauCeti
