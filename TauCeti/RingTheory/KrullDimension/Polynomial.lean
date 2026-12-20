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
# Height of the origin over a closed point

In a polynomial ring over a Noetherian ring, a maximal ideal lying over a maximal ideal `p`
of the base, such as the inverse image of `p` under constant coefficient, has height equal to
the height of `p` plus the number of variables. This computes the dimension of the ambient
local ring used for hypersurface singularities over a local base.

## References

* H. Matsumura, *Commutative Algebra*, §13, Theorem 19: the height formula for flat algebras.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*} [CommRing R] [IsNoetherianRing R] [Finite σ]

/-- A maximal ideal of a polynomial ring lying over a maximal ideal `p` has height the height
of `p` plus the number of polynomial variables. -/
theorem _root_.MvPolynomial.height_eq_height_add_natCard (p : Ideal R) [p.IsMaximal]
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

/-- Let `R` be Noetherian. A maximal ideal of `R[X_i]` has height the height of its contraction to
`R` plus the number of variables. The contraction is prime, and it need not be maximal. -/
theorem _root_.MvPolynomial.height_eq_height_under_add_natCard (Q : Ideal (MvPolynomial σ R))
    [Q.IsMaximal] : Q.height = (Q.under R).height + Nat.card σ := by
  -- Localize at the contraction `p`, which becomes maximal.
  let p := Q.under R
  have : p.IsPrime := Ideal.IsPrime.under R Q
  let L := MvPolynomial σ (Localization.AtPrime p)
  let : Algebra (MvPolynomial σ R) L := MvPolynomial.algebraMvPolynomial
  have : IsScalarTower R (MvPolynomial σ R) L := .of_algebraMap_eq fun r ↦ by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_def,
      MvPolynomial.map_C, MvPolynomial.algebraMap_apply]
  let M : Submonoid (MvPolynomial σ R) := p.primeCompl.map C
  have : IsLocalization M L := MvPolynomial.isLocalization p.primeCompl _
  have hd : Disjoint (M : Set (MvPolynomial σ R)) Q := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨b, hb, rfl⟩ h
    exact hb h
  let Q' := Q.map (algebraMap _ L)
  have : Q'.IsMaximal := IsLocalization.isMaximal_of_isMaximal_disjoint M L Q hd
  have hQ : Q'.under (MvPolynomial σ R) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint M L inferInstance hd
  have hp : Q'.under (Localization.AtPrime p) =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
    rw [← IsLocalization.map_under p.primeCompl _ (Q'.under (Localization.AtPrime p)),
      Ideal.under_under, ← Ideal.under_under (B := MvPolynomial σ R) Q', hQ,
      Localization.AtPrime.map_eq_maximalIdeal]
  have : Q'.LiesOver (IsLocalRing.maximalIdeal (Localization.AtPrime p)) := ⟨hp.symm⟩
  rw [← IsLocalization.height_map_of_disjoint (S := L) M Q hd,
    MvPolynomial.height_eq_height_add_natCard
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)) Q',
    ← Localization.AtPrime.map_eq_maximalIdeal, IsLocalization.height_map_of_disjoint p.primeCompl p
      (Set.disjoint_left.mpr fun _ h h' ↦ h h')]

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
