/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.CoefficientChange
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Torsion

/-!
# The parity torsion under a change of coefficients

Let `D` be an index-graded matrix of Novikov series on the deck group `H`, for an even index
character `ψ : H →+ ℤ` and a deck transformation `g` whose index divides every index, with
`D * D = 0`. Its finite based parity complex lives over the Novikov series `Nov(R, K, N|K)` on the
kernel `K = ker ψ` (`TauCeti.NovikovSeries.parityComplex`), and its parity torsion in a reduced
Artinian algebra `Q` over that ring (`TauCeti.NovikovSeries.parityComplexTorsion`). The
Floer–Novikov complex is built with integer coefficients, while the zeta function that corrects
its torsion has rational coefficients, so the two have to be compared after changing the
coefficients from `ℤ` to `ℚ`. This file does so for an arbitrary ring homomorphism
`ρ : R →+* S`, applied to every coefficient by `P_ρ = mapRingHom ρ (AddMonoidHom.id _) _`.

The parity torsion is natural in ring homomorphisms of the Novikov rings on `ker ψ` that carry one
parity matrix entrywise to another
(`TauCeti.NovikovSeries.map_parityComplexTorsion_of_parityMatrix_eq`): a compatible map of reduced
Artinian algebras sends the one parity torsion to the other, since the two parity complexes have the
same bases of generators.

Changing the coefficients commutes with moving a series to degree `0` and restricting it to `ker ψ`
(`TauCeti.NovikovSeries.shiftToKer_map`), hence with the parity matrix
(`TauCeti.NovikovSeries.parityMatrix_map_mapRingHom`, both in
`TauCeti.RingTheory.NovikovSeries.ParityComplex.Basic`): the parity matrix of `P_ρ D` is `P_ρ`
applied to the parity matrix of `D`. So the parity complex of `P_ρ D` has, in the same bases of
generators, the differentials of the parity complex of `D` with `ρ` applied to their entries. If
a ring homomorphism `φ : Q →+* Q'` into a reduced Artinian algebra over `Nov(S, K, N|K)` is
compatible with `P_ρ`, it therefore sends the parity torsion of `D` to that of `P_ρ D`
(`TauCeti.NovikovSeries.map_parityComplexTorsion_map_mapRingHom`), and their classes modulo signed
deck monomials correspondingly
(`TauCeti.NovikovSeries.map_parityComplexTorsionClass_map_mapRingHom`).

For `ρ` injective into a domain and `H` finitely generated, such as the inclusion `ℤ →+* ℚ`, take
for `Q` and `Q'` the total rings of fractions of `Nov(R, K, N|K)` and `Nov(S, K, N|K)` and for `φ`
the map induced by `P_ρ`, which is injective (`TauCeti.NovikovSeries.map_mapRingHom_injective`).
Then the integral parity torsion is zero, or a unit, exactly when the rational one is
(`TauCeti.NovikovSeries.parityComplexTorsion_map_mapRingHom_eq_zero_iff`,
`TauCeti.NovikovSeries.isUnit_parityComplexTorsion_map_mapRingHom_iff`). Component by component,
the rational parity torsion lies in a prime of the rational total ring of fractions exactly when
the integral one lies in its preimage
(`TauCeti.NovikovSeries.parityComplexTorsion_map_mapRingHom_mem_iff`); in a reduced Artinian ring
lying in the prime of a field component means vanishing in that component. When `S` is moreover a
Noetherian localization of `R`, as `ℚ` is of `ℤ`, these preimages are a bijection between the
field components (`TauCeti.NovikovSeries.comap_map_mapRingHom_bijective_of_isLocalization`), so
the zero components of the integral and of the rational parity torsion correspond one to one, and
the parity torsion may be read in the whole rational total quotient, with its mixed zero and
nonzero components.

## Main results

* `TauCeti.NovikovSeries.map_parityComplexTorsion_of_parityMatrix_eq`: naturality of the parity
  torsion in ring homomorphisms carrying one parity matrix to another.
* `TauCeti.NovikovSeries.map_parityComplexTorsion_map_mapRingHom`,
  `TauCeti.NovikovSeries.map_parityComplexTorsionClass_map_mapRingHom`: a map of reduced Artinian
  algebras compatible with changing coefficients sends the parity torsion, and its class, to those
  of the matrix with changed coefficients.
* `TauCeti.NovikovSeries.parityComplexTorsion_map_mapRingHom_eq_zero_iff`,
  `TauCeti.NovikovSeries.isUnit_parityComplexTorsion_map_mapRingHom_iff`,
  `TauCeti.NovikovSeries.parityComplexTorsion_map_mapRingHom_mem_iff`: in the total rings of
  fractions, for an injective change of coefficients into a domain, the parity torsion with changed
  coefficients vanishes, is a unit, or lies in a prime exactly when the original one does, or lies
  in its preimage.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2 and Appendix A.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2.
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

open Matrix HomologicalComplex

variable {R S H : Type*} [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ)

section Naturality

universe v

variable [CommRing R] [CommRing S] {N' : H →+ ℝ} {ι : Type v} [Fintype ι] {g : H}
  {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)} (hg : ∀ h, ψ g ∣ ψ h)
  (hψ : ∀ h, Even (ψ h)) (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k))
  (hDD : D * D = 0) {D' : Matrix ι ι (NovikovSeries S H N')}
  {hD' : ∀ i k, D' i k ∈ gradeBy S N' ψ (deg i + 1 - deg k)} {hDD' : D' * D' = 0}
  {Q Q' : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q] [CommRing Q'] [IsArtinianRing Q']
  [IsReduced Q'] [Algebra (NovikovSeries S ψ.ker (N'.comp ψ.ker.subtype)) Q']

/-- **Naturality of the parity torsion.** Let `Θ : Nov(R, K, N|K) →+* Nov(S, K, N'|K)` be a ring
homomorphism carrying the parity matrix of `D` entrywise to the parity matrix of `D'`, for the same
generators and degrees. Then a ring homomorphism `φ : Q →+* Q'` between reduced Artinian algebras
over the two rings, compatible with `Θ`, sends the parity torsion of `D` to the parity torsion of
`D'`. -/
theorem map_parityComplexTorsion_of_parityMatrix_eq
    (Θ : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype) →+*
      NovikovSeries S ψ.ker (N'.comp ψ.ker.subtype))
    (hΘ : parityMatrix ψ g deg D' = (parityMatrix ψ g deg D).map Θ) (φ : Q →+* Q')
    (hφ : φ.comp (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) =
      (algebraMap (NovikovSeries S ψ.ker (N'.comp ψ.ker.subtype)) Q').comp Θ) :
    φ (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) =
      parityComplexTorsion ψ g deg D' hg hψ hD' hDD' Q' := by
  rw [parityComplexTorsion_def, parityComplexTorsion_def, map_componentwiseParityTorsion, hφ]
  -- In the same bases of generators, the differentials of the parity complex of `D'` are those of
  -- the parity complex of `D` with `Θ` applied to their entries.
  refine (componentwiseParityTorsion_eq_of_toMatrix_eq _ (fun a b ↦ ?_) _).symm
  refine Matrix.ext fun r s ↦ ?_
  rw [toMatrix_gradedMatrixComplex_d_reindex_apply (fun a ↦ Fintype.equivFin _), map_apply,
    toMatrix_gradedMatrixComplex_d_reindex_apply (fun a ↦ Fintype.equivFin _), hΘ, map_apply]

end Naturality

section ParityComplex

universe v

variable [CommRing R] [CommRing S] (ρ : R →+* S) {ι : Type v} [Fintype ι] {g : H}
  {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)} (hg : ∀ h, ψ g ∣ ψ h)
  (hψ : ∀ h, Even (ψ h)) (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k))
  (hDD : D * D = 0)
  {hD' : ∀ i k, D.map (mapRingHom ρ (AddMonoidHom.id H) exists_period_rescale_id) i k ∈
    gradeBy S N ψ (deg i + 1 - deg k)}
  {hDD' : D.map (mapRingHom ρ (AddMonoidHom.id H) exists_period_rescale_id) *
    D.map (mapRingHom ρ (AddMonoidHom.id H) exists_period_rescale_id) = 0}
  {Q Q' : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q] [CommRing Q'] [IsArtinianRing Q']
  [IsReduced Q'] [Algebra (NovikovSeries S ψ.ker (N.comp ψ.ker.subtype)) Q']

/-- **The parity torsion under a change of coefficients.** A ring homomorphism `φ : Q →+* Q'`
between reduced Artinian algebras over `Nov(R, K, N|K)` and `Nov(S, K, N|K)`, compatible with
applying `ρ` to the coefficients, sends the parity torsion of `D` to the parity torsion of `D` with
`ρ` applied to its coefficients. -/
theorem map_parityComplexTorsion_map_mapRingHom (φ : Q →+* Q')
    (hφ : φ.comp (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) =
      (algebraMap (NovikovSeries S ψ.ker (N.comp ψ.ker.subtype)) Q').comp
        (mapRingHom ρ (AddMonoidHom.id ψ.ker) exists_period_rescale_id)) :
    φ (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) =
      parityComplexTorsion ψ g deg (D.map (mapRingHom ρ (AddMonoidHom.id H)
        exists_period_rescale_id)) hg hψ hD' hDD' Q' :=
  map_parityComplexTorsion_of_parityMatrix_eq ψ hg hψ hD hDD _
    (parityMatrix_map_mapRingHom ψ g deg D ρ) φ hφ

/-- **The parity torsion class under a change of coefficients.** A ring homomorphism
`φ : Q →+* Q'` between reduced Artinian algebras over `Nov(R, K, N|K)` and `Nov(S, K, N|K)`,
compatible with applying `ρ` to the coefficients, sends the parity torsion class of `D` to the
parity torsion class of `D` with `ρ` applied to its coefficients. -/
theorem map_parityComplexTorsionClass_map_mapRingHom (φ : Q →+* Q')
    (hφ : φ.comp (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) =
      (algebraMap (NovikovSeries S ψ.ker (N.comp ψ.ker.subtype)) Q').comp
        (mapRingHom ρ (AddMonoidHom.id ψ.ker) exists_period_rescale_id)) :
    TauCeti.TorsionClass.map φ (units_map_deckUnitsHom_of_comp_mapRingHom hφ)
        (parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q) =
      parityComplexTorsionClass ψ g deg (D.map (mapRingHom ρ (AddMonoidHom.id H)
        exists_period_rescale_id)) hg hψ hD' hDD' Q' := by
  rw [parityComplexTorsionClass_def, parityComplexTorsionClass_def, TauCeti.TorsionClass.map_mk,
    map_parityComplexTorsion_map_mapRingHom ψ ρ hg hψ hD hDD φ hφ]

section FractionRing

/-! ### The total rings of fractions -/

variable [IsDomain S] [AddGroup.FG H] {ρ} (hρ : Function.Injective ρ)
  [IsFractionRing (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]
  [IsFractionRing (NovikovSeries S ψ.ker (N.comp ψ.ker.subtype)) Q']

/-- **From integral to rational parity torsion.** For an injective change of coefficients `ρ` into
a domain, such as `ℤ →+* ℚ`, the map of total rings of fractions induced by changing coefficients
sends the parity torsion of `D` to the parity torsion of `D` with `ρ` applied to its
coefficients. -/
theorem map_mapRingHom_parityComplexTorsion :
    (IsLocalization.map Q' (mapRingHom (N := N.comp ψ.ker.subtype) (N' := N.comp ψ.ker.subtype) ρ
        (AddMonoidHom.id ψ.ker) exists_period_rescale_id)
        (nonZeroDivisors_le_comap_mapRingHom hρ) : Q →+* Q')
        (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) =
      parityComplexTorsion ψ g deg (D.map (mapRingHom ρ (AddMonoidHom.id H)
        exists_period_rescale_id)) hg hψ hD' hDD' Q' :=
  map_parityComplexTorsion_map_mapRingHom ψ ρ hg hψ hD hDD _ (IsLocalization.map_comp _)

include hρ in
/-- For an injective change of coefficients `ρ` into a domain, such as `ℤ →+* ℚ`, the parity
torsion with changed coefficients, in the total ring of fractions, vanishes exactly when the
original parity torsion does. -/
theorem parityComplexTorsion_map_mapRingHom_eq_zero_iff :
    parityComplexTorsion ψ g deg (D.map (mapRingHom ρ (AddMonoidHom.id H)
        exists_period_rescale_id)) hg hψ hD' hDD' Q' = 0 ↔
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q = 0 := by
  rw [← map_mapRingHom_parityComplexTorsion ψ hg hψ hD hDD hρ (Q := Q),
    map_eq_zero_iff _ (map_mapRingHom_injective Q Q' hρ)]

include hρ in
/-- For an injective change of coefficients `ρ` into a domain, such as `ℤ →+* ℚ`, the parity
torsion with changed coefficients, in the total ring of fractions, is a unit exactly when the
original parity torsion is: the complex with changed coefficients is acyclic in every field
component exactly when the original one is. -/
theorem isUnit_parityComplexTorsion_map_mapRingHom_iff :
    IsUnit (parityComplexTorsion ψ g deg (D.map (mapRingHom ρ (AddMonoidHom.id H)
        exists_period_rescale_id)) hg hψ hD' hDD' Q') ↔
      IsUnit (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) := by
  rw [← map_mapRingHom_parityComplexTorsion ψ hg hψ hD hDD hρ (Q := Q)]
  exact isUnit_map_mapRingHom_iff Q Q' hρ

/-- **Component compatibility.** For an injective change of coefficients `ρ` into a domain, such
as `ℤ →+* ℚ`, the parity torsion with changed coefficients lies in a prime `m'` of the total ring
of fractions of `Nov(S, K, N|K)` exactly when the original parity torsion lies in the preimage of
`m'`. Both rings being reduced and Artinian, this says that the component of the one torsion in the
field of `m'` vanishes exactly when the component of the other in the field of its preimage
does. -/
theorem parityComplexTorsion_map_mapRingHom_mem_iff (m' : PrimeSpectrum Q') :
    parityComplexTorsion ψ g deg (D.map (mapRingHom ρ (AddMonoidHom.id H)
        exists_period_rescale_id)) hg hψ hD' hDD' Q' ∈ m'.asIdeal ↔
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q ∈
        (PrimeSpectrum.comap (IsLocalization.map Q' (mapRingHom (N := N.comp ψ.ker.subtype)
          (N' := N.comp ψ.ker.subtype) ρ (AddMonoidHom.id ψ.ker) exists_period_rescale_id)
          (nonZeroDivisors_le_comap_mapRingHom hρ) : Q →+* Q') m').asIdeal := by
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    map_mapRingHom_parityComplexTorsion ψ hg hψ hD hDD hρ]

end FractionRing

end ParityComplex

end TauCeti.NovikovSeries
