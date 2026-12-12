/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Inclusion
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.SignRefined
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.RingTheory.KrullDimension.Zero

/-!
# The parity torsions in different Novikov completions

Let `ψ : H →+ ℤ` be an even index character and `D` an index-graded matrix with `D * D = 0`, whose
entries are Novikov series for a period map `N`. Its parity torsion
(`TauCeti.NovikovSeries.parityComplexTorsion`) lives in an algebra over the Novikov series on the
kernel `K = ker ψ`. For a second period map `N'` such that every exponent of positive `N`-period
has positive `N'`-period, the entries of `D` are also Novikov series for `N'`
(`TauCeti.NovikovSeries.inclusion`), and this file compares the two parity torsions.

The inclusion keeps the coefficients, so it commutes with moving a series to degree `0` and
restricting it to `K` (`TauCeti.NovikovSeries.shiftToKer_inclusion`), hence with the parity matrix
(`TauCeti.NovikovSeries.parityMatrix_map_inclusion`). By the naturality of the parity torsion, a map
of reduced Artinian algebras compatible with the inclusion sends the parity torsion for `N` to the
parity torsion for `N'` (`TauCeti.NovikovSeries.map_parityComplexTorsion_map_inclusion`), and the
same holds for the classes modulo signed deck monomials
(`TauCeti.NovikovSeries.map_parityComplexTorsionClass_map_inclusion`).

The main case is `N = 0`. Then the entries of `D` are finitely supported, so `D` is a matrix over
the group ring `R[H] ≅ Nov(R, H, 0)` (`TauCeti.NovikovSeries.addMonoidAlgebraRingEquiv`), as
when every entry of a Floer–Novikov differential counts finitely many trajectories. Its parity
torsion for `N = 0` is a group-ring value, in the total ring of fractions
of `R[K]`, and the parity torsion of the same matrix in the completion along any nonzero period map
`N'` is its image (`TauCeti.NovikovSeries.map_inclusion_parityComplexTorsion`). Two nonzero period
maps that are not positive multiples of each other give different completions of the group ring
(`TauCeti.NovikovSeries.range_coeff_eq_range_coeff_iff`): the two completed parity torsions are
then comparable through the common group-ring value, and not by identifying the completions. For a
finitely generated `H` and coefficients `R` without zero divisors, the map of total rings of
fractions induced by the inclusion is injective, so the completed parity torsion vanishes, is a
unit, or lies in a prime exactly when the group-ring value does, or lies in its preimage
(`TauCeti.NovikovSeries.parityComplexTorsion_map_inclusion_eq_zero_iff`,
`TauCeti.NovikovSeries.isUnit_parityComplexTorsion_map_inclusion_iff`,
`TauCeti.NovikovSeries.parityComplexTorsion_map_inclusion_mem_iff`). In particular the parity
complex is acyclic over every field component of one completion exactly when it is so over every
field component of the group ring's total ring of fractions. Nor does the inclusion identify more
torsion classes modulo signed deck monomials: two matrices have the same completed parity torsion
class exactly when they have the same group-ring class
(`TauCeti.NovikovSeries.parityComplexTorsionClass_map_inclusion_eq_iff`).

All of this holds for the sign-refined parity torsion
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsion`), the componentwise signed refinement whose
product with the zeta function is unchanged at the death and birth of a pair, through its naturality
(`TauCeti.NovikovSeries.map_signRefinedParityComplexTorsion_of_parityMatrix_eq`): its value and its
class in a larger completion are the images of those in the smaller one
(`TauCeti.NovikovSeries.map_signRefinedParityComplexTorsion_map_inclusion`,
`TauCeti.NovikovSeries.map_signRefinedParityComplexTorsionClass_map_inclusion`,
`TauCeti.NovikovSeries.map_inclusion_signRefinedParityComplexTorsion`), with the same vanishing,
unit, component and class comparisons.

## Main results

* `TauCeti.NovikovSeries.shiftToKer_inclusion`, `TauCeti.NovikovSeries.parityMatrix_map_inclusion`:
  the inclusion commutes with `shiftToKer` and with the parity matrix.
* `TauCeti.NovikovSeries.map_parityComplexTorsion_map_inclusion`,
  `TauCeti.NovikovSeries.map_parityComplexTorsionClass_map_inclusion`: a map of reduced Artinian
  algebras compatible with the inclusion sends the parity torsion, and its class, for `N` to those
  for `N'`.
* `TauCeti.NovikovSeries.map_inclusion_parityComplexTorsion`: in the total rings of fractions, the
  parity torsion for `N'` is the image of the parity torsion for `N`, for instance of the group-ring
  value for `N = 0`.
* `TauCeti.NovikovSeries.parityComplexTorsion_map_inclusion_eq_zero_iff`,
  `TauCeti.NovikovSeries.isUnit_parityComplexTorsion_map_inclusion_iff`,
  `TauCeti.NovikovSeries.parityComplexTorsion_map_inclusion_mem_iff`: the parity torsion for `N'`
  vanishes, is a unit, or lies in a prime exactly when the one for `N` does, or lies in its
  preimage.
* `TauCeti.NovikovSeries.parityComplexTorsionClass_map_inclusion_eq_iff`: two matrices have the same
  parity torsion class for `N'` exactly when they have the same class for `N`.
* `TauCeti.NovikovSeries.map_signRefinedParityComplexTorsion_map_inclusion`,
  `TauCeti.NovikovSeries.map_signRefinedParityComplexTorsionClass_map_inclusion`,
  `TauCeti.NovikovSeries.map_inclusion_signRefinedParityComplexTorsion`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsion_map_inclusion_eq_zero_iff`,
  `TauCeti.NovikovSeries.isUnit_signRefinedParityComplexTorsion_map_inclusion_iff`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsion_map_inclusion_mem_iff`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_map_inclusion_eq_iff`: the same for
  the sign-refined parity torsion and its class.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2.
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

open Matrix

open scoped nonZeroDivisors

variable {R H : Type*} [AddCommGroup H] {N N' : H →+ ℝ} (ψ : H →+ ℤ)
  (hN : ∀ h, 0 < N h → 0 < N' h)

section ParityMatrix

variable [CommSemiring R]

/-- **The inclusion commutes with `shiftToKer`.** Viewing a series as one for `N'` and then moving
it to degree `0` and restricting it to `ker ψ` is the same as doing so first and then viewing the
result as a series for `N'` on `ker ψ`. -/
@[simp]
theorem shiftToKer_inclusion (g : H) (d : ℤ) (a : NovikovSeries R H N) :
    shiftToKer ψ g d (inclusion hN a) =
      inclusion (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype)
        (shiftToKer ψ g d a) := by
  ext k
  rw [coeff_shiftToKer, coeff_inclusion, coeff_inclusion, coeff_shiftToKer]

/-- **The inclusion commutes with the parity matrix.** The parity matrix of `D` mapped into the
completion for `N'` is the parity matrix of `D` with the inclusion
`Nov(R, K, N|K) →+* Nov(R, K, N'|K)` applied to every entry. -/
@[simp]
theorem parityMatrix_map_inclusion {ι : Type*} (g : H) (deg : ι → ℤ)
    (D : Matrix ι ι (NovikovSeries R H N)) :
    parityMatrix ψ g deg (D.map (inclusion hN)) =
      (parityMatrix ψ g deg D).map
        (inclusion (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype)) := by
  ext i k
  simp only [parityMatrix_apply, map_apply, shiftToKer_inclusion]

end ParityMatrix

section ParityComplex

universe v

variable [CommRing R] {ι : Type v} [Fintype ι] {g : H} {deg : ι → ℤ}
  {D : Matrix ι ι (NovikovSeries R H N)} (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)
  {hD' : ∀ i k, D.map (inclusion hN) i k ∈ gradeBy R N' ψ (deg i + 1 - deg k)}
  {hDD' : D.map (inclusion hN) * D.map (inclusion hN) = 0}
  {Q Q' : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q] [CommRing Q'] [IsArtinianRing Q']
  [IsReduced Q'] [Algebra (NovikovSeries R ψ.ker (N'.comp ψ.ker.subtype)) Q']

/-- **The parity torsion in a larger completion.** A ring homomorphism `φ : Q →+* Q'` between
reduced Artinian algebras over `Nov(R, K, N|K)` and `Nov(R, K, N'|K)`, compatible with the
inclusion, sends the parity torsion of `D` to the parity torsion of `D` viewed over the completion
for `N'`. -/
theorem map_parityComplexTorsion_map_inclusion (φ : Q →+* Q')
    (hφ : φ.comp (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) =
      (algebraMap (NovikovSeries R ψ.ker (N'.comp ψ.ker.subtype)) Q').comp
        (inclusion (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype))) :
    φ (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) =
      parityComplexTorsion ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' :=
  map_parityComplexTorsion_of_parityMatrix_eq ψ hg hψ hD hDD _
    (parityMatrix_map_inclusion ψ hN g deg D) φ hφ

/-- **The parity torsion class in a larger completion.** A ring homomorphism `φ : Q →+* Q'` between
reduced Artinian algebras over `Nov(R, K, N|K)` and `Nov(R, K, N'|K)`, compatible with the
inclusion, sends the parity torsion class of `D` to the parity torsion class of `D` viewed over the
completion for `N'`. -/
theorem map_parityComplexTorsionClass_map_inclusion (φ : Q →+* Q')
    (hφ : φ.comp (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) =
      (algebraMap (NovikovSeries R ψ.ker (N'.comp ψ.ker.subtype)) Q').comp
        (inclusion (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype))) :
    TauCeti.TorsionClass.map φ (units_map_deckUnitsHom_of_comp_inclusion _ hφ)
        (parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q) =
      parityComplexTorsionClass ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' := by
  rw [parityComplexTorsionClass_def, parityComplexTorsionClass_def, TauCeti.TorsionClass.map_mk,
    map_parityComplexTorsion_map_inclusion ψ hN hg hψ hD hDD φ hφ]

section FractionRing

/-! ### The total rings of fractions -/

variable [NoZeroDivisors R] [AddGroup.FG H]
  [IsFractionRing (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]
  [IsFractionRing (NovikovSeries R ψ.ker (N'.comp ψ.ker.subtype)) Q']

/-- **The group-ring value of the parity torsion.** In the total rings of fractions, the map
induced by the inclusion of completions sends the parity torsion of `D` for `N` to the parity
torsion of `D` for `N'`. For `N = 0` the first is a value in the total ring of fractions of the
group ring `R[ker ψ]`, and the second is its image in the completion along `N'`. -/
theorem map_inclusion_parityComplexTorsion :
    (IsLocalization.map Q' (inclusion (R := R) 
          (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype))
        (nonZeroDivisors_le_comap_inclusion _) : Q →+* Q')
        (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) =
      parityComplexTorsion ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' :=
  map_parityComplexTorsion_map_inclusion ψ hN hg hψ hD hDD _ (IsLocalization.map_comp _)

/-- In the total rings of fractions, the parity torsion of `D` for `N'` vanishes exactly when the
parity torsion of `D` for `N` does. -/
theorem parityComplexTorsion_map_inclusion_eq_zero_iff :
    parityComplexTorsion ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' = 0 ↔
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q = 0 := by
  rw [← map_inclusion_parityComplexTorsion ψ hN hg hψ hD hDD (Q := Q),
    map_eq_zero_iff _
      (map_inclusion_injective (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype) Q Q')]

/-- In the total rings of fractions, the parity torsion of `D` for `N'` is a unit exactly when the
parity torsion of `D` for `N` is: the parity complex is acyclic over every field component of the
one total ring of fractions exactly when it is so over every field component of the other. -/
theorem isUnit_parityComplexTorsion_map_inclusion_iff :
    IsUnit (parityComplexTorsion ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q') ↔
      IsUnit (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) := by
  rw [← map_inclusion_parityComplexTorsion ψ hN hg hψ hD hDD (Q := Q)]
  exact isUnit_map_iff_of_injective_of_krullDimLE_zero
    (map_inclusion_injective (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype) Q Q')

/-- **Component compatibility.** In the total rings of fractions, the parity torsion of `D` for
`N'` lies in a prime `m'` exactly when the parity torsion of `D` for `N` lies in the preimage of
`m'`. Both rings being reduced and Artinian, this says that the component of the one torsion in the
field of `m'` vanishes exactly when the component of the other in the field of its preimage
does. -/
theorem parityComplexTorsion_map_inclusion_mem_iff (m' : PrimeSpectrum Q') :
    parityComplexTorsion ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' ∈ m'.asIdeal ↔
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q ∈
        (PrimeSpectrum.comap (IsLocalization.map Q' (inclusion (R := R) 
          (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype))
          (nonZeroDivisors_le_comap_inclusion _) : Q →+* Q') m').asIdeal := by
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    map_inclusion_parityComplexTorsion ψ hN hg hψ hD hDD]

/-- **Torsion classes are compared through the smaller completion.** In the total rings of
fractions, two index-graded matrices `D` and `D₂` over the completion for `N` have the same parity
torsion class over the completion for `N'` exactly when they have the same parity torsion class over
the completion for `N`. For `N = 0` this compares the completed classes of two group-ring complexes
through their group-ring classes: the inclusion introduces no new identification by signed deck
monomials. -/
theorem parityComplexTorsionClass_map_inclusion_eq_iff {κ : Type v} [Fintype κ] {deg₂ : κ → ℤ}
    {D₂ : Matrix κ κ (NovikovSeries R H N)}
    (hD₂ : ∀ i k, D₂ i k ∈ gradeBy R N ψ (deg₂ i + 1 - deg₂ k)) (hDD₂ : D₂ * D₂ = 0)
    {hD₂' : ∀ i k, D₂.map (inclusion hN) i k ∈ gradeBy R N' ψ (deg₂ i + 1 - deg₂ k)}
    {hDD₂' : D₂.map (inclusion hN) * D₂.map (inclusion hN) = 0} :
    parityComplexTorsionClass ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' =
        parityComplexTorsionClass ψ g deg₂ (D₂.map (inclusion hN)) hg hψ hD₂' hDD₂' Q' ↔
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q =
        parityComplexTorsionClass ψ g deg₂ D₂ hg hψ hD₂ hDD₂ Q := by
  have hφ := IsLocalization.map_comp (S := Q) (Q := Q')
    (g := inclusion (R := R) (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype))
    (nonZeroDivisors_le_comap_inclusion _)
  rw [← map_parityComplexTorsionClass_map_inclusion ψ hN hg hψ hD hDD _ hφ,
    ← map_parityComplexTorsionClass_map_inclusion ψ hN hg hψ hD₂ hDD₂ _ hφ]
  exact (TauCeti.TorsionClass.map_injective _ _
    (map_inclusion_injective (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype) Q Q')).eq_iff

end FractionRing

/-! ### The sign-refined parity torsion -/

section SignRefined

/-- **The sign-refined parity torsion in a larger completion.** A ring homomorphism
`φ : Q →+* Q'` between reduced Artinian algebras over `Nov(R, K, N|K)` and `Nov(R, K, N'|K)`,
compatible with the inclusion, sends the sign-refined parity torsion of `D` to the sign-refined
parity torsion of `D` viewed over the completion for `N'`. -/
theorem map_signRefinedParityComplexTorsion_map_inclusion (φ : Q →+* Q')
    (hφ : φ.comp (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) =
      (algebraMap (NovikovSeries R ψ.ker (N'.comp ψ.ker.subtype)) Q').comp
        (inclusion (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype))) :
    φ (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q) =
      signRefinedParityComplexTorsion ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' :=
  map_signRefinedParityComplexTorsion_of_parityMatrix_eq ψ hg hψ hD hDD _
    (parityMatrix_map_inclusion ψ hN g deg D) φ hφ

/-- **The sign-refined parity torsion class in a larger completion.** A ring homomorphism
`φ : Q →+* Q'` between reduced Artinian algebras over `Nov(R, K, N|K)` and `Nov(R, K, N'|K)`,
compatible with the inclusion, sends the sign-refined parity torsion class of `D` to the
sign-refined parity torsion class of `D` viewed over the completion for `N'`. -/
theorem map_signRefinedParityComplexTorsionClass_map_inclusion (φ : Q →+* Q')
    (hφ : φ.comp (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) =
      (algebraMap (NovikovSeries R ψ.ker (N'.comp ψ.ker.subtype)) Q').comp
        (inclusion (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype))) :
    TauCeti.TorsionClass.map φ (units_map_deckUnitsHom_of_comp_inclusion _ hφ)
        (signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q) =
      signRefinedParityComplexTorsionClass ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' := by
  rw [signRefinedParityComplexTorsionClass_def, signRefinedParityComplexTorsionClass_def,
    TauCeti.TorsionClass.map_mk,
    map_signRefinedParityComplexTorsion_map_inclusion ψ hN hg hψ hD hDD φ hφ]

section FractionRing

/-! ### The total rings of fractions -/

variable [NoZeroDivisors R] [AddGroup.FG H]
  [IsFractionRing (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]
  [IsFractionRing (NovikovSeries R ψ.ker (N'.comp ψ.ker.subtype)) Q']

/-- **The group-ring value of the sign-refined parity torsion.** In the total rings of fractions,
the map induced by the inclusion of completions sends the sign-refined parity torsion of `D` for `N`
to the sign-refined parity torsion of `D` for `N'`. For `N = 0` the first is a value in the total
ring of fractions of the group ring `R[ker ψ]`, and the second is its image in the completion along
`N'`. -/
theorem map_inclusion_signRefinedParityComplexTorsion :
    (IsLocalization.map Q' (inclusion (R := R)
          (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype))
        (nonZeroDivisors_le_comap_inclusion _) : Q →+* Q')
        (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q) =
      signRefinedParityComplexTorsion ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' :=
  map_signRefinedParityComplexTorsion_map_inclusion ψ hN hg hψ hD hDD _ (IsLocalization.map_comp _)

/-- In the total rings of fractions, the sign-refined parity torsion of `D` for `N'` vanishes
exactly when the sign-refined parity torsion of `D` for `N` does. -/
theorem signRefinedParityComplexTorsion_map_inclusion_eq_zero_iff :
    signRefinedParityComplexTorsion ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' = 0 ↔
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q = 0 := by
  rw [← map_inclusion_signRefinedParityComplexTorsion ψ hN hg hψ hD hDD (Q := Q),
    map_eq_zero_iff _
      (map_inclusion_injective (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype) Q Q')]

/-- In the total rings of fractions, the sign-refined parity torsion of `D` for `N'` is a unit
exactly when the sign-refined parity torsion of `D` for `N` is. -/
theorem isUnit_signRefinedParityComplexTorsion_map_inclusion_iff :
    IsUnit (signRefinedParityComplexTorsion ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q') ↔
      IsUnit (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q) := by
  rw [← map_inclusion_signRefinedParityComplexTorsion ψ hN hg hψ hD hDD (Q := Q)]
  exact isUnit_map_iff_of_injective_of_krullDimLE_zero
    (map_inclusion_injective (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype) Q Q')

/-- **Component compatibility.** In the total rings of fractions, the sign-refined parity torsion
of `D` for `N'` lies in a prime `m'` exactly when the sign-refined parity torsion of `D` for `N`
lies in the preimage of `m'`: its component in the field of `m'` vanishes exactly when the
component of the other in the field of the preimage does. -/
theorem signRefinedParityComplexTorsion_map_inclusion_mem_iff (m' : PrimeSpectrum Q') :
    signRefinedParityComplexTorsion ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' ∈
        m'.asIdeal ↔
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q ∈
        (PrimeSpectrum.comap (IsLocalization.map Q' (inclusion (R := R)
          (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype))
          (nonZeroDivisors_le_comap_inclusion _) : Q →+* Q') m').asIdeal := by
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    map_inclusion_signRefinedParityComplexTorsion ψ hN hg hψ hD hDD]

/-- **Sign-refined torsion classes are compared through the smaller completion.** In the total
rings of fractions, two index-graded matrices `D` and `D₂` over the completion for `N` have the
same sign-refined parity torsion class over the completion for `N'` exactly when they have the same
sign-refined parity torsion class over the completion for `N`. -/
theorem signRefinedParityComplexTorsionClass_map_inclusion_eq_iff {κ : Type v} [Fintype κ]
    {deg₂ : κ → ℤ} {D₂ : Matrix κ κ (NovikovSeries R H N)}
    (hD₂ : ∀ i k, D₂ i k ∈ gradeBy R N ψ (deg₂ i + 1 - deg₂ k)) (hDD₂ : D₂ * D₂ = 0)
    {hD₂' : ∀ i k, D₂.map (inclusion hN) i k ∈ gradeBy R N' ψ (deg₂ i + 1 - deg₂ k)}
    {hDD₂' : D₂.map (inclusion hN) * D₂.map (inclusion hN) = 0} :
    signRefinedParityComplexTorsionClass ψ g deg (D.map (inclusion hN)) hg hψ hD' hDD' Q' =
        signRefinedParityComplexTorsionClass ψ g deg₂ (D₂.map (inclusion hN)) hg hψ hD₂' hDD₂'
          Q' ↔
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q =
        signRefinedParityComplexTorsionClass ψ g deg₂ D₂ hg hψ hD₂ hDD₂ Q := by
  have hφ := IsLocalization.map_comp (S := Q) (Q := Q')
    (g := inclusion (R := R) (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype))
    (nonZeroDivisors_le_comap_inclusion _)
  rw [← map_signRefinedParityComplexTorsionClass_map_inclusion ψ hN hg hψ hD hDD _ hφ,
    ← map_signRefinedParityComplexTorsionClass_map_inclusion ψ hN hg hψ hD₂ hDD₂ _ hφ]
  exact (TauCeti.TorsionClass.map_injective _ _
    (map_inclusion_injective (AddMonoidHom.forall_pos_imp_pos_comp hN ψ.ker.subtype) Q Q')).eq_iff

end FractionRing

end SignRefined

end ParityComplex

end TauCeti.NovikovSeries
