/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.SignRefined
public import TauCeti.Algebra.Ring.Int.Units
public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.ReturnWord
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Cancellation

/-!
# The sign-refined parity torsion and its death and birth identities

Let `D` be an index-graded matrix of Novikov series on the deck group `H`, for an even index
character `ψ : H →+ ℤ`, with `D * D = 0`, the differential of a Floer–Novikov complex, and let `Q`
be a reduced Artinian algebra over the Novikov series `Λ` on `ker ψ`, the finite product of its
residue fields. The parity torsion `τ(D)` (`TauCeti.NovikovSeries.parityComplexTorsion`) changes at
the death of a pair of generators by the entry `a` joining them only up to an element `ε` with
`ε * ε = 1` (`TauCeti.NovikovSeries.exists_parityComplexTorsion_eq_of_cancel_odd`): in each residue
field of `Q` where the parity complex is acyclic, `ε` is `(-1) ^ r` for a rank `r` computed in that
field, and these signs can differ between the field components of `Q`. A torsion class modulo
signed deck monomials (`TauCeti.NovikovSeries.TorsionClass`) only absorbs a sign common to all
components, so the parity torsion class times the zeta function is not seen to be invariant at a
death when `Q` has several field components.

The **sign-refined parity torsion** `τ'(D)`
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsion`) is the componentwise sign-refined torsion
of the parity complex (`HomologicalComplex.componentwiseSignRefinedParityTorsion`): in each residue
field it is `(-1) ^ (r₀ r₁)` times the parity torsion, for the ranks `r₀` and `r₁` of the two
differentials there. So it differs from the parity torsion by a sign in each component
(`TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_eq_mul`), vanishes in the same
components (`TauCeti.NovikovSeries.mk_signRefinedParityComplexTorsion_eq_zero_iff`), and has the
same normalizations: `1` without generators, `0` for the zero differential on at least one
generator, and `0` when the numbers of even and odd generators differ.

Its class modulo signed deck monomials, the **sign-refined parity torsion class**
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass`), is the sign-refined torsion class of
the parity matrix as a graded matrix
(`signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass`, in the namespace
`TauCeti.NovikovSeries`).
Like the parity torsion class `TauCeti.NovikovSeries.parityComplexTorsionClass`, it does not depend
on the choices made in building the parity complex. It does not change when the generators are
rescaled by signed deck monomials
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_eq_of_parityMatrix_apply_eq`), in
particular when their reference lifts are moved
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_diagonal_mul_mul_diagonal`) or their
orientations reversed
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_orientationChange`), when they are
reordered (`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_submatrix`), when `g` is
replaced by `-g` (`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_neg_generator`), or
when all degrees are shifted by an even integer
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_shift_of_even`). An odd shift
exchanges the even and odd generators and takes the componentwise inverse of the class
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_shift_of_odd`). These statements do not
follow from those for the parity torsion class: that class only absorbs a sign common to all
residue fields of `Q`, while the sign `(-1) ^ (r₀ r₁)` relating the two torsions can differ between
them.

At the death of a pair `p`, `q` joined by a unit entry `a = D p q`, the sign-refined torsion
changes by `a` read in the kernel of `ψ`, inverted when `p` is odd, up to a single sign `s = ±1` of
`ℤ`, the same in every residue field of `Q`
(`TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_eq_of_cancel_odd`,
`TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_eq_of_cancel_even`): with `i` the
degree of `p`, `τ₋ = τ'(D)` before the death and `τ₊ = τ'(S)` after it, for the Schur complement
`S` of `a`,

`τ₊ = ± a ^ ((-1) ^ (i + 1)) τ₋`.

This sign is the same in every residue field of `Q`. If the zeta function
jumps by the opposite factor, `ζ₊ = a ^ ((-1) ^ i) ζ₋`, then `τ₊ ζ₊ = ± τ₋ ζ₋` with a global sign
(`TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_odd`,
`TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_even`).
This includes the residue fields in which the complexes are not acyclic, where both sides vanish,
with no division by the torsion, and the class of `τ' ζ` modulo signed deck monomials is unchanged
(`torsionClass_mk_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_odd`,
`torsionClass_mk_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_even`).

In the Floer–Novikov setting `a = 1 + b`, where `b` counts the return trajectories joining the
pair, and the closed orbits created at the death are the closed words in the letters of `b`
(`TauCeti.RingTheory.NovikovSeries.OrbitZeta.ReturnWord`). With them the class of `τ' ζ` is again
unchanged at the death
(`torsionClass_mk_signRefinedParityComplexTorsion_mul_orbitZeta_eq_of_cancel_odd`,
`torsionClass_mk_signRefinedParityComplexTorsion_mul_orbitZeta_eq_of_cancel_even`), in all
field components of `Q` at once. Read backwards, the same identities are those at the birth of the
pair, with the roles of the two sides exchanged.

## Main definitions

* `TauCeti.NovikovSeries.signRefinedParityComplexTorsion`: the sign-refined parity torsion.
* `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass`: its class modulo signed deck
  monomials.

## Main results

* `TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_eq_mul`,
  `TauCeti.NovikovSeries.mk_signRefinedParityComplexTorsion_eq_zero_iff`: comparison with the parity
  torsion.
* `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_eq_of_parityMatrix_apply_eq`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_diagonal_mul_mul_diagonal`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_orientationChange`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_submatrix`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_neg_generator`: independence of the
  rescalings, reference lifts, orientations and order of the generators, and of the sign of `g`.
* `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_shift_of_even`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_shift_of_odd`: the class under a shift
  of the degrees.
* `TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_eq_of_cancel_odd`,
  `TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_eq_of_cancel_even`: the
  sign-refined parity torsion at the death of a pair, up to a global sign.
* `TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_odd`,
  `TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_even`:
  the sign-refined parity torsion times the zeta function at the death of a pair, up to a global
  sign.
* `torsionClass_mk_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_odd`,
  `torsionClass_mk_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_even`:
  its class modulo signed deck monomials is unchanged.
* `torsionClass_mk_signRefinedParityComplexTorsion_mul_orbitZeta_eq_of_cancel_odd`,
  `torsionClass_mk_signRefinedParityComplexTorsion_mul_orbitZeta_eq_of_cancel_even`: the
  class of the sign-refined parity torsion times the zeta function of the orbits, enlarged by the
  closed words created at the death of a pair joined by `1 + b`, is unchanged.

## References

* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.18 (sign-refined
  torsions).
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §3.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311.
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

open Filter Finset Function Matrix HomologicalComplex SymbolicDynamics.FullShift

universe v

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ)
  {ι : Type v} [Fintype ι] {g : H} {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)}
  (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)
  (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]

/-! ### The sign-refined parity torsion -/

variable (g deg D) in
/-- The **sign-refined parity torsion** of an index-graded Novikov matrix `D`: the componentwise
sign-refined torsion, in the reduced Artinian `Λ`-algebra `Q`, of its finite based parity complex
over the Novikov series `Λ` on `ker ψ`, in the bases of generators of each parity enumerated by
`Fintype.equivFin`. In each residue field of `Q` it is `(-1) ^ (r₀ r₁)` times the parity torsion,
for the ranks `r₀` and `r₁` of the differentials of the base change of the parity complex to that
field. -/
def signRefinedParityComplexTorsion : Q :=
  (parityComplex ψ g deg D hg hψ hD hDD).componentwiseSignRefinedParityTorsion
    (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _)) (algebraMap _ Q)

/-- The sign-refined parity torsion is the componentwise sign-refined torsion of the parity complex
in its bases of generators. -/
theorem signRefinedParityComplexTorsion_def :
    signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q =
      (parityComplex ψ g deg D hg hψ hD hDD).componentwiseSignRefinedParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
        (algebraMap _ Q) :=
  (rfl)

/-- **The sign-refined parity torsion is a componentwise sign times the parity torsion.** There is
`ε : Q` with `ε * ε = 1`, so that `ε` is `±1` in each residue field of `Q`, with `τ'(D) = ε · τ(D)`.
-/
theorem exists_signRefinedParityComplexTorsion_eq_mul :
    ∃ ε : Q, ε * ε = 1 ∧ signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q =
      ε * parityComplexTorsion ψ g deg D hg hψ hD hDD Q := by
  rw [signRefinedParityComplexTorsion_def, parityComplexTorsion_def]
  exact exists_componentwiseSignRefinedParityTorsion_eq_mul

/-- The sign-refined parity torsion vanishes in the same residue fields of `Q` as the parity
torsion: those where the base change of the parity complex is not acyclic. -/
theorem mk_signRefinedParityComplexTorsion_eq_zero_iff (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q) = 0 ↔
      Ideal.Quotient.mk m.asIdeal (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) = 0 := by
  rw [signRefinedParityComplexTorsion_def, parityComplexTorsion_def,
    mk_componentwiseSignRefinedParityTorsion_eq_zero_iff, mk_componentwiseParityTorsion_eq_zero_iff]

/-- Without generators the parity complex is the zero complex, which is acyclic with sign-refined
torsion `1`. -/
@[simp]
theorem signRefinedParityComplexTorsion_of_isEmpty [IsEmpty ι] :
    signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q = 1 :=
  componentwiseSignRefinedParityTorsion_eq_one (by simp) (by simp)

/-- The sign-refined parity torsion is `0` when the numbers of even and odd generators differ. -/
theorem signRefinedParityComplexTorsion_eq_zero_of_card_ne
    (h : Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 0} ≠
      Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 1}) :
    signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q = 0 :=
  componentwiseSignRefinedParityTorsion_eq_zero_of_ne h

/-- With at least one generator and the zero differential, no base change of the parity complex to
a residue field of `Q` is acyclic, so the sign-refined parity torsion is `0`. -/
@[simp]
theorem signRefinedParityComplexTorsion_zero [Nonempty ι]
    {hD : ∀ i k, (0 : Matrix ι ι (NovikovSeries R H N)) i k ∈ gradeBy R N ψ (deg i + 1 - deg k)}
    {hDD : (0 : Matrix ι ι (NovikovSeries R H N)) * 0 = 0} :
    signRefinedParityComplexTorsion ψ g deg 0 hg hψ hD hDD Q = 0 := by
  obtain ⟨ε, -, h⟩ := exists_signRefinedParityComplexTorsion_eq_mul ψ hg hψ hD hDD Q
  rw [h, parityComplexTorsion_zero, mul_zero]

/-! ### The sign-refined parity torsion class -/

variable (g deg D) in
/-- The class of the sign-refined parity torsion modulo signed deck monomials of `ker ψ`: the
invariant of the parity complex that does not depend on the order of the generators, their
reference lifts and their orientations. -/
def signRefinedParityComplexTorsionClass : TorsionClass R (N.comp ψ.ker.subtype) Q :=
  TauCeti.TorsionClass.mk _ (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q)

/-- The sign-refined parity torsion class is the class of the sign-refined parity torsion. -/
theorem signRefinedParityComplexTorsionClass_def :
    signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q =
      TauCeti.TorsionClass.mk _ (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q) :=
  (rfl)

/-- The sign-refined parity torsion class is the sign-refined torsion class of the parity matrix of
`D` as a graded matrix (`TauCeti.gradedMatrixSignRefinedTorsionClass`), graded by the parities of
the degrees. -/
theorem signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass :
    signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q =
      gradedMatrixSignRefinedTorsionClass (fun i ↦ (deg i : ZMod 2)) (parityMatrix ψ g deg D)
        (intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD)
        (parityMatrix_mul_self_eq_zero hg hD hDD) (algebraMap _ Q) _ := by
  rw [gradedMatrixSignRefinedTorsionClass_eq_mk fun a ↦ Fintype.equivFin _]
  rfl

/-- **Rescaling by signed deck monomials.** If the degrees `deg'` and `deg` have the same parities
and the parity matrix of `D'` is obtained from that of `D` by rescaling each generator `i` by the
signed deck monomial `ε i e^(s i)`, then `D'` and `D` have the same sign-refined parity torsion
class. -/
theorem signRefinedParityComplexTorsionClass_eq_of_parityMatrix_apply_eq {g' : H}
    {deg' : ι → ℤ} {D' : Matrix ι ι (NovikovSeries R H N)} {hg' : ∀ h, ψ g' ∣ ψ h}
    {hD' : ∀ i k, D' i k ∈ gradeBy R N ψ (deg' i + 1 - deg' k)} {hDD' : D' * D' = 0}
    (hdeg : ∀ i, (deg' i : ZMod 2) = deg i) (ε : ι → ℤˣ) (s : ι → ψ.ker)
    (hP : ∀ i k, parityMatrix ψ g' deg' D' i k = ((ε i * ε k : ℤˣ) : ℤ) •
      (single (s i) 1 * parityMatrix ψ g deg D i k * single (-s k) 1)) :
    signRefinedParityComplexTorsionClass ψ g' deg' D' hg' hψ hD' hDD' Q =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  -- The signed deck monomial `ε i e^(s i)` as a unit of the Novikov series on `ker ψ`.
  let u (i : ι) : (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ :=
    Units.map (Int.castRingHom _).toMonoidHom (ε i) *
      AddMonoidAlgebra.deckUnitsHom R ofAddMonoidAlgebra (Multiplicative.ofAdd (s i))
  have hu (i : ι) : (u i : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) =
      ((ε i : ℤ) : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * single (s i) 1 := by
    simp [u]
  have hu' (i : ι) : (↑(u i)⁻¹ : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) =
      ((ε i : ℤ) : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * single (-s i) 1 :=
    -- The sign squares to `1`, and the monomials `e^(s i)` and `e^(-s i)` are inverse.
    Units.inv_eq_of_mul_eq_one_right <| by
      simp [hu, mul_mul_mul_comm, single_mul_single, ← Int.cast_mul, Int.isUnit_mul_self]
  rw [signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass,
    signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass]
  refine gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul hdeg u (fun i k ↦ ?_)
    fun i ↦ ?_
  · rw [hP, hu, hu', zsmul_eq_mul, Units.val_mul, Int.cast_mul]
    ring
  · rw [hu, _root_.map_mul, _root_.map_mul,
      map_intCast (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q),
      TauCeti.TorsionClass.mk_intCast_units, one_mul]
    simpa using TauCeti.TorsionClass.mk_monomial
      (AddMonoidAlgebra.deckUnitsHom R ((algebraMap _ Q).comp ofAddMonoidAlgebra))
      (Multiplicative.ofAdd (s i))

section LiftChange

variable [DecidableEq ι] (s : ι → H)

/-- **Independence of the reference lifts.** Moving the reference lift of each generator `i` by the
deck transformation `s i`, which conjugates `D` by the diagonal monomials `e^(s i)` and moves the
degrees by `ψ (s i)`, does not change the sign-refined parity torsion class: it conjugates the
parity matrix by the diagonal monomials `e^(ρ (s i))` of `ker ψ`, for the retraction `ρ` of `H`
onto `ker ψ` along `g` (`TauCeti.NovikovSeries.parityMatrix_diagonal_mul_mul_diagonal`). -/
theorem signRefinedParityComplexTorsionClass_diagonal_mul_mul_diagonal :
    signRefinedParityComplexTorsionClass ψ g (fun i ↦ deg i + ψ (s i))
        (diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1)
        hg hψ (diagonal_mul_mul_diagonal_mem_gradeBy ψ s hD)
        (diagonal_mul_mul_diagonal_mul_self_eq_zero s hDD) Q =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q :=
  signRefinedParityComplexTorsionClass_eq_of_parityMatrix_apply_eq ψ hg hψ hD hDD Q
    (intCast_add_eq_intCast_of_even ψ hψ s) 1 (fun i ↦ ψ.kerRetraction g hg (s i))
    fun i k ↦ by
      rw [parityMatrix_diagonal_mul_mul_diagonal ψ hg s]
      simp [mul_diagonal, diagonal_mul]

end LiftChange

/-- **Independence of the orientations.** Reversing the orientations of the generators `i` with
`ε i = -1` does not change the sign-refined parity torsion class. -/
theorem signRefinedParityComplexTorsionClass_orientationChange (ε : ι → ℤˣ) :
    signRefinedParityComplexTorsionClass ψ g deg (D.orientationChange ε) hg hψ
        (orientationChange_mem_gradeBy ψ hD ε) (orientationChange_mul_self_eq_zero hDD ε) Q =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  simp only [signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass,
    parityMatrix_orientationChange]
  exact gradedMatrixSignRefinedTorsionClass_orientationChange ε

/-- **Independence of the order of the generators.** Reordering the generators along a bijection
`σ`, which reindexes `D` and the degrees, does not change the sign-refined parity torsion class. -/
theorem signRefinedParityComplexTorsionClass_submatrix {κ : Type*} [Fintype κ] (σ : κ ≃ ι)
    {hD' : ∀ i k, D.submatrix σ σ i k ∈ gradeBy R N ψ ((deg ∘ σ) i + 1 - (deg ∘ σ) k)}
    {hDD' : D.submatrix σ σ * D.submatrix σ σ = 0} :
    signRefinedParityComplexTorsionClass ψ g (deg ∘ σ) (D.submatrix σ σ) hg hψ hD' hDD' Q =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  simp only [signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass,
    parityMatrix_submatrix]
  exact gradedMatrixSignRefinedTorsionClass_submatrix (e := fun i ↦ (deg i : ZMod 2)) σ

/-- Replacing the deck transformation `g` by `-g` does not change the sign-refined parity torsion:
the two parity complexes are built on the same parity matrix. -/
theorem signRefinedParityComplexTorsion_neg_generator (hg' : ∀ h, ψ (-g) ∣ ψ h) :
    signRefinedParityComplexTorsion ψ (-g) deg D hg' hψ hD hDD Q =
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q := by
  have key : ∀ (P : Matrix ι ι (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))
      (_ : P = parityMatrix ψ g deg D) (hP₁ : ∀ i k, P i k ≠ 0 → ((deg k : ℤ) : ZMod 2) = deg i + 1)
      (hP₂ : P * P = 0), (gradedMatrixComplex _ P hP₁ hP₂).componentwiseSignRefinedParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
        (algebraMap _ Q) = signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q := by
    rintro _ rfl _ _
    rw [signRefinedParityComplexTorsion_def]
  exact key _ (parityMatrix_neg_generator ψ g deg D) _ _

/-- Replacing the deck transformation `g` by `-g` does not change the sign-refined parity torsion
class. -/
theorem signRefinedParityComplexTorsionClass_neg_generator (hg' : ∀ h, ψ (-g) ∣ ψ h) :
    signRefinedParityComplexTorsionClass ψ (-g) deg D hg' hψ hD hDD Q =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  rw [signRefinedParityComplexTorsionClass_def, signRefinedParityComplexTorsionClass_def,
    signRefinedParityComplexTorsion_neg_generator ψ hg hψ hD hDD Q hg']

/-- **The sign-refined parity torsion class under an even shift.** Shifting the degrees of all
generators by an even integer `k` does not change the parity matrix
(`TauCeti.NovikovSeries.parityMatrix_add_const`) nor the parities, so it does not change the
sign-refined parity torsion class. -/
theorem signRefinedParityComplexTorsionClass_shift_of_even {k : ℤ} (hk : Even k)
    {hD' : ∀ i k', D i k' ∈ gradeBy R N ψ (deg i + k + 1 - (deg k' + k))} :
    signRefinedParityComplexTorsionClass ψ g (fun i ↦ deg i + k) D hg hψ hD' hDD Q =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  rw [signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass,
    signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass]
  refine gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul (fun i ↦ ?_) 1
    (fun i k ↦ by rw [parityMatrix_add_const]; simp) fun i ↦ by simp
  rw [Int.cast_add, (ZMod.intCast_eq_zero_iff_even).2 hk, add_zero]

/-- **The sign-refined parity torsion class under an odd shift.** Shifting the degrees of all
generators by an odd integer `k` does not change the parity matrix but exchanges the even and odd
generators, which replaces the sign-refined parity torsion class by its componentwise inverse:
each nonzero field component is inverted and the zero ones are kept. -/
theorem signRefinedParityComplexTorsionClass_shift_of_odd {k : ℤ} (hk : Odd k)
    {hD' : ∀ i k', D i k' ∈ gradeBy R N ψ (deg i + k + 1 - (deg k' + k))} :
    signRefinedParityComplexTorsionClass ψ g (fun i ↦ deg i + k) D hg hψ hD' hDD Q =
      TauCeti.TorsionClass.componentwiseInv _
        (signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q) := by
  have he (i : ι) : ((deg i + k : ℤ) : ZMod 2) = (deg i : ZMod 2) + 1 := by
    rw [Int.cast_add, (ZMod.intCast_eq_one_iff_odd).2 hk]
  have hP₁ (i k' : ι) (h : parityMatrix ψ g deg D i k' ≠ 0) :
      ((deg k' : ℤ) : ZMod 2) + 1 = (deg i : ZMod 2) + 1 + 1 := by
    rw [intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD i k' h]
  rw [signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass,
    signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass,
    ← gradedMatrixSignRefinedTorsionClass_add_one (hD' := hP₁)]
  exact gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul he 1
    (fun i k' ↦ by rw [parityMatrix_add_const]; simp) fun i ↦ by simp

/-- Without generators the sign-refined parity torsion class is `1`. -/
@[simp]
theorem signRefinedParityComplexTorsionClass_of_isEmpty [IsEmpty ι] :
    signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q = 1 := by
  rw [signRefinedParityComplexTorsionClass_def, signRefinedParityComplexTorsion_of_isEmpty,
    _root_.map_one]

/-- The sign-refined parity torsion class is `0` when the numbers of even and odd generators
differ. -/
theorem signRefinedParityComplexTorsionClass_eq_zero_of_card_ne
    (h : Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 0} ≠
      Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 1}) :
    signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q = 0 := by
  rw [signRefinedParityComplexTorsionClass_def,
    signRefinedParityComplexTorsion_eq_zero_of_card_ne ψ hg hψ hD hDD Q h,
    TauCeti.TorsionClass.mk_zero]

/-! ### The death and birth of a pair of generators -/

variable [DecidableEq ι] {p q : ι}

/-- **The sign-refined parity torsion at the death of a pair joined by the odd-to-even
differential.** Let the entry `a = D p q` be a unit, with `p` of odd degree. Then the sign-refined
parity torsion of `D` is `s · a⁻¹` times that of the Schur complement of `a`, where `a` is read in
the kernel of `ψ` as the entry of the parity matrix, for a sign `s = ±1` of `ℤ`, the same in every
residue field of `Q`. Read backwards, this is the sign-refined parity torsion at the birth of the
pair. -/
theorem exists_signRefinedParityComplexTorsion_eq_of_cancel_odd (ha : IsUnit (D p q))
    (hp : Odd (deg p)) :
    ∃ s : ℤˣ, signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q =
      ((s : ℤ) : Q) * algebraMap _ Q (Ring.inverse (parityMatrix ψ g deg D p q)) *
        signRefinedParityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
          (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q := by
  rw [signRefinedParityComplexTorsion_def, signRefinedParityComplexTorsion_def]
  exact exists_componentwiseSignRefinedParityTorsion_gradedMatrixComplex_eq_of_cancel_odd
    (fun _ ↦ Fintype.equivFin _) (fun _ ↦ Fintype.equivFin _) _
    (parityMatrix_cancelPair hg hD ha)
    (isUnit_parityMatrix_of_isUnit hg (hD p q) ha) hp.intCast_zmod_two

/-- **The sign-refined parity torsion at the death of a pair joined by the even-to-odd
differential.** Let the entry `a = D p q` be a unit, with `p` of even degree. Then the sign-refined
parity torsion of `D` is `s · a` times that of the Schur complement of `a`, where `a` is read in the
kernel of `ψ` as the entry of the parity matrix, for a sign `s = ±1` of `ℤ`, the same in every
residue field of `Q`. Read backwards, this is the sign-refined parity torsion at the birth of the
pair. -/
theorem exists_signRefinedParityComplexTorsion_eq_of_cancel_even (ha : IsUnit (D p q))
    (hp : Even (deg p)) :
    ∃ s : ℤˣ, signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q =
      ((s : ℤ) : Q) * algebraMap _ Q (parityMatrix ψ g deg D p q) *
        signRefinedParityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
          (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q := by
  rw [signRefinedParityComplexTorsion_def, signRefinedParityComplexTorsion_def]
  exact exists_componentwiseSignRefinedParityTorsion_gradedMatrixComplex_eq_of_cancel_even
    (fun _ ↦ Fintype.equivFin _) (fun _ ↦ Fintype.equivFin _) _
    (parityMatrix_cancelPair hg hD ha)
    (isUnit_parityMatrix_of_isUnit hg (hD p q) ha)
    ((ZMod.intCast_eq_zero_iff_even).2 hp)

/-- **Sign-refined torsion times zeta function at the death of a pair, odd case.** Let the entry
`a = D p q` be a unit, with `p` of odd degree, and let `ζ` and `ζ'` be the zeta functions before and
after the death of the pair, with `ζ' * a = ζ` for `a` read in the kernel of `ψ` as the entry of the
parity matrix. Then the sign-refined parity torsion of the Schur complement of `a` times `ζ'` is
`s` times the sign-refined parity torsion of `D` times `ζ`, for a sign `s = ±1` of `ℤ`, the same in
every residue field of `Q`. Read backwards, this is the identity at the birth of the pair. -/
theorem exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_odd
    (ha : IsUnit (D p q)) (hp : Odd (deg p))
    {ζ ζ' : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)}
    (hζ : ζ' * parityMatrix ψ g deg D p q = ζ) :
    ∃ s : ℤˣ,
      signRefinedParityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
          (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q *
          algebraMap _ Q ζ' =
        ((s : ℤ) : Q) *
          (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q * algebraMap _ Q ζ) := by
  obtain ⟨s, h⟩ := exists_signRefinedParityComplexTorsion_eq_of_cancel_odd ψ hg hψ hD hDD Q ha hp
  have hu : IsUnit (parityMatrix ψ g deg D p q) := isUnit_parityMatrix_of_isUnit hg (hD p q) ha
  have hinv : algebraMap _ Q (Ring.inverse (parityMatrix ψ g deg D p q)) *
      algebraMap _ Q (parityMatrix ψ g deg D p q) = 1 := by
    rw [← _root_.map_mul, Ring.inverse_mul_cancel _ hu, _root_.map_one]
  have hs : ((s : ℤ) : Q) * ((s : ℤ) : Q) = 1 := Int.cast_units_mul_self s
  refine ⟨s, ?_⟩
  rw [h, ← hζ, _root_.map_mul]
  grind

/-- **Sign-refined torsion times zeta function at the death of a pair, even case.** Let the entry
`a = D p q` be a unit, with `p` of even degree, and let `ζ` and `ζ'` be the zeta functions before
and after the death of the pair, with `ζ' = ζ * a` for `a` read in the kernel of `ψ` as the entry
of the parity matrix. Then the sign-refined parity torsion of the Schur complement of `a` times
`ζ'` is `s` times the sign-refined parity torsion of `D` times `ζ`, for a sign `s = ±1` of `ℤ`, the
same in every residue field of `Q`. Read backwards, this is the identity at the birth of the pair.
-/
theorem exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_even
    (ha : IsUnit (D p q)) (hp : Even (deg p))
    {ζ ζ' : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)}
    (hζ : ζ' = ζ * parityMatrix ψ g deg D p q) :
    ∃ s : ℤˣ,
      signRefinedParityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
          (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q *
          algebraMap _ Q ζ' =
        ((s : ℤ) : Q) *
          (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q * algebraMap _ Q ζ) := by
  obtain ⟨s, h⟩ := exists_signRefinedParityComplexTorsion_eq_of_cancel_even ψ hg hψ hD hDD Q ha hp
  have hs : ((s : ℤ) : Q) * ((s : ℤ) : Q) = 1 := Int.cast_units_mul_self s
  refine ⟨s, ?_⟩
  rw [h, hζ, _root_.map_mul]
  grind

/-- **The class of the sign-refined torsion times the zeta function at the death of a pair, odd
case.** Under the hypotheses of
`TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_odd`, the
sign-refined parity torsion of the Schur complement of `a` times `ζ'` has the same class modulo
signed deck monomials as the sign-refined parity torsion of `D` times `ζ`. -/
theorem torsionClass_mk_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_odd
    (ha : IsUnit (D p q)) (hp : Odd (deg p))
    {ζ ζ' : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)}
    (hζ : ζ' * parityMatrix ψ g deg D p q = ζ) :
    (TauCeti.TorsionClass.mk _
        (signRefinedParityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
            (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q *
          algebraMap _ Q ζ') :
        TorsionClass R (N.comp ψ.ker.subtype) Q) =
      TauCeti.TorsionClass.mk _
        (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q * algebraMap _ Q ζ) := by
  obtain ⟨s, h⟩ :=
    exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_odd ψ hg hψ hD hDD Q ha hp hζ
  rw [h, _root_.map_mul, TauCeti.TorsionClass.mk_intCast_units, one_mul]

/-- **The class of the sign-refined torsion times the zeta function at the death of a pair, even
case.** Under the hypotheses of
`TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_even`, the
sign-refined parity torsion of the Schur complement of `a` times `ζ'` has the same class modulo
signed deck monomials as the sign-refined parity torsion of `D` times `ζ`. -/
theorem torsionClass_mk_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_even
    (ha : IsUnit (D p q)) (hp : Even (deg p))
    {ζ ζ' : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)}
    (hζ : ζ' = ζ * parityMatrix ψ g deg D p q) :
    (TauCeti.TorsionClass.mk _
        (signRefinedParityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
            (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q *
          algebraMap _ Q ζ') :
        TorsionClass R (N.comp ψ.ker.subtype) Q) =
      TauCeti.TorsionClass.mk _
        (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q * algebraMap _ Q ζ) := by
  obtain ⟨s, h⟩ :=
    exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_even ψ hg hψ hD hDD Q ha hp
      hζ
  rw [h, _root_.map_mul, TauCeti.TorsionClass.mk_intCast_units, one_mul]

variable [Algebra ℚ R] {κ ι' J : Type*} [Fintype J] {A : J → ψ.ker} {β : J → ℤ}
  {γ : κ → ψ.ker} {x : ι' → ℕ → J}

/-- **The class of the sign-refined torsion times the zeta function at the death of a pair joined
by `1 + b`, odd case.** Let the entry `D p q` be a unit, with `p` of odd degree, read in the kernel
of `ψ` as `1 + b` for `b = ∑ⱼ β j e^(A j)`, with letters `j` of positive period. Let `γ` be a family
of orbits, with signs `σ`, and add to it the primitive closed words in the letters, represented by
the `x i`, the `k`-fold iterate of a word `w` of length `d` signed by `(∏_{m < d} -β (w m)) ^ k`.
Then the sign-refined parity torsion of the Schur complement of `D p q` times the zeta function of
the enlarged family has the same class modulo signed deck monomials as the sign-refined parity
torsion of `D` times the zeta function of `γ`. -/
theorem torsionClass_mk_signRefinedParityComplexTorsion_mul_orbitZeta_eq_of_cancel_odd
    (ha : IsUnit (D p q)) (hp : Odd (deg p))
    (hb : parityMatrix ψ g deg D p q = 1 + ∑ j, single (A j) (β j : R))
    (hpos : ∀ i, 0 < N (γ i)) (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop)
    (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ)))
    (hrep : ∀ y ∈ periodicPts (shift (1 : ℕ)), ∃! i, ∃ j, (shift (1 : ℕ))^[j] (x i) = y)
    (hA : ∀ j, 0 < N (A j)) (σ : κ → ℕ → ℤ) :
    (TauCeti.TorsionClass.mk _
        (signRefinedParityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
            (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q *
          algebraMap _ Q (orbitZeta R (N.comp ψ.ker.subtype)
            (Sum.elim γ fun i ↦ ∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m))
            (Sum.elim σ fun i k ↦
              (∏ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), -β (x i m)) ^ k))) :
        TorsionClass R (N.comp ψ.ker.subtype) Q) =
      TauCeti.TorsionClass.mk _ (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q *
        algebraMap _ Q (orbitZeta R (N.comp ψ.ker.subtype) γ σ)) := by
  refine torsionClass_mk_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_odd ψ hg hψ hD
    hDD Q ha hp ?_
  rw [hb]
  exact orbitZeta_sumElim_shift_mul_one_add R (by simpa using hpos) (by simpa using hfin) hx
    hrep (by simpa using hA) β σ

/-- **The class of the sign-refined torsion times the zeta function at the death of a pair joined
by `1 + b`, even case.** Let the entry `D p q` be a unit, with `p` of even degree, read in the
kernel of `ψ` as `1 + b` for `b = ∑ⱼ β j e^(A j)`, with letters `j` of positive period. Let `γ` be
a family of orbits, with signs `σ`, and add to it the primitive closed words in the letters,
represented by the `x i`, the `k`-fold iterate of a word `w` of length `d` signed by
`-(∏_{m < d} -β (w m)) ^ k`. Then the sign-refined parity torsion of the Schur complement of
`D p q` times the zeta function of the enlarged family has the same class modulo signed deck
monomials as the sign-refined parity torsion of `D` times the zeta function of `γ`. -/
theorem torsionClass_mk_signRefinedParityComplexTorsion_mul_orbitZeta_eq_of_cancel_even
    (ha : IsUnit (D p q)) (hp : Even (deg p))
    (hb : parityMatrix ψ g deg D p q = 1 + ∑ j, single (A j) (β j : R))
    (hpos : ∀ i, 0 < N (γ i)) (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop)
    (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ)))
    (hrep : ∀ y ∈ periodicPts (shift (1 : ℕ)), ∃! i, ∃ j, (shift (1 : ℕ))^[j] (x i) = y)
    (hA : ∀ j, 0 < N (A j)) (σ : κ → ℕ → ℤ) :
    (TauCeti.TorsionClass.mk _
        (signRefinedParityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
            (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q *
          algebraMap _ Q (orbitZeta R (N.comp ψ.ker.subtype)
            (Sum.elim γ fun i ↦ ∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m))
            (Sum.elim σ fun i k ↦
              -(∏ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), -β (x i m)) ^ k))) :
        TorsionClass R (N.comp ψ.ker.subtype) Q) =
      TauCeti.TorsionClass.mk _ (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q *
        algebraMap _ Q (orbitZeta R (N.comp ψ.ker.subtype) γ σ)) := by
  refine torsionClass_mk_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_even ψ hg hψ hD
    hDD Q ha hp ?_
  rw [hb]
  exact orbitZeta_sumElim_shift_neg_eq_mul_one_add R (by simpa using hpos) (by simpa using hfin)
    hx hrep (by simpa using hA) β σ

end TauCeti.NovikovSeries
