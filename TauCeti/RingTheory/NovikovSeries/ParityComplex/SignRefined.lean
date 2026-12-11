/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Int.Units
public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.ReturnWord
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Cancellation
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Dual
import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Rescale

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

Its class modulo signed deck monomials of `ker ψ`
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass`) has the following invariances of
the parity torsion class (`TauCeti.NovikovSeries.parityComplexTorsionClass`), since the ranks `r₀`
and `r₁` do not depend on the bases. It does not change under the enumeration
(`TauCeti.NovikovSeries.mk_componentwiseSignRefinedParityTorsion_parityComplex_reindex`) and the
order (`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_submatrix`) of the generators,
their reference lifts
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_diagonal_mul_mul_diagonal`) and
orientations (`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_orientationChange`), more
generally a rescaling of the generators by signed deck monomials
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_eq_of_parityMatrix_apply_eq`),
replacing `g` by `-g` (`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_neg_generator`), and
shifting all degrees by an even integer
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_shift_of_even`). An odd shift
exchanges the even and odd generators and takes the componentwise inverse of the class
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_shift_of_odd`). These statements do not
follow from those for the parity torsion class: that class only absorbs a sign common to all
residue fields of `Q`, while the sign `(-1) ^ (r₀ r₁)` relating the two torsions can differ between
them.

Reading the counts of `D` with the arrows reversed inverts the sign-refined torsion componentwise,
exactly and with no sign, as it does the parity torsion
(`TauCeti.NovikovSeries.parityComplexTorsion_transpose`): in each residue field of `Q`
transposition exchanges the ranks `r₀` and `r₁` without changing their product. This holds for
the dual complex, the transpose `Dᵀ` with the degrees `-deg`
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_transpose`,
`TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_transpose`), and for the reversed
complex `TauCeti.NovikovSeries.reverseMatrix D`, which also reverses the exponents and the periods
(`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_reverseMatrix`). Both are cases of one
statement about index-graded matrices whose parity matrix is the transpose of the image of that of
`D` under a ring homomorphism
(`signRefinedParityComplexTorsion_eq_componentwiseInv_of_parityMatrix_eq_transpose`).

Without the transpose, the sign-refined parity torsion is natural: a ring homomorphism of Novikov
rings on `ker ψ` carrying the parity matrix of `D` entrywise to that of `D'`, together with a
compatible map of reduced Artinian algebras, carries the sign-refined parity torsion of `D` to that
of `D'` (`TauCeti.NovikovSeries.map_signRefinedParityComplexTorsion_of_parityMatrix_eq`), as it
does the parity torsion (`TauCeti.NovikovSeries.map_parityComplexTorsion_of_parityMatrix_eq`).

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

When the degrees of the generators lie in the fundamental interval `[0, ψ g)`, replacing `g` by
`g + k₀`, with `k₀ ∈ ker ψ`, keeps the ranks of the differentials of the parity complex in every
residue field of `Q`. So it multiplies the sign-refined parity torsion in each residue field by the
same power of the image of `e^(k₀)` as the parity torsion, with no sign
(`TauCeti.NovikovSeries.exists_mk_signRefinedParityComplexTorsion_add_ker`).

## Main definitions

* `TauCeti.NovikovSeries.signRefinedParityComplexTorsion`: the sign-refined parity torsion.
* `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass`: its class modulo signed deck
  monomials.

## Main results

* `TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_eq_mul`,
  `TauCeti.NovikovSeries.mk_signRefinedParityComplexTorsion_eq_zero_iff`: comparison with the parity
  torsion.
* `TauCeti.NovikovSeries.mk_componentwiseSignRefinedParityTorsion_parityComplex_reindex`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_submatrix`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_diagonal_mul_mul_diagonal`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_orientationChange`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_eq_of_parityMatrix_apply_eq`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_neg_generator`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_shift_of_even`: independence of the
  enumeration, order, reference lifts and orientations of the generators, of the sign of `g`, and
  of an even shift of the degrees.
* `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_shift_of_odd`: an odd shift of the
  degrees takes the componentwise inverse of the class.
* `signRefinedParityComplexTorsion_eq_componentwiseInv_of_parityMatrix_eq_transpose`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsion_transpose`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsionClass_transpose`,
  `TauCeti.NovikovSeries.signRefinedParityComplexTorsion_reverseMatrix`: the dual and the reversed
  complexes have the componentwise inverse sign-refined torsion.
* `TauCeti.NovikovSeries.map_signRefinedParityComplexTorsion_of_parityMatrix_eq`: naturality in
  ring homomorphisms of the Novikov rings on `ker ψ`.
* `TauCeti.NovikovSeries.exists_mk_signRefinedParityComplexTorsion_add_ker`: replacing `g` by
  `g + k₀` multiplies each residue component by a power of the image of `e^(k₀)`.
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
* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3 (the torsion of the dual
  complex).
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
        (parityMatrix_mul_self_eq_zero hg hD hDD) (algebraMap _ Q) _ :=
  (gradedMatrixSignRefinedTorsionClass_eq_mk fun _ ↦ Fintype.equivFin _).symm

/-- **Independence of the enumeration of the generators.** In the bases of generators of each parity
enumerated in any order, the componentwise sign-refined torsion of the parity complex has the
sign-refined parity torsion class. -/
theorem mk_componentwiseSignRefinedParityTorsion_parityComplex_reindex {n : ZMod 2 → ℕ}
    (e : ∀ a, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n a)) :
    TauCeti.TorsionClass.mk _
        ((parityComplex ψ g deg D hg hψ hD hDD).componentwiseSignRefinedParityTorsion
          (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (e a)) (algebraMap _ Q)) =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  rw [signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass,
    gradedMatrixSignRefinedTorsionClass_eq_mk e]

/-- **Rescaling by signed deck monomials.** If the degrees `deg'` and `deg` have the same parities
and the parity matrix of `D'` is obtained from that of `D` by rescaling each generator `i` by the
signed deck monomial `ε i e^(s i)`, then `D'` and `D` have the same sign-refined parity torsion
class. -/
theorem signRefinedParityComplexTorsionClass_eq_of_parityMatrix_apply_eq {g' : H} {deg' : ι → ℤ}
    {D' : Matrix ι ι (NovikovSeries R H N)} {hg' : ∀ h, ψ g' ∣ ψ h}
    {hD' : ∀ i k, D' i k ∈ gradeBy R N ψ (deg' i + 1 - deg' k)} {hDD' : D' * D' = 0}
    (hdeg : ∀ i, (deg' i : ZMod 2) = deg i) (ε : ι → ℤˣ) (s : ι → ψ.ker)
    (hP : ∀ i k, parityMatrix ψ g' deg' D' i k = ((ε i * ε k : ℤˣ) : ℤ) •
      (single (s i) 1 * parityMatrix ψ g deg D i k * single (-s k) 1)) :
    signRefinedParityComplexTorsionClass ψ g' deg' D' hg' hψ hD' hDD' Q =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  obtain ⟨u, hu, hm⟩ := exists_units_parityMatrix_eq_mul_mul ψ Q ε s hP
  rw [signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass,
    signRefinedParityComplexTorsionClass_eq_gradedMatrixSignRefinedTorsionClass]
  exact gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul hdeg u hu hm

/-- **Independence of the reference lifts.** Moving the reference lift of each generator `i` by the
deck transformation `s i`, which conjugates `D` by the diagonal monomials `e^(s i)` and moves the
degrees by `ψ (s i)`, does not change the sign-refined parity torsion class. -/
theorem signRefinedParityComplexTorsionClass_diagonal_mul_mul_diagonal [DecidableEq ι]
    (s : ι → H) :
    signRefinedParityComplexTorsionClass ψ g (fun i ↦ deg i + ψ (s i))
        (diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1)
        hg hψ (diagonal_mul_mul_diagonal_mem_gradeBy ψ s hD)
        (diagonal_mul_mul_diagonal_mul_self_eq_zero s hDD) Q =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q :=
  -- The parity matrix is conjugated by the diagonal deck monomials `e^(ρ (s i))` of `ker ψ`.
  signRefinedParityComplexTorsionClass_eq_of_parityMatrix_apply_eq ψ hg hψ hD hDD Q
    (intCast_add_eq_intCast_of_even ψ hψ s) 1 (fun i ↦ ψ.kerRetraction g hg (s i)) fun i k ↦ by
      rw [parityMatrix_diagonal_mul_mul_diagonal ψ hg s, mul_diagonal, diagonal_mul]
      simp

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
both parity complexes are built on the same parity matrix. -/
theorem signRefinedParityComplexTorsion_neg_generator (hg' : ∀ h, ψ (-g) ∣ ψ h) :
    signRefinedParityComplexTorsion ψ (-g) deg D hg' hψ hD hDD Q =
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q := by
  rw [signRefinedParityComplexTorsion_def, signRefinedParityComplexTorsion_def]
  exact componentwiseSignRefinedParityTorsion_gradedMatrixComplex_congr rfl
    (parityMatrix_neg_generator ψ g deg D)

/-- Replacing the deck transformation `g` by `-g` does not change the sign-refined parity torsion
class. -/
theorem signRefinedParityComplexTorsionClass_neg_generator (hg' : ∀ h, ψ (-g) ∣ ψ h) :
    signRefinedParityComplexTorsionClass ψ (-g) deg D hg' hψ hD hDD Q =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  rw [signRefinedParityComplexTorsionClass_def, signRefinedParityComplexTorsionClass_def,
    signRefinedParityComplexTorsion_neg_generator ψ hg hψ hD hDD Q hg']

/-- **The sign-refined parity torsion class under an even shift.** Shifting the degrees of all
generators by an even integer `k` keeps their parities and the parity matrix, so it does not change
the sign-refined parity torsion class. -/
theorem signRefinedParityComplexTorsionClass_shift_of_even {k : ℤ} (hk : Even k)
    {hD' : ∀ i k', D i k' ∈ gradeBy R N ψ (deg i + k + 1 - (deg k' + k))} :
    signRefinedParityComplexTorsionClass ψ g (fun i ↦ deg i + k) D hg hψ hD' hDD Q =
      signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q :=
  signRefinedParityComplexTorsionClass_eq_of_parityMatrix_apply_eq ψ hg hψ hD hDD Q
    (fun i ↦ by rw [Int.cast_add, (ZMod.intCast_eq_zero_iff_even).2 hk, add_zero]) 1 0
    fun i k' ↦ by
      rw [parityMatrix_add_const]
      simp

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

/-! ### The dual and the reversed complexes -/

/-- **A transposed parity matrix, sign-refined.** Let `D'` be an index-graded matrix for an index
character `ψ'` and degrees `deg'` of the same parities as `deg`, whose parity matrix is the
transpose of the image of the parity matrix of `D` under a ring homomorphism `h` between the
Novikov series on the kernels. If `Q` is an algebra over both rings, compatibly with `h`, then the
sign-refined parity torsion of `D'` is the componentwise inverse of that of `D`, with no sign: the
components on which the parity complex is acyclic are inverted, and the others stay `0`. -/
theorem signRefinedParityComplexTorsion_eq_componentwiseInv_of_parityMatrix_eq_transpose
    {N' : H →+ ℝ} {ψ' : H →+ ℤ} {deg' : ι → ℤ} {D' : Matrix ι ι (NovikovSeries R H N')}
    {hg' : ∀ h, ψ' g ∣ ψ' h} {hψ' : ∀ h, Even (ψ' h)}
    {hD' : ∀ i k, D' i k ∈ gradeBy R N' ψ' (deg' i + 1 - deg' k)} {hDD' : D' * D' = 0}
    (hdeg : ∀ i, (deg' i : ZMod 2) = deg i)
    (h : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype) →+*
      NovikovSeries R ψ'.ker (N'.comp ψ'.ker.subtype))
    (hM : parityMatrix ψ' g deg' D' = ((parityMatrix ψ g deg D).map h)ᵀ)
    [Algebra (NovikovSeries R ψ'.ker (N'.comp ψ'.ker.subtype)) Q]
    (hQ : ∀ a, algebraMap _ Q (h a) = algebraMap _ Q a) :
    signRefinedParityComplexTorsion ψ' g deg' D' hg' hψ' hD' hDD' Q =
      IsArtinianRing.componentwiseInv
        (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q) := by
  have hP := intCast_deg_eq_add_one_of_parityMatrix_ne_zero (g := g) hψ hD
  have hPP := parityMatrix_mul_self_eq_zero hg hD hDD
  rw [signRefinedParityComplexTorsion_def, signRefinedParityComplexTorsion_def,
    componentwiseSignRefinedParityTorsion_gradedMatrixComplex_congr (funext hdeg) hM
      (hD := gradedMatrix_degree_transpose (gradedMatrix_degree_map hP (map_zero _)))
      (hDD := by rw [← transpose_mul, gradedMatrix_map_mul_map_eq_zero hPP, transpose_zero]),
    componentwiseSignRefinedParityTorsion_gradedMatrixComplex_transpose h (hD := hP)
      (hDD := hPP)]
  congr 2
  exact RingHom.ext hQ

/-- **The sign-refined torsion of the dual complex.** The sign-refined parity torsion of the
transpose of `D`, with the degrees `-deg`, is the componentwise inverse of that of `D`, with no
sign. -/
theorem signRefinedParityComplexTorsion_transpose
    {hD' : ∀ i k, Dᵀ i k ∈ gradeBy R N ψ (-deg i + 1 - -deg k)} {hDD' : Dᵀ * Dᵀ = 0} :
    signRefinedParityComplexTorsion ψ g (fun i ↦ -deg i) Dᵀ hg hψ hD' hDD' Q =
      IsArtinianRing.componentwiseInv
        (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q) :=
  signRefinedParityComplexTorsion_eq_componentwiseInv_of_parityMatrix_eq_transpose ψ hg hψ hD hDD
    Q (fun _ ↦ by simp) (RingHom.id _)
    (by rw [parityMatrix_transpose, RingHom.coe_id, Matrix.map_id]) fun _ ↦ rfl

/-- **The sign-refined torsion class of the dual complex.** The sign-refined parity torsion class
of the transpose of `D`, with the degrees `-deg`, is the componentwise inverse of that of `D`. -/
theorem signRefinedParityComplexTorsionClass_transpose
    {hD' : ∀ i k, Dᵀ i k ∈ gradeBy R N ψ (-deg i + 1 - -deg k)} {hDD' : Dᵀ * Dᵀ = 0} :
    signRefinedParityComplexTorsionClass ψ g (fun i ↦ -deg i) Dᵀ hg hψ hD' hDD' Q =
      TauCeti.TorsionClass.componentwiseInv _
        (signRefinedParityComplexTorsionClass ψ g deg D hg hψ hD hDD Q) := by
  rw [signRefinedParityComplexTorsionClass_def, signRefinedParityComplexTorsionClass_def,
    signRefinedParityComplexTorsion_transpose ψ hg hψ hD hDD Q,
    TauCeti.TorsionClass.componentwiseInv_mk]

/-- **The sign-refined torsion of the reversed complex.** Let `Q` be a reduced Artinian algebra
over the Novikov series of `ker ψ` and over those of `ker (-ψ)` with the reversed periods,
compatibly with the reversal `e^k ↦ e^(-k)` between them (`TauCeti.NovikovSeries.kerReverse`).
Then the sign-refined parity torsion of the reversed matrix of `D`, for the index character `-ψ`
and the degrees `-deg`, is the componentwise inverse of that of `D`, with no sign. -/
theorem signRefinedParityComplexTorsion_reverseMatrix {hg' : ∀ h, (-ψ) g ∣ (-ψ) h}
    {hψ' : ∀ h, Even ((-ψ) h)}
    {hD' : ∀ i k, reverseMatrix D i k ∈ gradeBy R (-N) (-ψ) (-deg i + 1 - -deg k)}
    {hDD' : reverseMatrix D * reverseMatrix D = 0}
    [Algebra (NovikovSeries R (-ψ).ker ((-N).comp (-ψ).ker.subtype)) Q]
    (hQ : ∀ a, algebraMap _ Q (kerReverse R N ψ a) = algebraMap _ Q a) :
    signRefinedParityComplexTorsion (-ψ) g (fun i ↦ -deg i) (reverseMatrix D) hg' hψ' hD' hDD'
        Q =
      IsArtinianRing.componentwiseInv
        (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q) :=
  signRefinedParityComplexTorsion_eq_componentwiseInv_of_parityMatrix_eq_transpose ψ hg hψ hD hDD
    Q (fun _ ↦ by simp) _ (parityMatrix_reverseMatrix ψ g deg D) hQ

/-! ### Naturality in the Novikov ring -/

section Naturality

variable {Q} {S : Type*} [CommRing S] {N' : H →+ ℝ} {D' : Matrix ι ι (NovikovSeries S H N')}
  {hD' : ∀ i k, D' i k ∈ gradeBy S N' ψ (deg i + 1 - deg k)} {hDD' : D' * D' = 0}
  {Q' : Type*} [CommRing Q'] [IsArtinianRing Q'] [IsReduced Q']
  [Algebra (NovikovSeries S ψ.ker (N'.comp ψ.ker.subtype)) Q']

/-- **Naturality of the sign-refined parity torsion.** Let
`Θ : Nov(R, K, N|K) →+* Nov(S, K, N'|K)` be a ring homomorphism carrying the parity matrix of `D`
entrywise to the parity matrix of `D'`, for the same generators and degrees. Then a ring
homomorphism `φ : Q →+* Q'` between reduced Artinian algebras over the two rings, compatible with
`Θ`, sends the sign-refined parity torsion of `D` to the sign-refined parity torsion of `D'`. -/
theorem map_signRefinedParityComplexTorsion_of_parityMatrix_eq
    (Θ : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype) →+*
      NovikovSeries S ψ.ker (N'.comp ψ.ker.subtype))
    (hΘ : parityMatrix ψ g deg D' = (parityMatrix ψ g deg D).map Θ) (φ : Q →+* Q')
    (hφ : φ.comp (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) =
      (algebraMap (NovikovSeries S ψ.ker (N'.comp ψ.ker.subtype)) Q').comp Θ) :
    φ (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q) =
      signRefinedParityComplexTorsion ψ g deg D' hg hψ hD' hDD' Q' := by
  rw [signRefinedParityComplexTorsion_def, signRefinedParityComplexTorsion_def,
    map_componentwiseSignRefinedParityTorsion, hφ]
  -- In the same bases of generators, the differentials of the parity complex of `D'` are those of
  -- the parity complex of `D` with `Θ` applied to their entries.
  refine (componentwiseSignRefinedParityTorsion_eq_of_toMatrix_eq _ (fun a b ↦ ?_) _).symm
  refine Matrix.ext fun r s ↦ ?_
  rw [toMatrix_gradedMatrixComplex_d_reindex_apply (fun a ↦ Fintype.equivFin _), map_apply,
    toMatrix_gradedMatrixComplex_d_reindex_apply (fun a ↦ Fintype.equivFin _), hΘ, map_apply]

end Naturality

/-! ### Changing the generator -/

-- The sign-refined torsions are compared in the residue fields of `Q`.
attribute [local instance] Ideal.Quotient.field in
/-- **Changing the generator `g` by an element of `ker ψ`.** Let the degrees of the generators lie
in the fundamental interval `[0, ψ g)`. Replacing `g` by `g + k₀`, with `k₀ ∈ ker ψ`, multiplies the
sign-refined parity torsion in each residue field `Q ⧸ m` of `Q` by a power of the image of
`e^(k₀)`, as it does the parity torsion
(`TauCeti.NovikovSeries.exists_mk_parityComplexTorsion_add_ker`), with no additional sign: there
the change rescales the sources of one differential by units
(`TauCeti.NovikovSeries.exists_toMatrix_matrixBaseChange_parityComplex_add_ker`), which keeps the
ranks of the differentials. -/
theorem exists_mk_signRefinedParityComplexTorsion_add_ker (hdeg : ∀ i, deg i ∈ Set.Ico 0 (ψ g))
    (k₀ : ψ.ker) (hg' : ∀ h, ψ (g + k₀) ∣ ψ h) (m : MaximalSpectrum Q) :
    ∃ r : ℕ, Ideal.Quotient.mk m.asIdeal
        (signRefinedParityComplexTorsion ψ (g + k₀) deg D hg' hψ hD hDD Q) =
      Ideal.Quotient.mk m.asIdeal (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q
        (single k₀ 1)) ^ r *
        Ideal.Quotient.mk m.asIdeal (signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q) := by
  obtain ⟨w, h₀₁, h₁₀, hw⟩ :=
    exists_toMatrix_matrixBaseChange_parityComplex_add_ker ψ hg hψ hD hDD Q hdeg k₀ hg' m
  obtain ⟨J, hJ⟩ := exists_signRefinedParityTorsion_eq_inv_prod_mul_of_toMatrix_eq_mul_diagonal
    h₀₁ h₁₀
  obtain ⟨r, hr⟩ := hw J
  refine ⟨r, ?_⟩
  rw [signRefinedParityComplexTorsion_def, signRefinedParityComplexTorsion_def,
    mk_componentwiseSignRefinedParityTorsion, mk_componentwiseSignRefinedParityTorsion, hJ, hr]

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
