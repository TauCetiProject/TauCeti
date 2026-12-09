/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.GradedMatrix
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.HomotopyEquiv
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Basic
public import TauCeti.RingTheory.NovikovSeries.TorsionClass
import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Rescale

/-!
# The torsion of the finite parity complex of an index-graded Novikov matrix

Let `D` be an index-graded matrix of Novikov series on the deck group `H`, for an even index
character `ψ : H →+ ℤ` and a deck transformation `g` whose index divides every index, with
`D * D = 0`, and let `parityComplex ψ g deg D` be its finite based parity complex over the Novikov
series `Λ = Nov(R, K, N|K)` on the kernel `K = ker ψ`
(`TauCeti.NovikovSeries.parityComplex`). Its torsion is read in a reduced Artinian `Λ`-algebra
`Q`, the finite product of its residue fields, such as the total ring of fractions of `Λ` when `R`
is a domain, `H` is finitely generated (so that `K` is) and that ring is reduced
(`TauCeti.NovikovSeries.isArtinianRing_of_isFractionRing`).
The **parity torsion** (`TauCeti.NovikovSeries.parityComplexTorsion`) is the componentwise torsion
of the parity complex in the bases of generators of each parity, enumerated in a fixed order: its
component in each residue field of `Q` is the torsion of the base change of the parity complex to
that field when this base change is acyclic, and `0` otherwise
(`HomologicalComplex.componentwiseParityTorsion`). It lives in the whole of `Q`, not in its units,
so the zero components, at residue fields where the base change is not acyclic, are kept beside
the nonzero ones.

The parity complex depends on choices that change its bases by signs and deck monomials of `K`,
so its torsion is well defined as a class modulo signed deck monomials
(`TauCeti.NovikovSeries.parityComplexTorsionClass`, in `TauCeti.NovikovSeries.TorsionClass`).
It is the torsion class of the parity matrix as a graded matrix (`TauCeti.gradedMatrixTorsionClass`,
`TauCeti.NovikovSeries.parityComplexTorsionClass_eq_gradedMatrixTorsionClass`). If the parity
matrix of `D'` is obtained from that of `D` by rescaling each generator `i` by a signed deck
monomial `±e^(s i)` of `K`, with degrees of the same parities, `D'` and `D` have the same class
(`TauCeti.NovikovSeries.parityComplexTorsionClass_eq_of_parityMatrix_apply_eq`): such a rescaling is
the conjugation of the parity matrix by units of trivial class
(`TauCeti.NovikovSeries.exists_units_parityMatrix_eq_mul_mul`).
This class does not change under

* the enumeration of the generators of each parity
  (`TauCeti.NovikovSeries.mk_componentwiseParityTorsion_parityComplex_reindex`) or the order of
  all generators (`TauCeti.NovikovSeries.parityComplexTorsionClass_submatrix`), which only permute
  the bases;
* the reference lifts of the generators
  (`TauCeti.NovikovSeries.parityComplexTorsionClass_diagonal_mul_mul_diagonal`): moving the lift
  of each generator `i` by a deck transformation `s i` multiplies its basis vector by the deck
  monomial `e^(ρ (s i))` of `K`, for the retraction `ρ` of `H` onto `K` along `g`
  (`TauCeti.NovikovSeries.parityComplexLiftChangeIso`);
* reversing the orientations of some generators (`Matrix.orientationChange`,
  `TauCeti.NovikovSeries.parityComplexTorsionClass_orientationChange`), which rescales them by
  signs;
* replacing `g` by `-g`, which does not change the torsion itself
  (`TauCeti.NovikovSeries.parityComplexTorsion_neg_generator`,
  `TauCeti.NovikovSeries.parityComplexTorsionClass_neg_generator`);
* shifting the degrees of all generators by an even integer
  (`TauCeti.NovikovSeries.parityComplexTorsionClass_shift_of_even`).

Replacing `g` by `g + k₀`, with `k₀ ∈ ker ψ`, is not a rescaling of the generators. When the
degrees lie in the fundamental interval `[0, ψ g)`, it multiplies the rows of the parity matrix at
the generators of degree `ψ g - 1` by `e^(-k₀)`, and in each residue field of `Q` it multiplies the
torsion by a power of the image of `e^(k₀)`, with an exponent computed in that residue field
(`TauCeti.NovikovSeries.exists_mk_parityComplexTorsion_add_ker`). This follows from the effect on
the torsion of a two-periodic complex of rescaling the sources of one differential
(`HomologicalComplex.exists_parityTorsion_eq_inv_prod_mul_of_toMatrix_eq_mul_diagonal`), applied
in each residue field to the rescaling of
`TauCeti.NovikovSeries.exists_toMatrix_matrixBaseChange_parityComplex_add_ker`.

Shifting the degrees of all generators by an odd integer exchanges the even and odd generators,
and replaces the class by its componentwise inverse, which inverts each nonzero field component and
keeps the zero ones (`TauCeti.NovikovSeries.parityComplexTorsionClass_shift_of_odd`). The parity
complex of the shifted degrees is the shift of the parity complex up to the sign `(-1) ^ k` of the
shifted differentials, which rescaling the generators of odd degree absorbs.

Two checks pin the normalization. Without generators the parity complex is zero, which is acyclic
with torsion `1` (`TauCeti.NovikovSeries.parityComplexTorsion_of_isEmpty`). With at least one
generator and the zero differential, as for the single constant section of the zero-dimensional
model, no base change is acyclic and the torsion is `0`
(`TauCeti.NovikovSeries.parityComplexTorsion_zero`); this is not the zero complex. More generally,
an acyclic complex over a field has even and odd terms of the same dimension, so the torsion is `0`
whenever the numbers of even and odd generators differ
(`TauCeti.NovikovSeries.parityComplexTorsion_eq_zero_of_card_ne`).

Which components vanish is a homotopy invariant. If the parity complexes of `D` and `D'` are
homotopy equivalent, as those before and after a bifurcation of a regular homotopy are, their
parity torsions vanish in the same residue fields of `Q`
(`TauCeti.NovikovSeries.mk_parityComplexTorsion_eq_zero_iff_of_homotopyEquiv`). So an identity
`τ ζ = τ' ζ'` between products with the two parity torsions only has to be checked in the
components where the complexes are acyclic
(`TauCeti.NovikovSeries.parityComplexTorsion_mul_eq_of_homotopyEquiv`).

The parity torsion is natural in ring homomorphisms `Θ` of the Novikov rings on `ker ψ` that carry
one parity matrix entrywise to another
(`TauCeti.NovikovSeries.map_parityComplexTorsion_of_parityMatrix_eq`): a map of reduced Artinian
algebras compatible with `Θ` sends the one parity torsion to the other, since the two parity
complexes have the same bases of generators.

## Main definitions

* `TauCeti.NovikovSeries.parityComplexTorsion`: the componentwise torsion of the parity complex.
* `TauCeti.NovikovSeries.parityComplexTorsionClass`: its class modulo signed deck monomials.

## Main results

* `TauCeti.NovikovSeries.mk_componentwiseParityTorsion_parityComplex_reindex`,
  `TauCeti.NovikovSeries.parityComplexTorsionClass_submatrix`: independence of the enumeration and
  of the order of the generators.
* `TauCeti.NovikovSeries.parityComplexTorsionClass_eq_gradedMatrixTorsionClass`: the class is the
  torsion class of the parity matrix as a graded matrix.
* `TauCeti.NovikovSeries.parityComplexTorsionClass_eq_of_parityMatrix_apply_eq`: rescaling the
  generators by signed deck monomials does not change the class.
* `TauCeti.NovikovSeries.parityComplexTorsionClass_diagonal_mul_mul_diagonal`,
  `TauCeti.NovikovSeries.parityComplexTorsionClass_orientationChange`: independence of the
  reference lifts and of the orientations.
* `TauCeti.NovikovSeries.parityComplexTorsion_neg_generator`,
  `TauCeti.NovikovSeries.parityComplexTorsionClass_neg_generator`: independence of the sign of `g`.
* `TauCeti.NovikovSeries.exists_mk_parityComplexTorsion_add_ker`: replacing `g` by `g + k₀`
  multiplies each residue component of the torsion by a power of the image of `e^(k₀)`.
* `TauCeti.NovikovSeries.exists_toMatrix_matrixBaseChange_parityComplex_add_ker`: in each residue
  field, replacing `g` by `g + k₀` rescales the sources of the odd-to-even differential by units.
* `TauCeti.NovikovSeries.parityComplexTorsionClass_shift_of_even`,
  `TauCeti.NovikovSeries.parityComplexTorsionClass_shift_of_odd`: the class under a shift of the
  degrees.
* `TauCeti.NovikovSeries.parityComplexTorsion_of_isEmpty`,
  `TauCeti.NovikovSeries.parityComplexTorsionClass_of_isEmpty`,
  `TauCeti.NovikovSeries.parityComplexTorsion_zero`: the torsion without generators and with the
  zero differential.
* `TauCeti.NovikovSeries.parityComplexTorsion_eq_zero_of_card_ne`,
  `TauCeti.NovikovSeries.parityComplexTorsionClass_eq_zero_of_card_ne`: the torsion is `0` when the
  numbers of even and odd generators differ.
* `TauCeti.NovikovSeries.mk_parityComplexTorsion_eq_zero_iff_of_homotopyEquiv`,
  `TauCeti.NovikovSeries.parityComplexTorsion_mul_eq_of_homotopyEquiv`: homotopy equivalent parity
  complexes have parity torsions vanishing in the same components, and products with them are
  determined by the acyclic components.
* `TauCeti.NovikovSeries.map_parityComplexTorsion_of_parityMatrix_eq`: naturality of the parity
  torsion in ring homomorphisms carrying one parity matrix to another.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2 (torsion in the total ring of fractions, modulo signed deck monomials).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2 (the two-periodic Floer–Novikov complex and its torsion).
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2.
* V. Turaev, *Introduction to Combinatorial Torsions*, Birkhäuser 2001, Chapter I.
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

attribute [local instance] Ideal.Quotient.field

open CategoryTheory Matrix Module HomologicalComplex

universe v

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ)
  {ι : Type v} [Fintype ι] {g : H} {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)}
  (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)
  (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]

variable (g deg D) in
/-- The **parity torsion** of an index-graded Novikov matrix `D`: the componentwise torsion, in the
reduced Artinian `Λ`-algebra `Q`, of its finite based parity complex over the Novikov series `Λ` on
`ker ψ`, in the bases of generators of each parity enumerated by `Fintype.equivFin`. Its component
in a residue field of `Q` is `0` exactly when the base change of the parity complex to that field
is not acyclic. -/
def parityComplexTorsion : Q :=
  (parityComplex ψ g deg D hg hψ hD hDD).componentwiseParityTorsion
    (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _)) (algebraMap _ Q)

variable (g deg D) in
/-- The class of the parity torsion modulo signed deck monomials of `ker ψ`: the invariant of the
parity complex that does not depend on the order of the generators and their reference lifts. -/
def parityComplexTorsionClass : TorsionClass R (N.comp ψ.ker.subtype) Q :=
  TauCeti.TorsionClass.mk _ (parityComplexTorsion ψ g deg D hg hψ hD hDD Q)

/-- The parity torsion is the componentwise torsion of the parity complex in its bases of
generators. -/
theorem parityComplexTorsion_def :
    parityComplexTorsion ψ g deg D hg hψ hD hDD Q =
      (parityComplex ψ g deg D hg hψ hD hDD).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
        (algebraMap _ Q) :=
  (rfl)

/-- The parity torsion class is the class of the parity torsion. -/
theorem parityComplexTorsionClass_def :
    parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q =
      TauCeti.TorsionClass.mk _ (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) :=
  (rfl)

/-- The parity torsion class is the torsion class of the parity matrix of `D` as a graded matrix
(`TauCeti.gradedMatrixTorsionClass`), graded by the parities of the degrees. -/
theorem parityComplexTorsionClass_eq_gradedMatrixTorsionClass :
    parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q =
      gradedMatrixTorsionClass (fun i ↦ (deg i : ZMod 2)) (parityMatrix ψ g deg D)
        (intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD)
        (parityMatrix_mul_self_eq_zero hg hD hDD) (algebraMap _ Q) _ := by
  rw [gradedMatrixTorsionClass_eq_mk fun a ↦ Fintype.equivFin _]
  rfl

/-- **Independence of the enumeration of the generators.** In the bases of generators of each parity
enumerated in any order, the componentwise torsion of the parity complex has the parity torsion
class. -/
theorem mk_componentwiseParityTorsion_parityComplex_reindex {n : ZMod 2 → ℕ}
    (e : ∀ a, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n a)) :
    TauCeti.TorsionClass.mk _ ((parityComplex ψ g deg D hg hψ hD hDD).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (e a)) (algebraMap _ Q)) =
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  rw [parityComplexTorsionClass_def]
  refine (TauCeti.TorsionClass.mk_componentwiseParityTorsion_eq_of_iso
    (m := AddMonoidAlgebra.deckUnitsHom R ofAddMonoidAlgebra) (fun _ ↦ Units.ext (by simp))
    (Iso.refl _)
    (fun a ↦ (e a).symm.trans (Fintype.equivFin _)) (u := fun _ _ ↦ 1)
    (fun _ _ ↦ one_mem _) fun a j ↦ ?_).symm
  simp

section LiftChange

variable [DecidableEq ι] (s : ι → H)

/-- **Independence of the reference lifts.** Moving the reference lift of each generator `i` by the
deck transformation `s i`, which conjugates `D` by the diagonal monomials `e^(s i)` and moves the
degrees by `ψ (s i)`, does not change the parity torsion class. -/
theorem parityComplexTorsionClass_diagonal_mul_mul_diagonal :
    parityComplexTorsionClass ψ g (fun i ↦ deg i + ψ (s i))
        (diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1)
        hg hψ (diagonal_mul_mul_diagonal_mem_gradeBy ψ s hD)
        (diagonal_mul_mul_diagonal_mul_self_eq_zero s hDD) Q =
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  rw [parityComplexTorsionClass_def, parityComplexTorsionClass_def]
  refine (TauCeti.TorsionClass.mk_componentwiseParityTorsion_eq_of_iso
    (m := AddMonoidAlgebra.deckUnitsHom R ofAddMonoidAlgebra) (fun _ ↦ Units.ext (by simp))
    (parityComplexLiftChangeIso ψ hg hψ hD hDD s)
    (fun a ↦ (Fintype.equivFin {i // ((deg i + ψ (s i) : ℤ) : ZMod 2) = a}).symm.trans
      ((Equiv.subtypeEquivRight fun i ↦ by
        rw [intCast_add_eq_intCast_of_even ψ hψ s i]).trans (Fintype.equivFin _)))
    (u := fun a j ↦ AddMonoidAlgebra.deckUnitsHom R ofAddMonoidAlgebra
      (Multiplicative.ofAdd (ψ.kerRetraction g hg
        (s ((Fintype.equivFin {i // ((deg i + ψ (s i) : ℤ) : ZMod 2) = a}).symm j)))))
    (fun _ _ ↦ (mem_signedMonomialSubgroup _ _).2 ⟨_, Or.inl rfl⟩) fun a j ↦ ?_).symm
  simp [ofAddMonoidAlgebra_single]
  -- Both sides take the basis vector of the same generator: `Equiv.subtypeEquivRight` keeps it.
  rfl

end LiftChange

section Rescaling

omit [Fintype ι] [IsArtinianRing Q] [IsReduced Q] in
/-- **Signed deck monomials as units.** If the parity matrix of `D'` is obtained from that of `D` by
rescaling each generator `i` by the signed deck monomial `ε i e^(s i)` of `ker ψ`, then it is the
conjugate of the parity matrix of `D` by units of the Novikov series on `ker ψ` whose images in `Q`
have trivial classes modulo signed deck monomials. -/
theorem exists_units_parityMatrix_eq_mul_mul {g' : H} {deg' : ι → ℤ}
    {D' : Matrix ι ι (NovikovSeries R H N)} (ε : ι → ℤˣ) (s : ι → ψ.ker)
    (hP : ∀ i k, parityMatrix ψ g' deg' D' i k = ((ε i * ε k : ℤˣ) : ℤ) •
      (single (s i) 1 * parityMatrix ψ g deg D i k * single (-s k) 1)) :
    ∃ u : ι → (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ,
      (∀ i k, parityMatrix ψ g' deg' D' i k = u i * parityMatrix ψ g deg D i k * ↑(u k)⁻¹) ∧
      ∀ i, (TauCeti.TorsionClass.mk _
        (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q (u i)) :
        TorsionClass R (N.comp ψ.ker.subtype) Q) = 1 := by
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
  refine ⟨u, fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [hP, hu, hu', zsmul_eq_mul, Units.val_mul, Int.cast_mul]
    ring
  · rw [hu, _root_.map_mul, _root_.map_mul,
      map_intCast (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q),
      TauCeti.TorsionClass.mk_intCast_units, one_mul]
    simpa using TauCeti.TorsionClass.mk_monomial
      (AddMonoidAlgebra.deckUnitsHom R ((algebraMap _ Q).comp ofAddMonoidAlgebra))
      (Multiplicative.ofAdd (s i))

/-- **Rescaling by signed deck monomials.** If the degrees `deg'` and `deg` have the same parities
and the parity matrix of `D'` is obtained from that of `D` by rescaling each generator `i` by the
signed deck monomial `ε i e^(s i)`, then `D'` and `D` have the same parity torsion class. -/
theorem parityComplexTorsionClass_eq_of_parityMatrix_apply_eq {g' : H} {deg' : ι → ℤ}
    {D' : Matrix ι ι (NovikovSeries R H N)} {hg' : ∀ h, ψ g' ∣ ψ h}
    {hD' : ∀ i k, D' i k ∈ gradeBy R N ψ (deg' i + 1 - deg' k)} {hDD' : D' * D' = 0}
    (hdeg : ∀ i, (deg' i : ZMod 2) = deg i) (ε : ι → ℤˣ) (s : ι → ψ.ker)
    (hP : ∀ i k, parityMatrix ψ g' deg' D' i k = ((ε i * ε k : ℤˣ) : ℤ) •
      (single (s i) 1 * parityMatrix ψ g deg D i k * single (-s k) 1)) :
    parityComplexTorsionClass ψ g' deg' D' hg' hψ hD' hDD' Q =
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  obtain ⟨u, hu, hm⟩ := exists_units_parityMatrix_eq_mul_mul ψ Q ε s hP
  rw [parityComplexTorsionClass_eq_gradedMatrixTorsionClass,
    parityComplexTorsionClass_eq_gradedMatrixTorsionClass]
  exact gradedMatrixTorsionClass_eq_of_apply_eq_mul_mul hdeg u hu hm

/-- **Independence of the orientations.** Reversing the orientations of the generators `i` with
`ε i = -1` does not change the parity torsion class. -/
theorem parityComplexTorsionClass_orientationChange (ε : ι → ℤˣ) :
    parityComplexTorsionClass ψ g deg (D.orientationChange ε) hg hψ
        (orientationChange_mem_gradeBy ψ hD ε) (orientationChange_mul_self_eq_zero hDD ε) Q =
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  simp only [parityComplexTorsionClass_eq_gradedMatrixTorsionClass,
    parityMatrix_orientationChange]
  exact gradedMatrixTorsionClass_orientationChange ε

end Rescaling

section Reorder

/-- **Independence of the order of the generators.** Reordering the generators along a bijection
`σ`, which reindexes `D` and the degrees, does not change the parity torsion class. -/
theorem parityComplexTorsionClass_submatrix {κ : Type*} [Fintype κ] (σ : κ ≃ ι)
    {hD' : ∀ i k, D.submatrix σ σ i k ∈ gradeBy R N ψ ((deg ∘ σ) i + 1 - (deg ∘ σ) k)}
    {hDD' : D.submatrix σ σ * D.submatrix σ σ = 0} :
    parityComplexTorsionClass ψ g (deg ∘ σ) (D.submatrix σ σ) hg hψ hD' hDD' Q =
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  simp only [parityComplexTorsionClass_eq_gradedMatrixTorsionClass, parityMatrix_submatrix]
  exact gradedMatrixTorsionClass_submatrix (e := fun i ↦ (deg i : ZMod 2)) σ

end Reorder

section Generator

/-- Replacing the deck transformation `g` by `-g` does not change the parity torsion. -/
theorem parityComplexTorsion_neg_generator (hg' : ∀ h, ψ (-g) ∣ ψ h) :
    parityComplexTorsion ψ (-g) deg D hg' hψ hD hDD Q =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q := by
  -- The two parity complexes are built on the same parity matrix.
  have key : ∀ (P : Matrix ι ι (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))
      (_ : P = parityMatrix ψ g deg D) (hP₁ : ∀ i k, P i k ≠ 0 → ((deg k : ℤ) : ZMod 2) = deg i + 1)
      (hP₂ : P * P = 0), (gradedMatrixComplex _ P hP₁ hP₂).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
        (algebraMap _ Q) = parityComplexTorsion ψ g deg D hg hψ hD hDD Q := by
    rintro _ rfl _ _
    rw [parityComplexTorsion_def]
  exact key _ (parityMatrix_neg_generator ψ g deg D) _ _

/-- Replacing the deck transformation `g` by `-g` does not change the parity torsion class. -/
theorem parityComplexTorsionClass_neg_generator (hg' : ∀ h, ψ (-g) ∣ ψ h) :
    parityComplexTorsionClass ψ (-g) deg D hg' hψ hD hDD Q =
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  rw [parityComplexTorsionClass_def, parityComplexTorsionClass_def,
    parityComplexTorsion_neg_generator ψ hg hψ hD hDD Q hg']

/-- In coordinates after a base change along `φ`, replacing `g` by `g + k₀`, with `k₀ ∈ ker ψ`,
multiplies the entries of the differentials of the parity complex out of the generators of degree
`ψ g - 1` by the image of `e^(-k₀)`, when the degrees lie in `[0, ψ g)`. -/
private theorem toMatrix_matrixBaseChange_parityComplex_add_ker
    (hdeg : ∀ i, deg i ∈ Set.Ico 0 (ψ g)) (k₀ : ψ.ker) (hg' : ∀ h, ψ (g + k₀) ∣ ψ h) {K : Type*}
    [CommRing K] (φ : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype) →+* K) {n : ZMod 2 → ℕ}
    (σ : ∀ a, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n a)) (a b : ZMod 2) (r : Fin (n b))
    (s : Fin (n a)) :
    LinearMap.toMatrix (matrixBaseChangeBasis _ _ φ a) (matrixBaseChangeBasis _ _ φ b)
        (((parityComplex ψ (g + k₀) deg D hg' hψ hD hDD).matrixBaseChange
          (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (σ a)) φ).d a b).hom r s =
      φ (if deg ((σ a).symm s : ι) = ψ g - 1 then single (-k₀) 1 else 1) *
        LinearMap.toMatrix (matrixBaseChangeBasis _ _ φ a) (matrixBaseChangeBasis _ _ φ b)
          (((parityComplex ψ g deg D hg hψ hD hDD).matrixBaseChange
            (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (σ a)) φ).d a b).hom r s := by
  rw [toMatrix_matrixBaseChange_d, toMatrix_matrixBaseChange_d]
  simp only [Matrix.map_apply, toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun _ ↦ Fin _) σ,
    parityMatrix_add_ker_of_mem_Ico hg hD hdeg, _root_.map_mul]

omit [IsArtinianRing Q] [IsReduced Q] in
/-- **Changing the generator `g` by an element of `ker ψ`, in a residue field.** When the degrees
lie in `[0, ψ g)`, replacing `g` by `g + k₀`, with `k₀ ∈ ker ψ`, keeps the matrix of the
even-to-odd differential of the coordinate base change of the parity complex to a residue field
`Q ⧸ m` of `Q`, and rescales the sources of its odd-to-even differential by units `w j` such that
the inverse of the product of the `w j` over any finite set of indices is a power of the image of
`e^(k₀)`. -/
theorem exists_toMatrix_matrixBaseChange_parityComplex_add_ker
    (hdeg : ∀ i, deg i ∈ Set.Ico 0 (ψ g)) (k₀ : ψ.ker) (hg' : ∀ h, ψ (g + k₀) ∣ ψ h)
    (m : MaximalSpectrum Q) :
    ∃ w : Fin (Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 1}) → (Q ⧸ m.asIdeal)ˣ,
      LinearMap.toMatrix (matrixBaseChangeBasis _ _ _ 0) (matrixBaseChangeBasis _ _ _ 1)
          (((parityComplex ψ (g + k₀) deg D hg' hψ hD hDD).matrixBaseChange
            (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
            ((Ideal.Quotient.mk m.asIdeal).comp (algebraMap _ Q))).d 0 1).hom =
        LinearMap.toMatrix (matrixBaseChangeBasis _ _ _ 0) (matrixBaseChangeBasis _ _ _ 1)
          (((parityComplex ψ g deg D hg hψ hD hDD).matrixBaseChange
            (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
            ((Ideal.Quotient.mk m.asIdeal).comp (algebraMap _ Q))).d 0 1).hom ∧
      LinearMap.toMatrix (matrixBaseChangeBasis _ _ _ 1) (matrixBaseChangeBasis _ _ _ 0)
          (((parityComplex ψ (g + k₀) deg D hg' hψ hD hDD).matrixBaseChange
            (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
            ((Ideal.Quotient.mk m.asIdeal).comp (algebraMap _ Q))).d 1 0).hom =
        LinearMap.toMatrix (matrixBaseChangeBasis _ _ _ 1) (matrixBaseChangeBasis _ _ _ 0)
          (((parityComplex ψ g deg D hg hψ hD hDD).matrixBaseChange
            (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
            ((Ideal.Quotient.mk m.asIdeal).comp (algebraMap _ Q))).d 1 0).hom *
          Matrix.diagonal (fun j ↦ (w j : Q ⧸ m.asIdeal)) ∧
      ∀ J : Finset _, ∃ r : ℕ, (∏ j ∈ J, (w j : Q ⧸ m.asIdeal))⁻¹ =
        Ideal.Quotient.mk m.asIdeal (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q
          (single k₀ 1)) ^ r := by
  classical
  set φ := (Ideal.Quotient.mk m.asIdeal).comp
    (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q)
  -- The image `u` of `e^(-k₀)` in the residue field, a unit with inverse the image of `e^(k₀)`.
  have hu : φ (single (-k₀) 1) * φ (single k₀ 1) = 1 := by
    rw [← _root_.map_mul, single_mul_single, neg_add_cancel, mul_one, single_zero_one,
      _root_.map_one]
  let u : (Q ⧸ m.asIdeal)ˣ := ⟨φ (single (-k₀) 1), φ (single k₀ 1), hu, by rw [mul_comm, hu]⟩
  let σ (a : ZMod 2) := Fintype.equivFin {i // ((deg i : ℤ) : ZMod 2) = a}
  -- An even generator does not have the odd degree `ψ g - 1`.
  have heven (i : {i // ((deg i : ℤ) : ZMod 2) = 0}) : deg (i : ι) ≠ ψ g - 1 := fun h ↦ by
    have hi := i.property
    rw [h, Int.cast_sub, (ZMod.intCast_eq_zero_iff_even).2 (hψ g), Int.cast_one] at hi
    exact absurd hi (by decide)
  refine ⟨fun j ↦ if deg ((σ 1).symm j : ι) = ψ g - 1 then u else 1, ?_, ?_, fun J ↦ ?_⟩
  · -- The even rows of the parity matrix do not change.
    ext r s
    rw [toMatrix_matrixBaseChange_parityComplex_add_ker ψ hg hψ hD hDD hdeg k₀ hg']
    simp only [heven, ↓reduceIte, _root_.map_one, one_mul]
  · -- The odd rows of degree `ψ g - 1` are multiplied by `e^(-k₀)`.
    ext r s
    rw [toMatrix_matrixBaseChange_parityComplex_add_ker ψ hg hψ hD hDD hdeg k₀ hg',
      Matrix.mul_diagonal, mul_comm]
    simp only [u, σ, apply_ite Units.val, apply_ite φ, Units.val_one, _root_.map_one]
  -- The product of the `w j` over `J` is the power of `u` counting the generators of degree
  -- `ψ g - 1` in `J`, and the inverse of `u` is the image of `e^(k₀)`.
  refine ⟨(J.filter fun j ↦ deg ((σ 1).symm j : ι) = ψ g - 1).card, ?_⟩
  simp only [apply_ite Units.val, Units.val_one, Finset.prod_ite, Finset.prod_const, one_pow,
    mul_one]
  rw [← inv_pow, inv_eq_of_mul_eq_one_right hu, RingHom.comp_apply]

/-- **Changing the generator `g` by an element of `ker ψ`.** Let the degrees of the generators lie
in the fundamental interval `[0, ψ g)`. Replacing `g` by `g + k₀`, with `k₀ ∈ ker ψ`, multiplies the
rows of the parity matrix at the generators of degree `ψ g - 1` by the deck monomial `e^(-k₀)`
(`parityMatrix_add_ker_of_mem_Ico`). In each residue field `Q ⧸ m` of `Q`, the parity torsion is
then multiplied by a power of the image of `e^(k₀)`, with an exponent computed in that residue
field. -/
theorem exists_mk_parityComplexTorsion_add_ker (hdeg : ∀ i, deg i ∈ Set.Ico 0 (ψ g))
    (k₀ : ψ.ker) (hg' : ∀ h, ψ (g + k₀) ∣ ψ h) (m : MaximalSpectrum Q) :
    ∃ r : ℕ, Ideal.Quotient.mk m.asIdeal (parityComplexTorsion ψ (g + k₀) deg D hg' hψ hD hDD Q) =
      Ideal.Quotient.mk m.asIdeal (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q
        (single k₀ 1)) ^ r *
        Ideal.Quotient.mk m.asIdeal (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) := by
  obtain ⟨w, h₀₁, h₁₀, hw⟩ :=
    exists_toMatrix_matrixBaseChange_parityComplex_add_ker ψ hg hψ hD hDD Q hdeg k₀ hg' m
  obtain ⟨J, hJ⟩ :=
    HomologicalComplex.exists_parityTorsion_eq_inv_prod_mul_of_toMatrix_eq_mul_diagonal h₀₁ h₁₀
  obtain ⟨r, hr⟩ := hw J
  refine ⟨r, ?_⟩
  rw [parityComplexTorsion_def, parityComplexTorsion_def,
    HomologicalComplex.mk_componentwiseParityTorsion,
    HomologicalComplex.mk_componentwiseParityTorsion, hJ, hr]

end Generator

section Shift

variable (k : ℤ)

/-- The generators of degree `a` for the degrees shifted by `k` are those of degree `a + k`. -/
private def addConstSubtypeEquiv (a : ZMod 2) :
    {i // ((deg i : ℤ) : ZMod 2) = a + k} ≃ {i // ((deg i + k : ℤ) : ZMod 2) = a} :=
  Equiv.subtypeEquivRight fun i ↦ by
    rw [Int.cast_add]
    exact CharTwo.eq_add_iff_add_eq

/-- The generator basis of the shift by `k` of the parity complex, indexed by the generators of
degree `a` for the degrees shifted by `k` and rescaled by `ε a`. -/
private noncomputable def shiftBasis (ε : ZMod 2 → (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ)
    (a : ZMod 2) :
    Basis {i // ((deg i + k : ℤ) : ZMod 2) = a} (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))
      (((parityComplex ψ g deg D hg hψ hD hDD)⟦k⟧).X a) :=
  ((gradedMatrixComplexBasis _ _ _ _ (a + k)).reindex (addConstSubtypeEquiv k a)).unitsSMul
    fun _ ↦ ε a

/-- If the signs `ε` absorb the sign `(-1) ^ k` of the differential of the shift, then on the
rescaled generator basis the differential of the shift is given by the rows of the parity
matrix. -/
private theorem shift_d_shiftBasis
    (ε : ZMod 2 → (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ)
    (hε : ∀ a, ((k.negOnePow : ℤ) : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * ε a =
      ε (a + 1)) (a a' : ZMod 2) (i : {i // ((deg i + k : ℤ) : ZMod 2) = a}) :
    (((parityComplex ψ g deg D hg hψ hD hDD)⟦k⟧).d a a').hom
        (shiftBasis ψ hg hψ hD hDD k ε a i) =
      ∑ j : {j // ((deg j + k : ℤ) : ZMod 2) = a'},
        parityMatrix ψ g (fun i ↦ deg i + k) D i j • shiftBasis ψ hg hψ hD hDD k ε a' j := by
  rw [parityMatrix_add_const, shiftBasis, Basis.unitsSMul_apply, Basis.reindex_apply,
    TauCeti.PeriodicComplex.shiftFunctor_obj_d', Units.smul_def, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, Units.smul_def, map_smul, gradedMatrixComplex_d_basis,
    Finset.smul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (addConstSubtypeEquiv k a') _ _ fun j ↦ ?_
  simp only [shiftBasis, Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_apply_apply,
    addConstSubtypeEquiv, Equiv.subtypeEquivRight_apply_coe, Equiv.subtypeEquivRight_symm_apply_coe]
  simp only [Units.smul_def,
    ← Int.cast_smul_eq_zsmul (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)), smul_smul]
  congr 1
  by_cases h : parityMatrix ψ g deg D i j = 0
  · simp only [h, mul_zero, zero_mul]
  -- A nonzero entry raises the parity by one, so `a' = a + 1` and `ε a'` absorbs the sign.
  have hi : ((deg i : ℤ) : ZMod 2) + k = a := by
    have := i.property
    push_cast at this
    exact this
  have ha' : a' = a + 1 := by
    rw [← CharTwo.add_cancel_right a' (k : ZMod 2), ← j.property,
      intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD i j h, add_right_comm]
    exact congrArg (· + 1) hi
  subst ha'
  rw [← hε a]
  ring

/-- The signs comparing the parity complex for the degrees shifted by `k` with the shift by `k`:
`1` in even degree and `(-1) ^ k` in odd degree. -/
private noncomputable def shiftSign (a : ZMod 2) :
    (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ :=
  if a = 0 then 1 else Units.map (Int.castRingHom _).toMonoidHom k.negOnePow

/-- The signs `shiftSign` absorb the sign `(-1) ^ k` of the differential of the shift. -/
private theorem negOnePow_mul_shiftSign (a : ZMod 2) :
    ((k.negOnePow : ℤ) : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) *
        (shiftSign ψ k a : (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ) =
      (shiftSign ψ k (a + 1) : (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ) := by
  have h₁ : (1 : ZMod 2) ≠ 0 := by decide
  have h₂ : (1 : ZMod 2) + 1 = 0 := by decide
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
    rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [shiftSign, h, h₁, h₂]

/-- The signs `shiftSign` are signed deck monomials. -/
private theorem shiftSign_mem (a : ZMod 2) :
    (shiftSign ψ k a : (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ) ∈ signedMonomialSubgroup
      (AddMonoidAlgebra.deckUnitsHom R (ofAddMonoidAlgebra (N := N.comp ψ.ker.subtype))) := by
  refine (mem_signedMonomialSubgroup _ _).2 ⟨1, ?_⟩
  unfold shiftSign
  split_ifs
  · exact Or.inl (_root_.map_one _).symm
  · rcases Int.units_eq_one_or k.negOnePow with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])

/-- The torsion class for the degrees shifted by `k` is the class of the componentwise torsion of
the shift by `k` of the parity complex, in the bases of generators of degree `a + k`. -/
private theorem parityComplexTorsionClass_add_const_eq
    (hD' : ∀ i k', D i k' ∈ gradeBy R N ψ (deg i + k + 1 - (deg k' + k))) :
    parityComplexTorsionClass ψ g (fun i ↦ deg i + k) D hg hψ hD' hDD Q =
      TauCeti.TorsionClass.mk _
        (((parityComplex ψ g deg D hg hψ hD hDD)⟦k⟧).componentwiseParityTorsion
          (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ (a + k)).reindex (Fintype.equivFin _))
          (algebraMap _ Q)) := by
  rw [parityComplexTorsionClass_def]
  refine TauCeti.TorsionClass.mk_componentwiseParityTorsion_eq_of_iso
    (m := AddMonoidAlgebra.deckUnitsHom R ofAddMonoidAlgebra) (fun _ ↦ Units.ext (by simp))
    (isoGradedMatrixComplexOfBasis _ _ (intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD')
      (parityMatrix_mul_self_eq_zero hg hD' hDD) _
      (shift_d_shiftBasis ψ hg hψ hD hDD k (shiftSign ψ k) (negOnePow_mul_shiftSign ψ k)))
    (fun a ↦ (Fintype.equivFin _).symm.trans ((addConstSubtypeEquiv k a).trans
      (Fintype.equivFin _))) (u := fun a _ ↦ (shiftSign ψ k a)⁻¹)
    (fun a _ ↦ inv_mem (shiftSign_mem ψ k a)) fun a j ↦ ?_
  have hc : (gradedMatrixComplexBasis _ (parityMatrix ψ g deg D)
        (intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD)
        (parityMatrix_mul_self_eq_zero hg hD hDD) (a + k)).reindex (Fintype.equivFin _) j =
      (shiftSign (R := R) (N := N) ψ k a)⁻¹ • shiftBasis ψ hg hψ hD hDD k (shiftSign ψ k) a
        (addConstSubtypeEquiv k a ((Fintype.equivFin _).symm j)) := by
    simp [shiftBasis, Basis.unitsSMul_apply, Basis.reindex_apply]
  rw [hc, Units.smul_def, map_smul, isoGradedMatrixComplexOfBasis_hom_f_basis]
  simp [Basis.reindex_apply]

variable {k}

/-- **The parity torsion class under an even shift.** Shifting the degrees of all generators by an
even integer `k` does not change the parity torsion class. -/
theorem parityComplexTorsionClass_shift_of_even (hk : Even k)
    {hD' : ∀ i k', D i k' ∈ gradeBy R N ψ (deg i + k + 1 - (deg k' + k))} :
    parityComplexTorsionClass ψ g (fun i ↦ deg i + k) D hg hψ hD' hDD Q =
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  rw [parityComplexTorsionClass_add_const_eq ψ hg hψ hD hDD Q k hD',
    HomologicalComplex.componentwiseParityTorsion_shift_of_even (c := fun a ↦
      (gradedMatrixComplexBasis _ (parityMatrix ψ g deg D)
        (intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD)
        (parityMatrix_mul_self_eq_zero hg hD hDD) a).reindex (Fintype.equivFin _)) hk,
    parityComplexTorsionClass_def, parityComplexTorsion]

/-- **The parity torsion class under an odd shift.** Shifting the degrees of all generators by an
odd integer `k` exchanges the even and odd generators and replaces the parity torsion class by its
componentwise inverse, which inverts each nonzero field component and keeps the zero ones. -/
theorem parityComplexTorsionClass_shift_of_odd (hk : Odd k)
    {hD' : ∀ i k', D i k' ∈ gradeBy R N ψ (deg i + k + 1 - (deg k' + k))} :
    parityComplexTorsionClass ψ g (fun i ↦ deg i + k) D hg hψ hD' hDD Q =
      TauCeti.TorsionClass.componentwiseInv _
        (parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q) := by
  rw [parityComplexTorsionClass_add_const_eq ψ hg hψ hD hDD Q k hD',
    TauCeti.TorsionClass.mk_componentwiseParityTorsion_shift_of_odd (c := fun a ↦
      (gradedMatrixComplexBasis _ (parityMatrix ψ g deg D)
        (intCast_deg_eq_add_one_of_parityMatrix_ne_zero hψ hD)
        (parityMatrix_mul_self_eq_zero hg hD hDD) a).reindex (Fintype.equivFin _)) hk,
    parityComplexTorsionClass_def, parityComplexTorsion]

end Shift

section Checks

/-- Without generators the parity complex is the zero complex, which is acyclic with torsion `1`. -/
@[simp]
theorem parityComplexTorsion_of_isEmpty [IsEmpty ι] :
    parityComplexTorsion ψ g deg D hg hψ hD hDD Q = 1 :=
  componentwiseParityTorsion_eq_one (by simp) (by simp)

/-- Without generators the parity torsion class is `1`. -/
@[simp]
theorem parityComplexTorsionClass_of_isEmpty [IsEmpty ι] :
    parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q = 1 := by
  rw [parityComplexTorsionClass_def, parityComplexTorsion_of_isEmpty, _root_.map_one]

/-- **The parity torsion is `0` when the numbers of even and odd generators differ**: an acyclic
complex over a field has even and odd terms of the same dimension, so no base change of the parity
complex to a residue field of `Q` is acyclic. -/
theorem parityComplexTorsion_eq_zero_of_card_ne
    (h : Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 0} ≠
      Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 1}) :
    parityComplexTorsion ψ g deg D hg hψ hD hDD Q = 0 :=
  componentwiseParityTorsion_eq_zero_of_ne h

/-- The parity torsion class is `0` when the numbers of even and odd generators differ. -/
theorem parityComplexTorsionClass_eq_zero_of_card_ne
    (h : Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 0} ≠
      Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 1}) :
    parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q = 0 := by
  rw [parityComplexTorsionClass_def, parityComplexTorsion_eq_zero_of_card_ne ψ hg hψ hD hDD Q h,
    TauCeti.TorsionClass.mk_zero]

/-- With at least one generator and the zero differential, no base change of the parity complex to
a residue field of `Q` is acyclic, so the parity torsion is `0`. For a single generator, as in
the zero-dimensional model, its parity complex is `Λ` in the parity of the degree of the generator
and `0` in the other, whose homology in that parity does not vanish; it is not the zero
complex. -/
@[simp]
theorem parityComplexTorsion_zero [Nonempty ι]
    {hD : ∀ i k, (0 : Matrix ι ι (NovikovSeries R H N)) i k ∈ gradeBy R N ψ (deg i + 1 - deg k)}
    {hDD : (0 : Matrix ι ι (NovikovSeries R H N)) * 0 = 0} :
    parityComplexTorsion ψ g deg 0 hg hψ hD hDD Q = 0 := by
  classical
  rw [parityComplexTorsion, componentwiseParityTorsion_eq_zero_iff]
  intro m hC
  obtain ⟨i⟩ := ‹Nonempty ι›
  -- The parity complex of the zero matrix has zero differentials, and so has its base change.
  have hd (a b : ZMod 2) : (parityComplex ψ g deg 0 hg hψ hD hDD).d a b = 0 := by
    refine ModuleCat.hom_ext ((LinearMap.toMatrix (gradedMatrixComplexBasis _ _ _ _ a)
      (gradedMatrixComplexBasis _ _ _ _ b)).injective ?_)
    rw [toMatrix_gradedMatrixComplex_d, ModuleCat.hom_zero, map_zero]
    ext k l
    simp
  have hd' (a b : ZMod 2) : ((parityComplex ψ g deg 0 hg hψ hD hDD).matrixBaseChange
      (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
      ((Ideal.Quotient.mk m.asIdeal).comp (algebraMap _ Q))).d a b = 0 := by
    refine ModuleCat.hom_ext ((LinearMap.toMatrix (matrixBaseChangeBasis _ _ _ a)
      (matrixBaseChangeBasis _ _ _ b)).injective ?_)
    rw [toMatrix_matrixBaseChange_d, hd, ModuleCat.hom_zero, map_zero, ModuleCat.hom_zero,
      map_zero, Matrix.map_zero _ (map_zero _)]
  -- Acyclicity at the degree of a generator would make the term of that degree zero.
  have hX := ((exactAt_iff_range_eq_ker_zmod_two _ rfl).1 (hC ((deg i : ℤ) : ZMod 2)))
  rw [hd', hd', ModuleCat.hom_zero, ModuleCat.hom_zero, LinearMap.range_zero,
    LinearMap.ker_zero] at hX
  exact ((parityComplex ψ g deg 0 hg hψ hD hDD).matrixBaseChangeBasis
    (fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
    ((Ideal.Quotient.mk m.asIdeal).comp (algebraMap _ Q)) ((deg i : ℤ) : ZMod 2)).ne_zero
    (Fintype.equivFin {k // ((deg k : ℤ) : ZMod 2) = deg i} ⟨i, rfl⟩)
    ((Submodule.mem_bot _).1 (hX ▸ Submodule.mem_top))

end Checks

section HomotopyEquiv

/-! ### Homotopy equivalent parity complexes -/

variable {κ : Type v} [Fintype κ] {g' : H} {deg' : κ → ℤ} {D' : Matrix κ κ (NovikovSeries R H N)}
  (hg' : ∀ h, ψ g' ∣ ψ h) (hD' : ∀ i k, D' i k ∈ gradeBy R N ψ (deg' i + 1 - deg' k))
  (hDD' : D' * D' = 0)

/-- **The acyclic components are a homotopy invariant.** If the parity complexes of `D` and `D'`
are homotopy equivalent, as the complexes before and after a birth or death of a pair of generators
are, their parity torsions vanish in the same residue fields of `Q`. -/
theorem mk_parityComplexTorsion_eq_zero_iff_of_homotopyEquiv
    (h : HomotopyEquiv (parityComplex ψ g deg D hg hψ hD hDD)
      (parityComplex ψ g' deg' D' hg' hψ hD' hDD')) (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) = 0 ↔
      Ideal.Quotient.mk m.asIdeal (parityComplexTorsion ψ g' deg' D' hg' hψ hD' hDD' Q) = 0 :=
  mk_componentwiseParityTorsion_eq_zero_iff_of_homotopyEquiv _ h m

/-- **Products with the parity torsion are checked on the acyclic components.** If the parity
complexes of `D` and `D'` are homotopy equivalent, and `τ * ζ` and `τ' * ζ'`, for their parity
torsions `τ` and `τ'`, agree in every residue field of `Q` in which `τ` does not vanish, then they
are equal. In the remaining residue fields both parity complexes are not acyclic, and both products
vanish: for the torsion `τ` and the zeta function `ζ` of the closed orbits, `0 · ζ = 0 · ζ' = 0`
there, with no division by a vanishing component. -/
theorem parityComplexTorsion_mul_eq_of_homotopyEquiv
    (h : HomotopyEquiv (parityComplex ψ g deg D hg hψ hD hDD)
      (parityComplex ψ g' deg' D' hg' hψ hD' hDD')) {ζ ζ' : Q}
    (hζ : ∀ m : MaximalSpectrum Q,
      Ideal.Quotient.mk m.asIdeal (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) ≠ 0 →
        Ideal.Quotient.mk m.asIdeal (parityComplexTorsion ψ g deg D hg hψ hD hDD Q * ζ) =
          Ideal.Quotient.mk m.asIdeal (parityComplexTorsion ψ g' deg' D' hg' hψ hD' hDD' Q * ζ')) :
    parityComplexTorsion ψ g deg D hg hψ hD hDD Q * ζ =
      parityComplexTorsion ψ g' deg' D' hg' hψ hD' hDD' Q * ζ' :=
  componentwiseParityTorsion_mul_eq_of_homotopyEquiv _ h hζ

end HomotopyEquiv

section Naturality

/-! ### Naturality in the Novikov ring -/

variable {Q} {S : Type*} [CommRing S] {N' : H →+ ℝ} {D' : Matrix ι ι (NovikovSeries S H N')}
  {hD' : ∀ i k, D' i k ∈ gradeBy S N' ψ (deg i + 1 - deg k)} {hDD' : D' * D' = 0}
  {Q' : Type*} [CommRing Q'] [IsArtinianRing Q'] [IsReduced Q']
  [Algebra (NovikovSeries S ψ.ker (N'.comp ψ.ker.subtype)) Q']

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

end TauCeti.NovikovSeries
