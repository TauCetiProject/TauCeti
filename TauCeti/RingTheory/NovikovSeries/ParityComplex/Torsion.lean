/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.Basic
public import TauCeti.RingTheory.NovikovSeries.ParityComplex
public import TauCeti.RingTheory.NovikovSeries.TorsionClass

/-!
# The torsion of the finite parity complex of an index-graded Novikov matrix

Let `D` be a matrix of Novikov series on a deck group `H`, homogeneous for an even index character
`ψ : H →+ ℤ`, with `D * D = 0`, as for the differential of a Floer–Novikov complex over an abelian
covering, and let `TauCeti.NovikovSeries.parityComplex` be its finite based parity complex over the
Novikov ring `Λ = Nov(R, K, N|K)` of the kernel `K = ker ψ`, with the generators of each parity as
bases. Its torsion is read in a reduced Artinian `Λ`-algebra `Q`, which is the finite product of
its residue fields, such as the total ring of fractions of `Λ` when `R` is a domain, `K` is
finitely generated and `Λ` is reduced (`TauCeti.NovikovSeries.isArtinianRing_of_isFractionRing`).
The torsion
`TauCeti.NovikovSeries.parityComplexTorsion` is the componentwise torsion
(`HomologicalComplex.componentwiseParityTorsion`) of the parity complex, its generators of each
parity being put in an order: the element of `Q` whose component in each residue field is the
torsion of the parity complex read in that field, and `0` on the fields where it is not acyclic. It
lies in the whole of `Q`, not in its units, since it can vanish on some field components and not on
others.

The bases of the parity complex are determined by its generators only up to their order and the
choice of their reference lifts, and these choices do not change the class of the torsion modulo
signed deck monomials.

* **The order of the generators.** Changing the order changes the bases by permutations, and does
  not change the class of the torsion (`TauCeti.NovikovSeries.mk_parityComplexTorsion`).
* **Reference lifts.** Moving the reference lift of each generator `i` by a deck transformation
  `s i` gives an isomorphic parity complex
  (`TauCeti.NovikovSeries.parityComplexLiftChangeIso`), which rescales the basis vector of `i` by
  the deck monomial `e^(ρ (s i))` of `K`; so the class of the torsion does not change
  (`TauCeti.NovikovSeries.parityComplexTorsionClass_diagonal_mul_mul_diagonal`).
* **The generator `g` of the image of `ψ`.** Replacing `g` by `-g` does not change the torsion
  (`TauCeti.NovikovSeries.parityComplexTorsion_neg_generator`).

So the class of the torsion modulo signed deck monomials of `K`
(`TauCeti.NovikovSeries.TorsionClass`) does not depend on these choices: it is
`TauCeti.NovikovSeries.parityComplexTorsionClass`, defined with any order of the generators.
Replacing `g` by `g + k₀` with `k₀ ∈ K` is not a change of basis
(`TauCeti.NovikovSeries.parityMatrix_add_ker`) and is not treated here.

An acyclic complex over a field has even and odd terms of the same dimension, so when the parity
complex has different numbers of even and odd generators its torsion is `0`
(`TauCeti.NovikovSeries.parityComplexTorsion_eq_zero_of_card_ne`). For example, the complex of a
point, with one generator of degree `0`, `ψ = 0` and `D = 0`, has even term `Λ` and odd term `0`;
its homology does not vanish on any field component, and its torsion is `0`. It is not the zero
complex, the parity complex with no generators, whose torsion is `1`
(`TauCeti.NovikovSeries.parityComplexTorsion_eq_one_of_isEmpty`).

## Main definitions

* `TauCeti.NovikovSeries.parityComplexTorsion`: the torsion of the parity complex in `Q`, for an
  order of the generators of each parity.
* `TauCeti.NovikovSeries.parityComplexTorsionClass`: its class modulo signed deck monomials, which
  does not depend on the order.

## Main results

* `TauCeti.NovikovSeries.parityComplexTorsion_def`: the torsion is the componentwise torsion of
  the parity complex.
* `TauCeti.NovikovSeries.mk_parityComplexTorsion`: the class of the torsion does not depend on the
  order of the generators.
* `TauCeti.NovikovSeries.parityComplexTorsionClass_diagonal_mul_mul_diagonal`: nor on the
  reference lifts.
* `TauCeti.NovikovSeries.parityComplexTorsion_neg_generator`: nor on the sign of the generator `g`
  (`TauCeti.NovikovSeries.parityComplexTorsionClass_neg_generator` for the class).
* `TauCeti.NovikovSeries.parityComplexTorsion_eq_zero_of_card_ne`: the torsion is `0` when the
  numbers of even and odd generators differ.
* `TauCeti.NovikovSeries.parityComplexTorsion_eq_one_of_isEmpty`: the torsion of the parity
  complex with no generators is `1`
  (`TauCeti.NovikovSeries.parityComplexTorsionClass_eq_one_of_isEmpty` for the class).

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2.
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2 (torsion in the total ring of fractions of a Novikov ring).
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.2.
-/

public section

noncomputable section

open CategoryTheory Matrix Module

namespace TauCeti

namespace NovikovSeries

universe v

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ) {ι : Type v}
  [Fintype ι] (g : H) (deg : ι → ℤ) (D : Matrix ι ι (NovikovSeries R H N))
  (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)
  (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q] {n : ZMod 2 → ℕ}

/-- **The torsion of the parity complex** of an index-graded Novikov matrix `D`, read in a reduced
Artinian algebra `Q` over the Novikov ring `Λ = Nov(R, K, N|K)` of `K = ker ψ`: the componentwise
torsion of `TauCeti.NovikovSeries.parityComplex` in the bases of its generators of each parity `a`,
put in the order `o a`. Its component in a residue field of `Q` is the torsion of the parity
complex read in that field, or `0` where that complex is not acyclic. -/
def parityComplexTorsion (o : ∀ a : ZMod 2, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n a)) : Q :=
  (parityComplex ψ g deg D hg hψ hD hDD).componentwiseParityTorsion
    (fun a ↦ (gradedMatrixComplexBasis _ (parityMatrix ψ g deg D) _ _ a).reindex (o a))
    (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q)

/-- The torsion of the parity complex is the componentwise torsion of
`TauCeti.NovikovSeries.parityComplex` in the bases of its generators, put in the order `o`. -/
theorem parityComplexTorsion_def
    (o : ∀ a : ZMod 2, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n a)) :
    parityComplexTorsion ψ g deg D hg hψ hD hDD Q o =
      (parityComplex ψ g deg D hg hψ hD hDD).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis _ (parityMatrix ψ g deg D) _ _ a).reindex (o a))
        (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) :=
  (rfl)

/-- The deck monomials of the Novikov ring `Nov(R, K, N|K)`, as units. -/
private abbrev deckUnits :
    Multiplicative ψ.ker →* (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ :=
  AddMonoidAlgebra.deckUnitsHom R ofAddMonoidAlgebra

/-- The torsion of the parity complex depends on the matrix of the differential only through the
matrix: equal matrices with the same grading give the same torsion, whatever the proofs that they
define complexes. -/
private theorem parityComplexTorsion_congr {e : ι → ZMod 2}
    {P P' : Matrix ι ι (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))} (hPP' : P = P')
    (hP : ∀ i k, P i k ≠ 0 → e k = e i + 1) (hP2 : P * P = 0)
    (hP' : ∀ i k, P' i k ≠ 0 → e k = e i + 1) (hP'2 : P' * P' = 0)
    (o : ∀ a : ZMod 2, {i // e i = a} ≃ Fin (n a)) :
    (gradedMatrixComplex e P hP hP2).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis e P hP hP2 a).reindex (o a))
        (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) =
      (gradedMatrixComplex e P' hP' hP'2).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis e P' hP' hP'2 a).reindex (o a))
        (algebraMap (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q) := by
  subst hPP'
  rfl

/-- The torsions of the parity complex for two orders of its generators have the same class modulo
signed deck monomials: the two bases differ by permutations, whose determinants are signs. -/
private theorem mk_parityComplexTorsion_eq {n' : ZMod 2 → ℕ}
    (o : ∀ a : ZMod 2, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n a))
    (o' : ∀ a : ZMod 2, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n' a)) :
    (TorsionClass.mk _ (parityComplexTorsion ψ g deg D hg hψ hD hDD Q o') :
        TorsionClass R (N.comp ψ.ker.subtype) Q) =
      TorsionClass.mk _ (parityComplexTorsion ψ g deg D hg hψ hD hDD Q o) := by
  classical
  obtain rfl : n = n' := funext fun a ↦ by
    simpa using Fintype.card_congr ((o a).symm.trans (o' a))
  refine TorsionClass.mk_componentwiseParityTorsion_eq_of_mk_det_eq_one (m := deckUnits ψ)
    (AddMonoidAlgebra.units_map_deckUnitsHom R _ _) fun a ↦ ?_
  -- The two bases differ by a permutation of the generators, whose determinant is a sign.
  rw [Basis.det_reindex, Basis.coe_reindex, Function.comp_assoc, ← Equiv.coe_trans,
    AlternatingMap.map_perm, Basis.det_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign ((o a).trans (o' a).symm)) with h | h <;>
    simp [h, TorsionClass.mk_neg]

/-- **The class of the torsion of the parity complex** modulo signed deck monomials of `K = ker ψ`:
the class of `TauCeti.NovikovSeries.parityComplexTorsion` for any order of the generators of each
parity (`TauCeti.NovikovSeries.mk_parityComplexTorsion`). -/
def parityComplexTorsionClass : TorsionClass R (N.comp ψ.ker.subtype) Q :=
  TorsionClass.mk _ (parityComplexTorsion ψ g deg D hg hψ hD hDD Q fun _ ↦ Fintype.equivFin _)

/-- **The torsion does not depend on the order of the generators**, up to sign: the class of the
torsion of the parity complex modulo signed deck monomials, for any order of the generators, is
`TauCeti.NovikovSeries.parityComplexTorsionClass`. -/
@[simp]
theorem mk_parityComplexTorsion
    (o : ∀ a : ZMod 2, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n a)) :
    (TorsionClass.mk _ (parityComplexTorsion ψ g deg D hg hψ hD hDD Q o) :
        TorsionClass R (N.comp ψ.ker.subtype) Q) =
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q :=
  mk_parityComplexTorsion_eq ψ g deg D hg hψ hD hDD Q _ o

/-- **The torsion is `0` when the numbers of even and odd generators differ**: an acyclic complex
over a field has even and odd terms of the same dimension, so no field component of the parity
complex is acyclic. -/
theorem parityComplexTorsion_eq_zero_of_card_ne
    (h : Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 0} ≠
      Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 1})
    (o : ∀ a : ZMod 2, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n a)) :
    parityComplexTorsion ψ g deg D hg hψ hD hDD Q o = 0 :=
  HomologicalComplex.componentwiseParityTorsion_eq_zero_of_ne fun hn ↦ h <| by
    rw [Fintype.card_congr (o 0), Fintype.card_congr (o 1), Fintype.card_fin, Fintype.card_fin, hn]

/-- The class of the torsion is `0` when the numbers of even and odd generators differ. -/
theorem parityComplexTorsionClass_eq_zero_of_card_ne
    (h : Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 0} ≠
      Fintype.card {i // ((deg i : ℤ) : ZMod 2) = 1}) :
    parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q = 0 := by
  rw [parityComplexTorsionClass, parityComplexTorsion_eq_zero_of_card_ne ψ g deg D hg hψ hD hDD Q h,
    TorsionClass.mk_zero]

/-- The parity complex with no generators is the zero complex, whose torsion is `1`. -/
theorem parityComplexTorsion_eq_one_of_isEmpty [IsEmpty ι]
    (o : ∀ a : ZMod 2, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n a)) :
    parityComplexTorsion ψ g deg D hg hψ hD hDD Q o = 1 :=
  HomologicalComplex.componentwiseParityTorsion_eq_one
    (by simpa using (Fintype.card_congr (o 0)).symm)
    (by simpa using (Fintype.card_congr (o 1)).symm)

/-- The class of the torsion of the parity complex with no generators is `1`. -/
theorem parityComplexTorsionClass_eq_one_of_isEmpty [IsEmpty ι] :
    parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q = 1 := by
  rw [parityComplexTorsionClass, parityComplexTorsion_eq_one_of_isEmpty, _root_.map_one]

/-- **The torsion does not depend on the sign of the generator `g`** of the image of `ψ`. -/
theorem parityComplexTorsion_neg_generator
    (o : ∀ a : ZMod 2, {i // ((deg i : ℤ) : ZMod 2) = a} ≃ Fin (n a)) :
    parityComplexTorsion ψ (-g) deg D (fun h ↦ by simpa using hg h) hψ hD hDD Q o =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q o :=
  parityComplexTorsion_congr ψ Q (parityMatrix_neg_generator ψ g deg D) _ _ _ _ o

/-- The class of the torsion does not depend on the sign of the generator `g` of the image
of `ψ`. -/
theorem parityComplexTorsionClass_neg_generator :
    parityComplexTorsionClass ψ (-g) deg D (fun h ↦ by simpa using hg h) hψ hD hDD Q =
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  rw [parityComplexTorsionClass, parityComplexTorsion_neg_generator, parityComplexTorsionClass]

/-- **The torsion does not depend on the reference lifts.** Moving the reference lift of each
generator `i` by a deck transformation `s i`, which conjugates `D` by the diagonal monomials
`e^(s i)` and shifts the degrees by `ψ (s i)`, does not change the class of the torsion of the
parity complex modulo signed deck monomials. -/
theorem parityComplexTorsionClass_diagonal_mul_mul_diagonal [DecidableEq ι] (s : ι → H) :
    parityComplexTorsionClass ψ g (fun i ↦ deg i + ψ (s i))
        (diagonal (fun i ↦ single (s i) (1 : R)) * D * diagonal fun k ↦ single (-s k) 1) hg hψ
        (diagonal_mul_mul_diagonal_mem_gradeBy ψ s hD)
        (diagonal_mul_mul_diagonal_mul_self_eq_zero s hDD) Q =
      parityComplexTorsionClass ψ g deg D hg hψ hD hDD Q := by
  set e := parityComplexLiftChangeIso ψ hg hψ hD hDD s
  -- Order the generators of the new complex as those of the old one.
  set o : ∀ a : ZMod 2, {i // ((deg i : ℤ) : ZMod 2) = a} ≃
      Fin (Fintype.card {i // ((deg i : ℤ) : ZMod 2) = a}) := fun _ ↦ Fintype.equivFin _
  set o' : ∀ a : ZMod 2, {i // ((deg i + ψ (s i) : ℤ) : ZMod 2) = a} ≃
      Fin (Fintype.card {i // ((deg i : ℤ) : ZMod 2) = a}) := fun a ↦
    (Equiv.subtypeEquivRight fun i ↦ by rw [intCast_add_eq_intCast_of_even ψ hψ s i]).trans (o a)
  -- The deck monomial by which the isomorphism rescales the basis vector of each generator.
  set w : ∀ a, Fin (Fintype.card {i // ((deg i : ℤ) : ZMod 2) = a}) →
      (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))ˣ := fun a k ↦
    deckUnits ψ (Multiplicative.ofAdd (ψ.kerRetraction g hg (s ((o a).symm k))))
  rw [← mk_parityComplexTorsion ψ g _ _ hg hψ _ _ Q o',
    ← mk_parityComplexTorsion ψ g deg D hg hψ hD hDD Q o, parityComplexTorsion_def,
    ← HomologicalComplex.componentwiseParityTorsion_map e]
  refine TorsionClass.mk_componentwiseParityTorsion_eq_of_mk_det_eq_one (m := deckUnits ψ)
    (AddMonoidAlgebra.units_map_deckUnitsHom R _ _) fun a ↦ ?_
  -- The isomorphism carries the new bases to the old ones rescaled by deck monomials, so the
  -- change of bases is a product of deck monomials.
  have hmap : ((gradedMatrixComplexBasis _ _ _ _ a).reindex (o' a)).map
      (HomologicalComplex.Hom.isoApp e a).toLinearEquiv =
        ((gradedMatrixComplexBasis _ (parityMatrix ψ g deg D) _ _ a).reindex (o a)).unitsSMul
          (w a) := by
    refine Basis.eq_of_apply_eq fun k ↦ ?_
    simp only [Basis.map_apply, Basis.reindex_apply, Basis.unitsSMul_apply]
    exact (parityComplexLiftChangeIso_hom_f_basis ψ hg hψ hD hDD s a _).trans
      (by simp [w, o', deckUnits, Units.smul_def])
  rw [hmap, Basis.det_unitsSMul_self, ← Units.coe_prod, ← map_prod, TorsionClass.mk_monomial]

end NovikovSeries

end TauCeti
