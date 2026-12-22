/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.McKay.FiniteType
public import TauCeti.RepresentationTheory.SU2.Defining
import TauCeti.RepresentationTheory.RankTwo

/-!
# The McKay matrix of a finite subgroup of `SU(2)`

A subgroup `H` of `SU(2)` acts on `ℂ²` through `Subgroup.su2DefiningRepresentation`, a faithful
two-dimensional representation whose action has determinant one
(`Subgroup.det_su2DefiningRepresentation`). For finite `H`, its McKay matrix `M`
(`Representation.mcKayMatrix`), with `(i, j)` entry the multiplicity of the `j`-th irreducible
representation of `H` in the tensor product of `ℂ²` with the `i`-th one, is therefore symmetric,
has the vector `δ` of degrees of the irreducible representations as an eigenvector with
eigenvalue `2`, and the McKay form `2 • 1 - M` is positive semidefinite with kernel the line
spanned by `δ`. These are the inputs from which the McKay graph of `H` is identified with an
affine Dynkin diagram, `δ` being its vector of marks.

Deleting any vertex `i₀` of the McKay graph leaves a positive-definite McKay form, so the entries
`Mᵢⱼ` with `i, j ≠ i₀` are `0` or `1`, and the restriction of `2 • 1 - M` to the other vertices has
off-diagonal entries `0` or `-1`. When `M` has no loops away from `i₀`, this restriction is a
Cartan matrix of finite type; for `i₀` the trivial representation it is then the finite Dynkin
diagram obtained by removing the affine node.

## References

* J. McKay, *Graphs, singularities, and finite groups*, Proc. Sympos. Pure Math. 37 (1980),
  183–186.
* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), 587–598, §1.
-/

public section

namespace Subgroup

open Module TauCeti TauCeti.SU2
open scoped Matrix

variable (H : Subgroup SU2)

/-- The defining representation of `H` as an object of `FDRep` is two-dimensional. -/
private theorem finrank_fdRepOf_su2DefiningRepresentation :
    finrank ℂ (FDRep.of H.su2DefiningRepresentation) = 2 :=
  finrank_fin_fun ℂ

/-- The defining representation of `H` as an object of `FDRep` is faithful. -/
private theorem injective_ρ_fdRepOf_su2DefiningRepresentation :
    Function.Injective (FDRep.of H.su2DefiningRepresentation).ρ := by
  simpa only [FDRep.of_ρ'] using H.su2DefiningRepresentation_injective

/-- The character of the defining representation of `H` is invariant under inversion. -/
private theorem character_inv_fdRepOf_su2DefiningRepresentation (g : H) :
    (FDRep.of H.su2DefiningRepresentation).character g⁻¹ =
      (FDRep.of H.su2DefiningRepresentation).character g := by
  simpa only [← FDRep.character_ρ, FDRep.of_ρ'] using
    Representation.character_inv_of_finrank_eq_two _ (finrank_fin_fun ℂ)
      (det_su2DefiningRepresentation g)

variable [Invertible (Nat.card H : ℂ)]

/-- **The McKay matrix of a finite subgroup of `SU(2)` is symmetric.** -/
theorem isSymm_mcKayMatrix_su2DefiningRepresentation :
    H.su2DefiningRepresentation.mcKayMatrix.IsSymm :=
  H.su2DefiningRepresentation.isSymm_mcKayMatrix_of_finrank_eq_two (finrank_fin_fun ℂ)
    det_su2DefiningRepresentation

/-- **`M δ = 2 δ` for a finite subgroup of `SU(2)`**: the degrees of the irreducible
representations form an eigenvector of the McKay matrix with eigenvalue `2`. -/
theorem mcKayMatrix_su2DefiningRepresentation_mulVec_characterDegree :
    H.su2DefiningRepresentation.mcKayMatrix *ᵥ characterDegree ℂ =
      2 • characterDegree (G := H) ℂ := by
  rw [Representation.mcKayMatrix_mulVec_characterDegree, finrank_fin_fun]

/-- **The McKay form of a finite subgroup of `SU(2)` is positive semidefinite**: `2 • 1 - M` is
positive semidefinite over every linearly ordered commutative ring with trivial star, such as `ℤ`
or `ℝ`. -/
theorem posSemidef_two_smul_one_sub_mcKayMatrix_su2DefiningRepresentation {K : Type*} [CommRing K]
    [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] :
    ((2 : K) • (1 : Matrix _ _ K) -
      H.su2DefiningRepresentation.mcKayMatrix.map (Nat.cast : ℕ → K)).PosSemidef := by
  simpa using H.su2DefiningRepresentation.posSemidef_finrank_smul_one_sub_mcKayMatrix (K := K)
    fun g ↦ Representation.character_inv_of_finrank_eq_two _ (finrank_fin_fun ℂ)
      (det_su2DefiningRepresentation g)

/-- **The kernel of the McKay form of a finite subgroup of `SU(2)`**: over a linearly ordered
field, `(2 • 1 - M) x = 0` exactly when `x` is a multiple of the vector `δ` of degrees of the
irreducible representations. -/
theorem two_smul_one_sub_mcKayMatrix_su2DefiningRepresentation_mulVec_eq_zero_iff {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : Fin (Nat.card (ConjClasses H)) → K) :
    ((2 : K) • (1 : Matrix _ _ K) -
        H.su2DefiningRepresentation.mcKayMatrix.map (Nat.cast : ℕ → K)) *ᵥ x = 0 ↔
      ∃ c : K, x = c • fun i ↦ (characterDegree ℂ i : K) := by
  have h := FDRep.finrank_smul_one_sub_mcKayMatrix_mulVec_eq_zero_iff
    (FDRep.of H.su2DefiningRepresentation)
    (by simpa only [FDRep.of_ρ'] using H.su2DefiningRepresentation_injective) x
  rw [FDRep.of_ρ'] at h
  simpa using h

/-- **The McKay form of a finite subgroup of `SU(2)` with one vertex deleted is positive
definite**: the principal submatrix of `2 • 1 - M` on the vertices other than any given `i₀` is
positive definite over every linearly ordered commutative ring with trivial star, such as `ℤ`,
`ℚ` or `ℝ`. -/
theorem posDef_submatrix_two_smul_one_sub_mcKayMatrix_su2DefiningRepresentation {K : Type*}
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]
    (i₀ : Fin (Nat.card (ConjClasses H))) :
    (((2 : K) • (1 : Matrix _ _ K) -
      H.su2DefiningRepresentation.mcKayMatrix.map (Nat.cast : ℕ → K)).submatrix
        (Subtype.val : {i // i ≠ i₀} → _) Subtype.val).PosDef := by
  have h := FDRep.posDef_submatrix_finrank_smul_one_sub_mcKayMatrix (K := K) _
    H.injective_ρ_fdRepOf_su2DefiningRepresentation
    H.character_inv_fdRepOf_su2DefiningRepresentation i₀
  rwa [FDRep.of_ρ', finrank_fdRepOf_su2DefiningRepresentation, Nat.cast_ofNat] at h

/-- **The McKay multiplicities of a finite subgroup of `SU(2)` away from a deleted vertex are at
most one**: if neither `i` nor `j` is `i₀`, then `ℂ² ⊗ Zᵢ` contains `Zⱼ` at most once. -/
theorem mcKayMatrix_su2DefiningRepresentation_le_one {i₀ i j : Fin (Nat.card (ConjClasses H))}
    (hi : i ≠ i₀) (hj : j ≠ i₀) : H.su2DefiningRepresentation.mcKayMatrix i j ≤ 1 := by
  have h := FDRep.mcKayMatrix_ρ_lt_finrank _ H.injective_ρ_fdRepOf_su2DefiningRepresentation
    H.character_inv_fdRepOf_su2DefiningRepresentation hi hj
  rw [FDRep.of_ρ', finrank_fdRepOf_su2DefiningRepresentation] at h
  omega

/-- **The McKay matrix of a finite subgroup of `SU(2)` with one vertex deleted is simply laced**:
the restriction of `2 • 1 - M` to the vertices other than any given `i₀` has all its off-diagonal
entries equal to `0` or `-1`. -/
theorem isSimplyLaced_submatrix_two_smul_one_sub_mcKayMatrix_su2DefiningRepresentation
    (i₀ : Fin (Nat.card (ConjClasses H))) :
    (((2 : ℤ) • (1 : Matrix _ _ ℤ) -
      H.su2DefiningRepresentation.mcKayMatrix.map (Nat.cast : ℕ → ℤ)).submatrix
        (Subtype.val : {i // i ≠ i₀} → _) Subtype.val).IsSimplyLaced := by
  have h := FDRep.isSimplyLaced_submatrix_two_smul_one_sub_mcKayMatrix _
    H.injective_ρ_fdRepOf_su2DefiningRepresentation
    H.character_inv_fdRepOf_su2DefiningRepresentation
    H.finrank_fdRepOf_su2DefiningRepresentation i₀
  rwa [FDRep.of_ρ'] at h

/-- **The McKay matrix of a finite subgroup of `SU(2)` with one vertex deleted is a Cartan matrix
of finite type**: if `ℂ² ⊗ Zᵢ` does not contain `Zᵢ` for any vertex `i` other than `i₀`, the
restriction of `2 • 1 - M` to the vertices other than `i₀` is of finite type. -/
theorem isFiniteType_submatrix_two_smul_one_sub_mcKayMatrix_su2DefiningRepresentation
    {i₀ : Fin (Nat.card (ConjClasses H))}
    (hloop : ∀ i, i ≠ i₀ → H.su2DefiningRepresentation.mcKayMatrix i i = 0) :
    IsFiniteType (((2 : ℤ) • (1 : Matrix _ _ ℤ) -
      H.su2DefiningRepresentation.mcKayMatrix.map (Nat.cast : ℕ → ℤ)).submatrix
        (Subtype.val : {i // i ≠ i₀} → _) Subtype.val) := by
  have h := FDRep.isFiniteType_submatrix_two_smul_one_sub_mcKayMatrix _
    H.injective_ρ_fdRepOf_su2DefiningRepresentation
    H.character_inv_fdRepOf_su2DefiningRepresentation
    H.finrank_fdRepOf_su2DefiningRepresentation (i₀ := i₀) (by rwa [FDRep.of_ρ'])
  rwa [FDRep.of_ρ'] at h

end Subgroup
