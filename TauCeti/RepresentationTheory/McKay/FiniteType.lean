/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
public import TauCeti.RepresentationTheory.McKay.Matrix
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Communication

/-!
# The McKay matrix with one vertex deleted

Let `V` be a faithful complex representation of dimension `d` of a finite group `G`, whose
character is invariant under inversion, with McKay matrix `M` (`Representation.mcKayMatrix`) and
vector of degrees `δ` of the irreducible representations. The McKay form `d • 1 - M` is positive
semidefinite and vanishes only on the multiples of `δ`. As `δ` has no zero entry, deleting any one
vertex `i₀` leaves a positive-definite principal matrix, and testing it on the sum of two
coordinate vectors bounds the remaining entries: `Mᵢⱼ < d` whenever neither `i` nor `j` is `i₀`.

For `d = 2`, as for a finite subgroup of `SU(2)` acting on `ℂ²`, the entries of `M` away from `i₀`
are therefore `0` or `1`. So the integer matrix `C′`, the restriction of `2 • 1 - M` to the
vertices other than `i₀`, is simply laced, and when `M` has no loops away from `i₀` it is a
Cartan matrix of finite type (`TauCeti.IsFiniteType`). With `i₀` the trivial representation, this
is the step of the McKay correspondence that makes the McKay graph with its affine node removed a
finite simply-laced Dynkin diagram, to which the classification of finite-type Cartan matrices
applies component by component.

## Main results

* `FDRep.posDef_submatrix_finrank_smul_one_sub_mcKayMatrix`: the McKay form with one vertex
  deleted is positive definite.
* `FDRep.mcKayMatrix_ρ_lt_finrank`: away from the deleted vertex, `Mᵢⱼ < d`.
* `FDRep.isSimplyLaced_submatrix_two_smul_one_sub_mcKayMatrix`: for `d = 2`, the deleted matrix
  `C′` is simply laced.
* `FDRep.isFiniteType_submatrix_two_smul_one_sub_mcKayMatrix`: for `d = 2` and `M` without loops
  away from the deleted vertex, `C′` is a Cartan matrix of finite type.

## References

* J. McKay, *Graphs, singularities, and finite groups*, Proc. Sympos. Pure Math. 37 (1980),
  183–186.
* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), 587–598, §1.
-/

public section

open Module Matrix TauCeti Representation

namespace FDRep

variable {G : Type*} [Group G] [Invertible (Nat.card G : ℂ)]

/-- The McKay matrix of a representation in `FDRep` whose character is invariant under inversion
is symmetric. -/
private theorem isSymm_mcKayMatrix_ρ (V : FDRep ℂ G) (h : ∀ g, V.character g⁻¹ = V.character g) :
    (mcKayMatrix V.ρ).IsSymm :=
  Representation.isSymm_mcKayMatrix V.ρ fun g ↦ by simpa only [character_ρ] using h g

/-- The off-diagonal McKay graph of a faithful complex representation is connected, with the
entries of the McKay matrix cast into any linearly ordered ring. -/
private theorem reflTransGen_ne_and_mcKayMatrix_map_pos {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (V : FDRep ℂ G) (hV : Function.Injective V.ρ)
    (i j : Fin (Nat.card (ConjClasses G))) :
    Relation.ReflTransGen
      (fun a b ↦ a ≠ b ∧ 0 < (mcKayMatrix V.ρ).map (Nat.cast : ℕ → K) a b) i j :=
  leadsTo_iff.mp <| leadsTo_iff_reflTransGen_pos.mpr <| Relation.ReflTransGen.mono
    (fun a b (hab : mcKayMatrix V.ρ a b ≠ 0) ↦ by simpa [Nat.pos_iff_ne_zero] using hab) _ _
    (reflTransGen_mcKayMatrix_ρ_ne_zero V hV i j)

/-- **The McKay form with one vertex deleted is positive definite**: for a faithful complex
representation `V` whose character is invariant under inversion, the principal submatrix of
`(dim V) • 1 - M` on the vertices other than any given `i₀` is positive definite, over every
linearly ordered commutative ring with trivial star, such as `ℤ`, `ℚ` or `ℝ`. -/
theorem posDef_submatrix_finrank_smul_one_sub_mcKayMatrix {K : Type*} [CommRing K]
    [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] (V : FDRep ℂ G)
    (hV : Function.Injective V.ρ) (h : ∀ g, V.character g⁻¹ = V.character g)
    (i₀ : Fin (Nat.card (ConjClasses G))) :
    (((finrank ℂ V : K) • (1 : Matrix _ _ K) -
      (mcKayMatrix V.ρ).map (Nat.cast : ℕ → K)).submatrix
        (Subtype.val : {i // i ≠ i₀} → _) Subtype.val).PosDef :=
  ((isSymm_mcKayMatrix_ρ V h).map _).posDef_submatrix_smul_one_sub_of_pos_eigenvector
    (fun _ _ _ ↦ Nat.cast_nonneg _) (reflTransGen_ne_and_mcKayMatrix_map_pos V hV)
    (fun i ↦ Nat.cast_pos.mpr (characterDegree_pos ℂ i))
    (mcKayMatrix_map_natCast_mulVec_characterDegree V.ρ) i₀

/-- **The entries of the McKay matrix away from a deleted vertex are less than the dimension**:
for a faithful complex representation `V` whose character is invariant under inversion, and any
vertex `i₀`, the multiplicity `Mᵢⱼ` of `Zⱼ` in `V ⊗ Zᵢ` is less than `dim V` whenever neither `i`
nor `j` is `i₀`. This includes the diagonal entries `Mᵢᵢ`. -/
theorem mcKayMatrix_ρ_lt_finrank (V : FDRep ℂ G) (hV : Function.Injective V.ρ)
    (h : ∀ g, V.character g⁻¹ = V.character g) {i₀ i j : Fin (Nat.card (ConjClasses G))}
    (hi : i ≠ i₀) (hj : j ≠ i₀) : mcKayMatrix V.ρ i j < finrank ℂ V := by
  classical
  -- Test the deleted form on the sum of the coordinate vectors at `i` and `j`.
  set a : {i // i ≠ i₀} := ⟨i, hi⟩
  set b : {i // i ≠ i₀} := ⟨j, hj⟩
  have hx : (Pi.single a 1 + Pi.single b 1 : {i // i ≠ i₀} → ℤ) ≠ 0 := fun hx ↦ by
    have := congrFun hx a
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, Pi.single_apply] at this
    split_ifs at this <;> omega
  have hpos :=
    (posDef_submatrix_finrank_smul_one_sub_mcKayMatrix (K := ℤ) V hV h i₀).dotProduct_mulVec_pos hx
  simp only [star_trivial, mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one,
    single_one_dotProduct, col_apply, submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.one_apply, a, b, ite_true, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at hpos
  have hsymm : mcKayMatrix V.ρ j i = mcKayMatrix V.ρ i j := (isSymm_mcKayMatrix_ρ V h).apply i j
  rcases eq_or_ne i j with rfl | hij
  · omega
  · simp only [hij, hij.symm, ite_false, hsymm] at hpos
    omega

/-- **For `d = 2` the McKay matrix with one vertex deleted is simply laced**: for a faithful
two-dimensional complex representation `V` whose character is invariant under inversion, the
restriction of `2 • 1 - M` to the vertices other than any given `i₀` has all its off-diagonal
entries equal to `0` or `-1`. -/
theorem isSimplyLaced_submatrix_two_smul_one_sub_mcKayMatrix (V : FDRep ℂ G)
    (hV : Function.Injective V.ρ) (h : ∀ g, V.character g⁻¹ = V.character g)
    (hV₂ : finrank ℂ V = 2) (i₀ : Fin (Nat.card (ConjClasses G))) :
    (((2 : ℤ) • (1 : Matrix _ _ ℤ) - (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ)).submatrix
      (Subtype.val : {i // i ≠ i₀} → _) Subtype.val).IsSimplyLaced := by
  intro a b hab
  have hlt := mcKayMatrix_ρ_lt_finrank V hV h a.property b.property
  simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.one_apply_ne (Subtype.val_injective.ne hab), smul_zero, zero_sub] at hlt ⊢
  omega

/-- **For `d = 2` the McKay matrix with one vertex deleted is a Cartan matrix of finite type**:
for a faithful two-dimensional complex representation `V` whose character is invariant under
inversion, and a vertex `i₀` such that `V ⊗ Zᵢ` does not contain `Zᵢ` for any other vertex `i`,
the restriction of `2 • 1 - M` to the vertices other than `i₀` is of finite type. Its
symmetrization by the constant vector `1` is positive definite. -/
theorem isFiniteType_submatrix_two_smul_one_sub_mcKayMatrix (V : FDRep ℂ G)
    (hV : Function.Injective V.ρ) (h : ∀ g, V.character g⁻¹ = V.character g)
    (hV₂ : finrank ℂ V = 2) {i₀ : Fin (Nat.card (ConjClasses G))}
    (hloop : ∀ i, i ≠ i₀ → mcKayMatrix V.ρ i i = 0) :
    IsFiniteType (((2 : ℤ) • (1 : Matrix _ _ ℤ) -
      (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ)).submatrix
        (Subtype.val : {i // i ≠ i₀} → _) Subtype.val) := by
  refine isFiniteType_of_posDef_map_intCast (fun a ↦ ?_) (fun a b hab ↦ ?_) ?_
  · simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply_eq, hloop a a.property, Nat.cast_zero, smul_eq_mul, mul_one, sub_zero]
  · simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply_ne (Subtype.val_injective.ne hab), smul_zero, zero_sub, neg_nonpos,
      Nat.cast_nonneg]
  · convert posDef_submatrix_finrank_smul_one_sub_mcKayMatrix (K := ℚ) V hV h i₀ using 1
    ext a b
    simp only [Matrix.map_apply, submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, hV₂, Int.cast_sub, Int.cast_natCast, smul_eq_mul, Nat.cast_ofNat]
    split_ifs <;> simp

end FDRep
