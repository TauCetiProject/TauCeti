/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.RepresentationTheory.McKay.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Extension
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Indecomposable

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
finite simply-laced Dynkin diagram.

That finite diagram is connected. Let `x` be the vector of degrees of the remaining vertices and
`m` the column of `M` at `i₀`. Then `C′ x = δᵢ₀ m` and `mᵀ x = (d - Mᵢ₀ᵢ₀) δᵢ₀`, so `x` has norm
`x ⬝ᵥ C′ *ᵥ x = (d - Mᵢ₀ᵢ₀) δᵢ₀ ^ 2`. For `d = 2` and a one-dimensional vertex `i₀` (`δᵢ₀ = 1`),
`x` thus has norm at most two. As `C′` is positive definite with diagonal `2`, a nonzero vector
supported on a union of connected components of its diagram has norm at least two, and `x` has no
zero entry, so it cannot be split across two components. When the whole McKay graph is loop-free,
the classification of connected finite-type Cartan matrices then identifies `C′` with the Cartan
matrix of a unique valid simply-laced Dynkin type: one of type `A`, `D` or `E`.

Then `x` is a dominant root of that type, `C′ x = m ≥ 0`, of norm two, so it is the highest root
(`TauCeti.DynkinType.isGreatest_normTwoShell_of_mulVec_nonneg`), and `m` is minus the column of the
affine node of the affine diagram extending it. Extending the relabelling by sending `i₀` to the
affine node identifies the whole McKay form `2 • 1 - M` with the generalized Cartan matrix of a
valid affine simply-laced diagram, and `δ` with its marks
(`Matrix.IsSymm.exists_affineDynkinType_of_submatrix_eq_cartanMatrix`).

## Main results

* `FDRep.posDef_submatrix_finrank_smul_one_sub_mcKayMatrix`: the McKay form with one vertex
  deleted is positive definite.
* `FDRep.mcKayMatrix_ρ_lt_finrank`: away from the deleted vertex, `Mᵢⱼ < d`.
* `FDRep.isSimplyLaced_submatrix_two_smul_one_sub_mcKayMatrix`: for `d = 2`, the deleted matrix
  `C′` is simply laced.
* `FDRep.isFiniteType_submatrix_two_smul_one_sub_mcKayMatrix`: for `d = 2` and `M` without loops
  away from the deleted vertex, `C′` is a Cartan matrix of finite type.
* `Representation.submatrix_finrank_smul_one_sub_mcKayMatrix_mulVec_characterDegree`,
  `Representation.sum_subtype_ne_mcKayMatrix_mul_characterDegree` and, in the same namespace,
  `characterDegree_dotProduct_submatrix_finrank_smul_one_sub_mcKayMatrix_mulVec_characterDegree`:
  `C′ x = δᵢ₀ m`, `mᵀ x = (d - Mᵢ₀ᵢ₀) δᵢ₀`, and the norm of `x`.
* `FDRep.preconnected_diagramGraph_submatrix_two_smul_one_sub_mcKayMatrix`: for `d = 2`, `M`
  without loops away from `i₀`, and `δᵢ₀ = 1`, the diagram of `C′` is preconnected.
* `FDRep.connected_diagramGraph_submatrix_two_smul_one_sub_mcKayMatrix` and
  `FDRep.existsUnique_dynkinType_submatrix_two_smul_one_sub_mcKayMatrix`: for `d = 2`, a loop-free
  McKay graph, and `δᵢ₀ = 1`, the diagram of `C′` is connected, and `C′` is the Cartan matrix of a
  unique valid simply-laced Dynkin type.
* `FDRep.exists_affineDynkinType_two_smul_one_sub_mcKayMatrix`: under the same hypotheses,
  `2 • 1 - M` is the generalized Cartan matrix of a valid affine simply-laced diagram, with `i₀` at
  its affine node and `δ` as its marks.

## References

* J. McKay, *Graphs, singularities, and finite groups*, Proc. Sympos. Pure Math. 37 (1980),
  183–186.
* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), 587–598, §1.
-/

public section

open Module Matrix TauCeti Representation

namespace Representation

variable {k : Type*} {G : Type*} [Field k] [IsAlgClosed k] [Group G]
  [Invertible (Nat.card G : k)] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V)

/-- The degrees form a null vector of the McKay form `(dim ρ) • 1 - M`. -/
private theorem finrank_smul_one_sub_mcKayMatrix_mulVec_characterDegree :
    ((finrank k V : ℤ) • (1 : Matrix _ _ ℤ) - ρ.mcKayMatrix.map (Nat.cast : ℕ → ℤ)) *ᵥ
      (fun i ↦ (characterDegree k i : ℤ)) = 0 := by
  rw [sub_mulVec, mcKayMatrix_map_natCast_mulVec_characterDegree, smul_mulVec, one_mulVec,
    sub_self]

/-- **The deleted McKay form on the remaining degrees**: for any vertex `i₀`, the restriction `C′`
of `(dim ρ) • 1 - M` to the other vertices sends the vector `x` of their degrees to the column of
`M` at `i₀` scaled by `δ i₀`, that is `(C′ x)ᵢ = Mᵢᵢ₀ δᵢ₀`. This is the row `i` of `M δ = (dim ρ) δ`
with the term at `i₀` moved to the other side. -/
theorem submatrix_finrank_smul_one_sub_mcKayMatrix_mulVec_characterDegree
    (i₀ : Fin (Nat.card (ConjClasses G))) :
    (((finrank k V : ℤ) • (1 : Matrix _ _ ℤ) - ρ.mcKayMatrix.map (Nat.cast : ℕ → ℤ)).submatrix
        (Subtype.val : {i // i ≠ i₀} → _) Subtype.val) *ᵥ
        (fun a : {i // i ≠ i₀} ↦ (characterDegree k a.val : ℤ)) =
      fun a ↦ (ρ.mcKayMatrix a.val i₀ : ℤ) * characterDegree k i₀ :=
  (submatrix_mulVec_comp_of_mulVec_eq_zero ρ.finrank_smul_one_sub_mcKayMatrix_mulVec_characterDegree
    (i₀ := i₀) Subtype.val_injective (by ext; simp)).trans <| funext fun a ↦ by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne a.property, smul_zero, zero_sub, neg_mul, neg_neg]

/-- **The column of the McKay matrix at a deleted vertex, paired with the degrees**: in
characteristic zero, `∑ᵢ Mᵢᵢ₀ δᵢ = ((dim ρ) - Mᵢ₀ᵢ₀) δᵢ₀`, the sum running over the vertices
`i ≠ i₀`. This is the entry `i₀` of `δ M = (dim ρ) δ` with the term at `i₀` moved to the other
side. -/
theorem sum_subtype_ne_mcKayMatrix_mul_characterDegree [CharZero k]
    (i₀ : Fin (Nat.card (ConjClasses G))) :
    ∑ a : {i // i ≠ i₀}, (ρ.mcKayMatrix a.val i₀ : ℤ) * characterDegree k a.val =
      ((finrank k V : ℤ) - ρ.mcKayMatrix i₀ i₀) * characterDegree k i₀ := by
  classical
  have h := congrArg (Nat.cast : ℕ → ℤ) (congrFun ρ.characterDegree_vecMul_mcKayMatrix i₀)
  rw [vecMul, dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ i₀] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  push_cast at h
  simp only [mul_comm (characterDegree k _ : ℤ)] at h
  linarith

/-- **The norm of the remaining degrees for the deleted McKay form**: in characteristic zero, for
the restriction `C′` of `(dim ρ) • 1 - M` to the vertices other than `i₀` and the vector `x` of
their degrees, `x ⬝ᵥ C′ *ᵥ x = ((dim ρ) - Mᵢ₀ᵢ₀) δᵢ₀ ^ 2`. For a two-dimensional `ρ` without loop
at a one-dimensional vertex `i₀` (`δ i₀ = 1`), such as the trivial representation, `x` has norm
two. -/
theorem characterDegree_dotProduct_submatrix_finrank_smul_one_sub_mcKayMatrix_mulVec_characterDegree
    [CharZero k] (i₀ : Fin (Nat.card (ConjClasses G))) :
    (fun a : {i // i ≠ i₀} ↦ (characterDegree k a.val : ℤ)) ⬝ᵥ
        (((finrank k V : ℤ) • (1 : Matrix _ _ ℤ) - ρ.mcKayMatrix.map (Nat.cast : ℕ → ℤ)).submatrix
          (Subtype.val : {i // i ≠ i₀} → _) Subtype.val) *ᵥ
        (fun a : {i // i ≠ i₀} ↦ (characterDegree k a.val : ℤ)) =
      ((finrank k V : ℤ) - ρ.mcKayMatrix i₀ i₀) * characterDegree k i₀ ^ 2 := by
  -- The degrees are also a left null vector, by `δ M = (dim ρ) δ`.
  have hδ' : (fun i ↦ (characterDegree k i : ℤ)) ᵥ*
      ((finrank k V : ℤ) • (1 : Matrix _ _ ℤ) - ρ.mcKayMatrix.map (Nat.cast : ℕ → ℤ)) = 0 := by
    funext i
    have h := (Nat.castRingHom ℤ).map_vecMul ρ.mcKayMatrix (characterDegree k) i
    rw [ρ.characterDegree_vecMul_mcKayMatrix] at h
    simp only [vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    simp only [Nat.coe_castRingHom, Pi.smul_apply, smul_eq_mul, Nat.cast_mul] at h
    exact sub_eq_zero.mpr h
  refine (comp_dotProduct_submatrix_mulVec_comp_of_mulVec_eq_zero
    ρ.finrank_smul_one_sub_mcKayMatrix_mulVec_characterDegree hδ' (i₀ := i₀)
    Subtype.val_injective (by ext; simp)).trans ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.map_apply,
    smul_eq_mul, mul_one]

end Representation

namespace FDRep

variable {G : Type*} [Group G] [Invertible (Nat.card G : ℂ)]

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
  IsSymm.posDef_submatrix_smul_one_sub_of_pos_eigenvector
    ((Representation.isSymm_mcKayMatrix V.ρ h).map _)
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
  have hsymm : mcKayMatrix V.ρ j i = mcKayMatrix V.ρ i j :=
    (Representation.isSymm_mcKayMatrix V.ρ h).apply i j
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

/-- **For `d = 2` the McKay diagram with a one-dimensional vertex deleted is preconnected**: for a
faithful two-dimensional complex representation `V` whose character is invariant under inversion,
and a vertex `i₀` with `δ i₀ = 1`, such as the trivial representation, such that `V ⊗ Zᵢ` does not
contain `Zᵢ` for any other vertex `i`, the diagram of the restriction `C′` of `2 • 1 - M` to the
other vertices is preconnected. Here `C′` is positive definite with diagonal `2`, and the vector of
the remaining degrees has no zero entry and norm `2 - Mᵢ₀ᵢ₀ ≤ 2`; a vector split across two
components would have norm at least four. -/
theorem preconnected_diagramGraph_submatrix_two_smul_one_sub_mcKayMatrix (V : FDRep ℂ G)
    (hV : Function.Injective V.ρ) (h : ∀ g, V.character g⁻¹ = V.character g)
    (hV₂ : finrank ℂ V = 2) {i₀ : Fin (Nat.card (ConjClasses G))}
    (hloop : ∀ i, i ≠ i₀ → mcKayMatrix V.ρ i i = 0) (hi₀ : characterDegree ℂ i₀ = 1) :
    (diagramGraph (((2 : ℤ) • (1 : Matrix _ _ ℤ) -
      (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ)).submatrix
        (Subtype.val : {i // i ≠ i₀} → _) Subtype.val)).Preconnected := by
  have hpd := posDef_submatrix_finrank_smul_one_sub_mcKayMatrix (K := ℤ) V hV h i₀
  have hnorm :=
    characterDegree_dotProduct_submatrix_finrank_smul_one_sub_mcKayMatrix_mulVec_characterDegree
      V.ρ i₀
  rw [hV₂, Nat.cast_ofNat] at hpd hnorm
  refine hpd.preconnected_diagramGraph_of_dotProduct_mulVec_lt_four (fun a ↦ ?_)
    (fun a ↦ Nat.cast_ne_zero.mpr (characterDegree_pos ℂ a.val).ne') ?_
  · simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply_eq, hloop a.val a.property, Nat.cast_zero, smul_eq_mul, mul_one, sub_zero]
    exact even_two
  · rw [hnorm, hi₀]
    omega

/-- **For `d = 2` and a loop-free McKay graph, the diagram with a one-dimensional vertex deleted is
connected**: for a faithful two-dimensional complex representation `V` whose character is invariant
under inversion, and whose McKay graph has no loops, the diagram of the restriction of
`2 • 1 - M` to the vertices other than a vertex `i₀` with `δ i₀ = 1` is connected. It is nonempty
because `M δ = 2 δ` gives `Zᵢ₀` a neighbour. -/
theorem connected_diagramGraph_submatrix_two_smul_one_sub_mcKayMatrix (V : FDRep ℂ G)
    (hV : Function.Injective V.ρ) (h : ∀ g, V.character g⁻¹ = V.character g)
    (hV₂ : finrank ℂ V = 2) (hloop : ∀ i, mcKayMatrix V.ρ i i = 0)
    {i₀ : Fin (Nat.card (ConjClasses G))} (hi₀ : characterDegree ℂ i₀ = 1) :
    (diagramGraph (((2 : ℤ) • (1 : Matrix _ _ ℤ) -
      (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ)).submatrix
        (Subtype.val : {i // i ≠ i₀} → _) Subtype.val)).Connected := by
  refine (SimpleGraph.connected_iff _).mpr
    ⟨preconnected_diagramGraph_submatrix_two_smul_one_sub_mcKayMatrix V hV h hV₂
      (fun i _ ↦ hloop i) hi₀, ?_⟩
  -- The column of `M` at `i₀`, paired with the degrees of the other vertices, sums to `2`.
  have hsum := sum_subtype_ne_mcKayMatrix_mul_characterDegree V.ρ i₀
  rw [hV₂, hloop, hi₀] at hsum
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  simp at hsum

/-- **For `d = 2` and a loop-free McKay graph, the McKay diagram with a one-dimensional vertex
deleted is a simply-laced Dynkin diagram**: for a faithful two-dimensional complex representation
`V` whose character is invariant under inversion, and whose McKay graph has no loops, the
restriction of `2 • 1 - M` to the vertices other than a vertex `i₀` with `δ i₀ = 1` is, after
relabelling its rows and columns simultaneously, the Cartan matrix of a unique valid simply-laced
Dynkin type, of type `A`, `D` or `E`. For `i₀` the trivial representation, this is the finite
Dynkin diagram obtained from the McKay graph by deleting its affine node. -/
theorem existsUnique_dynkinType_submatrix_two_smul_one_sub_mcKayMatrix (V : FDRep ℂ G)
    (hV : Function.Injective V.ρ) (h : ∀ g, V.character g⁻¹ = V.character g)
    (hV₂ : finrank ℂ V = 2) (hloop : ∀ i, mcKayMatrix V.ρ i i = 0)
    {i₀ : Fin (Nat.card (ConjClasses G))} (hi₀ : characterDegree ℂ i₀ = 1) :
    ∃! t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧ ∃ e : {i // i ≠ i₀} ≃ Fin t.rank, ∀ a b,
      (((2 : ℤ) • (1 : Matrix _ _ ℤ) - (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ)).submatrix
        (Subtype.val : {i // i ≠ i₀} → _) Subtype.val) a b = t.cartanMatrix (e a) (e b) :=
  (isFiniteType_submatrix_two_smul_one_sub_mcKayMatrix V hV h hV₂
    fun i _ ↦ hloop i).existsUnique_dynkinType_of_isSimplyLaced
      (connected_diagramGraph_submatrix_two_smul_one_sub_mcKayMatrix V hV h hV₂ hloop hi₀)
      (isSimplyLaced_submatrix_two_smul_one_sub_mcKayMatrix V hV h hV₂ i₀)

/-- **For `d = 2` and a loop-free McKay graph, the McKay form is an affine Cartan matrix, with a
one-dimensional vertex at the affine node and the degrees as marks**: for a faithful
two-dimensional complex representation `V` whose character is invariant under inversion, and whose
McKay graph has no loops, and for a vertex `i₀` with `δ i₀ = 1`, there is a valid affine
simply-laced diagram `t` and a relabelling `e` of the irreducible representations by its nodes
such that `2 • 1 - M` is the generalized Cartan matrix of `t`, `e` sends `i₀` to the affine node,
and the degree of each irreducible representation is the mark of its node. For `i₀` the trivial
representation, this is the McKay correspondence for such `V`. The degrees of the other vertices
are the coefficients of the highest root of the finite Dynkin diagram left by deleting `i₀`
(`TauCeti.DynkinType.isGreatest_normTwoShell_of_mulVec_nonneg`). -/
theorem exists_affineDynkinType_two_smul_one_sub_mcKayMatrix (V : FDRep ℂ G)
    (hV : Function.Injective V.ρ) (h : ∀ g, V.character g⁻¹ = V.character g)
    (hV₂ : finrank ℂ V = 2) (hloop : ∀ i, mcKayMatrix V.ρ i i = 0)
    {i₀ : Fin (Nat.card (ConjClasses G))} (hi₀ : characterDegree ℂ i₀ = 1) :
    ∃ t : AffineDynkinType, t.Valid ∧ ∃ e : Fin (Nat.card (ConjClasses G)) ≃ Fin t.nodes,
      e i₀ = t.affineNode ∧
      (∀ i j, ((2 : ℤ) • (1 : Matrix _ _ ℤ) - (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ) :
        Matrix _ _ ℤ) i j = t.cartanMatrix (e i) (e j)) ∧
      ∀ i, (characterDegree ℂ i : ℤ) = t.marks (e i) := by
  obtain ⟨s, ⟨hs, -, e₀, he₀⟩, -⟩ :=
    existsUnique_dynkinType_submatrix_two_smul_one_sub_mcKayMatrix V hV h hV₂ hloop hi₀
  have hC : ((2 : ℤ) • (1 : Matrix _ _ ℤ) - (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ)).IsSymm :=
    (isSymm_one.smul 2).sub ((Representation.isSymm_mcKayMatrix V.ρ h).map _)
  have hδ : ((2 : ℤ) • (1 : Matrix _ _ ℤ) - (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ)) *ᵥ
      (fun i ↦ (characterDegree ℂ i : ℤ)) = 0 := by
    have h0 := Representation.finrank_smul_one_sub_mcKayMatrix_mulVec_characterDegree V.ρ
    rwa [hV₂, Nat.cast_ofNat] at h0
  obtain ⟨t, ht, -, e, he⟩ := hC.exists_affineDynkinType_of_submatrix_eq_cartanMatrix hδ
    (by rw [hi₀, Nat.cast_one])
    (by simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq,
      hloop, Nat.cast_zero, smul_eq_mul, mul_one, sub_zero])
    (fun i hi ↦ by simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply_ne hi, smul_zero, zero_sub, neg_nonpos, Nat.cast_nonneg])
    hs e₀ he₀
  exact ⟨t, ht, e, he⟩

end FDRep
