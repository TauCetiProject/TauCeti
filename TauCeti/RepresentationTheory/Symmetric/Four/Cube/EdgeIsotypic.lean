/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Four.Cube.Basic
public import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Isotypic

/-!
# The isotypic decomposition of the cube edge representation

The permutation representation `k[Y]` of `S₄` on the twelve edges of the cube has character
`1 + χ_E + 2 χ_{V₄} + χ_{sgn ⊗ V₄}` (`TauCeti.char_cubeEdgeRepresentation`), where `V₄` is the
standard representation of `S₄` on the sum-zero vectors of `k[Fin 4]` and `E` the pullback of the
standard representation of `S₃`. This trace identity holds over any commutative ring. Over
a field of characteristic zero, character pairings give the multiplicities, but not the copies.
This file writes down an intertwiner into `k[Y]` from each constituent, two for `V₄`, and proves
that together they decompose `k[Y]` when `2` and `3` are units.

Every intertwiner sends a vector to a function on the edges built from the four body diagonals of
the cube, labelled as in `TauCeti.cubeBodyDiagonal`. Write `i` and `j` for the diagonals through
the endpoints `v` and `w` of an edge.

* The **trivial copy** `TauCeti.cubeEdgeTrivial` sends `c` to the constant function `c`.
* The **copy of `E`** `TauCeti.cubeEdgeTwoDimensional` gives the edge `{v, w}` the coefficient
  `u_m`, for `m` the perfect matching of the diagonals that pairs `i` with `j`.
* The **incidence copy** of `V₄`, `TauCeti.cubeEdgeIncidence`, gives it the coefficient
  `u_i + u_j`.
* The **oriented copy** of `V₄`, `TauCeti.cubeEdgeOriented`, gives it the coefficient
  `∑ₗ o(e, l) u_l` for the integer `o(e, l) = det(v, w, d) · ⟨v - w, d⟩`
  (`TauCeti.cubeEdgeOrientation`, defined beside the rotation group in
  `TauCeti.GroupTheory.Perm.FinFour.Cube`), where `d` is an endpoint of the diagonal `l`. It
  vanishes for the two diagonals through `v` and `w` and is `±8` for the other two, with opposite
  signs. The determinant is what keeps it invariant: a rotation has determinant one, while a
  reflection of the cube reverses the sign of `o`.
* The **copy of `sgn ⊗ V₄`** `TauCeti.cubeEdgeSignStandard` gives it the coefficient
  `ε_v u_i + ε_w u_j`, for `ε_v = ±1` the product of the coordinates of `v`. The two values of
  this product split the vertices into the two tetrahedra inscribed in the cube, each edge joins
  them, and a rotation exchanging them induces an odd permutation of the diagonals.

The two diagonals through an edge `{v, w}` form a pair `{i, j}`, and the two antipodal edges
`{v, w}` and `{-v, -w}` are the edges with this pair. The first three copies take the same value
on them, while the oriented and sign-twisted copies change sign. Reading the coefficients on these
pairs of edges shows that `(a, b) ↦ incidence a + oriented b` is injective once `2` is not a zero
divisor (`TauCeti.cubeEdgeStandardEval_injective`), and that the sum of all five copies,
`TauCeti.cubeEdgeDecompositionEval`, is injective once `2` and `3` are not zero divisors
(`TauCeti.cubeEdgeDecompositionEval_injective`). When `2` and `3` are units, an explicit preimage
of one edge, moved around by the rotations, which act transitively on the edges, shows that it is
also surjective: this gives the decomposition `k[Y] ≃ 1 ⊕ E ⊕ V₄ ⊕ V₄ ⊕ (sgn ⊗ V₄)`
(`TauCeti.cubeEdgeRepresentationEquiv`). In characteristic `3` the copies of `1` and `E` meet,
since the constant vector of `k[Fin 3]` has sum zero there.

The intertwiners `V₄ → k[Y]` form a free module over every commutative ring, of rank two if
the ring is nontrivial. At the edge with midpoint `(0, 1, 1)` the half-turn exchanges diagonals
`0` and `1`, so the coefficients on `e₂ - e₀` and `e₃ - e₀` determine an intertwiner. The
indicators of integer orientation `8` and `-8` (`TauCeti.cubeEdgeOrientation_mk_zero_one`) give
the two coordinate vectors, even in characteristic `2`, where the oriented map itself vanishes.
When `2` is a unit the incidence and oriented maps form a basis and their images span the
`V₄`-isotypic component. In particular this works in characteristic `3`, without a decomposition
of the whole edge representation.

## Main definitions

* `TauCeti.cubeEdgeTrivial`, `TauCeti.cubeEdgeTwoDimensional`, `TauCeti.cubeEdgeIncidence`,
  `TauCeti.cubeEdgeOriented`, `TauCeti.cubeEdgeSignStandard`: the five intertwiners into `k[Y]`.
* `TauCeti.cubeEdgeStandardEval`: the sum of the two copies of `V₄`, an intertwiner
  `V₄ ⊕ V₄ → k[Y]`.
* `TauCeti.cubeEdgeStandardBasis`: when `2` is a unit, the basis of the intertwiners
  `V₄ → k[Y]` formed by the incidence and oriented copies.
* `TauCeti.cubeEdgeDecompositionEval`: the sum of the five copies, an intertwiner
  `1 ⊕ E ⊕ V₄ ⊕ V₄ ⊕ (sgn ⊗ V₄) → k[Y]`.
* `TauCeti.cubeEdgeRepresentationEquiv`: the decomposition
  `k[Y] ≃ 1 ⊕ E ⊕ V₄ ⊕ V₄ ⊕ (sgn ⊗ V₄)`, when `2` and `3` are units.

## Main results

* `TauCeti.coeff_cubeEdgeIncidence_neg`, `TauCeti.coeff_cubeEdgeTwoDimensional_neg`,
  `TauCeti.coeff_cubeEdgeSignStandard_neg`: the behaviour of the copies on antipodal edges.
* `TauCeti.cubeEdgeStandardEval_injective`: the two copies of `V₄` are independent once `2` is not
  a zero divisor.
* `TauCeti.finrank_intertwiningMap_standardRepresentation_cubeEdgeRepresentation`,
  `TauCeti.finrank_linearMap_standardRepresentation_cubeEdgeRepresentation`: the multiplicity
  space of `V₄` in `k[Y]` has rank two over every nontrivial commutative ring.
* `TauCeti.asSubmodule_range_cubeEdgeStandardEval`: when `2` is a unit, the image of
  `V₄ ⊕ V₄` is the `V₄`-isotypic component of `k[Y]`.
* `TauCeti.finrank_isotypicComponent_cubeEdgeRepresentation_standardRepresentation`: over a
  nontrivial commutative ring this component has rank six when `2` is not a zero divisor.
* `TauCeti.cubeEdgeDecompositionEval_injective`, `TauCeti.cubeEdgeDecompositionEval_surjective`:
  the five copies are independent once `2` and `3` are not zero divisors, and span `k[Y]` once
  they are units.
* `TauCeti.cubeEdgeRepresentationEquiv_symm_apply`: the inverse of the decomposition is the sum
  of the five copies.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991),
  §2.3.
* G. James and M. Liebeck, *Representations and Characters of Groups*, Chapter 18.
-/

public section

namespace TauCeti

open Equiv Matrix

/-! ### The two intertwiners -/

section Intertwiners

section CommSemiring

variable (k : Type*) [CommSemiring k]

/-- The linear map `k[X] → k[Y]` whose coefficient at the edge `e` is `∑ₓ K e x f_x`. -/
private noncomputable def edgeKernelMap {X : Type*} [Fintype X] [DecidableEq X]
    (K : cubeEdgeSet → X → k) : MonoidAlgebra k X →ₗ[k] MonoidAlgebra k cubeEdgeSet :=
  Matrix.toLin (MonoidAlgebra.basis X k) (MonoidAlgebra.basis cubeEdgeSet k) (Matrix.of K)

private theorem coeff_edgeKernelMap {X : Type*} [Fintype X] [DecidableEq X]
    (K : cubeEdgeSet → X → k) (f : MonoidAlgebra k X) (e : cubeEdgeSet) :
    (edgeKernelMap k K f).coeff e = ∑ x, K e x * f.coeff x := by
  simpa [edgeKernelMap, Matrix.mulVec, dotProduct] using
    congrFun (Matrix.repr_toLin (MonoidAlgebra.basis X k)
      (MonoidAlgebra.basis cubeEdgeSet k) (Matrix.of K) f) e

/-- A kernel transforming under the rotations by the scalars `χ`, along an action `π` of `S₄` on
`X`, gives an intertwiner from the twist by `χ` of the permutation representation `k[X]` to
`k[Y]`. -/
private theorem edgeKernelMap_ofMulAction {X : Type*} [Fintype X] [DecidableEq X]
    (π : Perm (Fin 4) →* Perm X) (χ : Perm (Fin 4) → k) (K : cubeEdgeSet → X → k)
    (hK : ∀ A e x, χ (cubeBodyDiagonalHom A) * K (A • e) (π (cubeBodyDiagonalHom A) x) = K e x)
    (σ : Perm (Fin 4)) (f : MonoidAlgebra k X) :
    edgeKernelMap k K (χ σ • Representation.ofMulAction k (Perm X) X (π σ) f) =
      cubeEdgeRepresentation k σ (edgeKernelMap k K f) := by
  ext e
  simp only [map_smul, cubeEdgeRepresentation_apply, MonoidAlgebra.coeff_smul, smul_apply,
    Representation.coeff_ofMulAction, coeff_edgeKernelMap, smul_eq_mul, Finset.mul_sum]
  rw [← Equiv.sum_comp (π σ)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h := hK (cubeRotationEquiv.symm σ) ((cubeRotationEquiv.symm σ)⁻¹ • e) x
  rw [smul_inv_smul, ← cubeRotationEquiv_apply, MulEquiv.apply_symm_apply] at h
  rw [← h, Perm.smul_def, Perm.inv_def, symm_apply_apply]
  ring

/-- The restriction to the standard representation of the intertwiner given by an invariant
kernel. -/
private noncomputable def standardKernelMap (K : cubeEdgeSet → Fin 4 → k)
    (hK : ∀ A e j, K (A • e) (cubeBodyDiagonalHom A j) = K e j) :
    (standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k) :=
  (edgeKernelMap k K ∘ₗ
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule.subtype)
    |>.intertwiningMap_of_isIntertwiningMap _ _ fun σ u ↦ by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, coe_standardRepresentation_apply]
      simpa using edgeKernelMap_ofMulAction k (MonoidHom.id _) (fun _ ↦ 1) K
        (fun A e j ↦ by rw [one_mul]; exact hK A e j) σ u

private theorem coeff_standardKernelMap (K : cubeEdgeSet → Fin 4 → k)
    (hK : ∀ A e j, K (A • e) (cubeBodyDiagonalHom A j) = K e j)
    (u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) (e : cubeEdgeSet) :
    (standardKernelMap k K hK u).coeff e = ∑ j, K e j * (u : MonoidAlgebra k (Fin 4)).coeff j :=
  coeff_edgeKernelMap k K u e

/-- The number of endpoints of an edge on a body diagonal. -/
private noncomputable def incidenceKernel (e : cubeEdgeSet) (j : Fin 4) : k :=
  Sym2.lift (α := Fin 3 → ℤˣ) (β := k)
    ⟨fun v w ↦ (if cubeBodyDiagonalIndex v = j then 1 else 0) +
      (if cubeBodyDiagonalIndex w = j then 1 else 0), fun _ _ ↦ add_comm _ _⟩
    (e : Sym2 (Fin 3 → ℤˣ))

private theorem incidenceKernel_smul (A : cubeRotationGroup) (e : cubeEdgeSet) (j : Fin 4) :
    incidenceKernel k (A • e) (cubeBodyDiagonalHom A j) = incidenceKernel k e j := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ v w =>
    simp only [incidenceKernel, coe_cubeRotationGroup_smul_cubeEdgeSet, Sym2.map_mk, Sym2.lift_mk,
      ← cubeBodyDiagonalHom_apply_cubeBodyDiagonalIndex, EmbeddingLike.apply_eq_iff_eq]

/-- **The incidence copy of the standard representation in the edge representation**: the
intertwiner `V₄ → k[Y]` giving the edge `{v, w}` the coefficient `u_i + u_j`, where `i` and `j`
are the body diagonals through `v` and `w` (`TauCeti.coeff_cubeEdgeIncidence_mk`). -/
noncomputable def cubeEdgeIncidence :
    (standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k) :=
  standardKernelMap k (incidenceKernel k) (incidenceKernel_smul k)

/-- The incidence copy gives the edge `{v, w}` the coefficient `u_i + u_j`, where `i` and `j` are
the body diagonals through `v` and `w`. -/
@[simp]
theorem coeff_cubeEdgeIncidence_mk
    (u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule)
    {v w : Fin 3 → ℤˣ} (h : s(v, w) ∈ cubeEdgeSet) :
    (cubeEdgeIncidence k u).coeff ⟨s(v, w), h⟩ =
      (u : MonoidAlgebra k (Fin 4)).coeff (cubeBodyDiagonalIndex v) +
        (u : MonoidAlgebra k (Fin 4)).coeff (cubeBodyDiagonalIndex w) := by
  simp [cubeEdgeIncidence, coeff_standardKernelMap, incidenceKernel, add_mul,
    Finset.sum_add_distrib]

/-- The incidence copy takes the same value on antipodal edges. -/
@[simp]
theorem coeff_cubeEdgeIncidence_neg
    (u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) (e : cubeEdgeSet) :
    (cubeEdgeIncidence k u).coeff (-e) = (cubeEdgeIncidence k u).coeff e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ v w => simp [neg_mk_cubeEdgeSet]

end CommSemiring

variable (k : Type*) [CommRing k]

/-- **The oriented copy of the standard representation in the edge representation**: the
intertwiner `V₄ → k[Y]` giving the edge `e` the coefficient `∑ₗ o(e, l) u_l`, where `o` is the
orientation `TauCeti.cubeEdgeOrientation` (`TauCeti.coeff_cubeEdgeOriented`). -/
noncomputable def cubeEdgeOriented :
    (standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k) :=
  standardKernelMap k (fun e j ↦ (cubeEdgeOrientation e j : k)) fun A e j ↦ by
    rw [cubeEdgeOrientation_smul]

/-- The oriented copy gives the edge `e` the coefficient `∑ₗ o(e, l) u_l`, where `o` is the
orientation `TauCeti.cubeEdgeOrientation`. -/
@[simp]
theorem coeff_cubeEdgeOriented
    (u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) (e : cubeEdgeSet) :
    (cubeEdgeOriented k u).coeff e =
      ∑ j, (cubeEdgeOrientation e j : k) * (u : MonoidAlgebra k (Fin 4)).coeff j :=
  coeff_standardKernelMap k _ _ u e

/-- The oriented copy takes opposite values on antipodal edges. -/
theorem coeff_cubeEdgeOriented_neg
    (u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) (e : cubeEdgeSet) :
    (cubeEdgeOriented k u).coeff (-e) = -(cubeEdgeOriented k u).coeff e := by
  simp [← Finset.sum_neg_distrib]

/-- **The two copies of the standard representation together**: the intertwiner
`V₄ ⊕ V₄ → k[Y]`, `(a, b) ↦ TauCeti.cubeEdgeIncidence a + TauCeti.cubeEdgeOriented b`. -/
noncomputable def cubeEdgeStandardEval :
    ((standardRepresentation k (Fin 4)).prod (standardRepresentation k (Fin 4))).IntertwiningMap
      (cubeEdgeRepresentation k) :=
  ((cubeEdgeIncidence k).toLinearMap.coprod (cubeEdgeOriented k).toLinearMap)
    |>.intertwiningMap_of_isIntertwiningMap _ _ fun σ p ↦ by
      simp [Representation.IntertwiningMap.isIntertwining]

/-- The evaluation of the two copies at `(a, b)` is `cubeEdgeIncidence a + cubeEdgeOriented b`. -/
@[simp]
theorem cubeEdgeStandardEval_apply
    (p : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule ×
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) :
    cubeEdgeStandardEval k p = cubeEdgeIncidence k p.1 + cubeEdgeOriented k p.2 :=
  (rfl)

end Intertwiners

/-! ### Independence of the two copies -/

section Injective

variable {k : Type*} [CommRing k]

private theorem eq_zero_of_coeff_eq_zero
    {u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule}
    (h₀ : (u : MonoidAlgebra k (Fin 4)).coeff 0 = 0)
    (h₁ : (u : MonoidAlgebra k (Fin 4)).coeff 1 = 0)
    (h₂ : (u : MonoidAlgebra k (Fin 4)).coeff 2 = 0)
    (h₃ : (u : MonoidAlgebra k (Fin 4)).coeff 3 = 0) :
    u = 0 := by
  ext j
  fin_cases j <;> simpa

/-- Reading `cubeEdgeIncidence a + cubeEdgeOriented b = 0` on an edge `{v, w}` and on its
antipodal edge `{-v, -w}`: the incidence copy takes the same value on both and the oriented copy
opposite values, so both values vanish. -/
private theorem coeff_eq_zero_of_cubeEdgeStandardEval_eq_zero (h2 : IsLeftRegular (2 : k))
    {p : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule ×
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule}
    (hp : cubeEdgeStandardEval k p = 0) {v w : Fin 3 → ℤˣ} (h : s(v, w) ∈ cubeEdgeSet) :
    (p.1 : MonoidAlgebra k (Fin 4)).coeff (cubeBodyDiagonalIndex v) +
        (p.1 : MonoidAlgebra k (Fin 4)).coeff (cubeBodyDiagonalIndex w) = 0 ∧
      ∑ j, (cubeEdgeOrientation ⟨s(v, w), h⟩ j : k) * (p.2 : MonoidAlgebra k (Fin 4)).coeff j =
        0 := by
  have he := congr(($hp).coeff ⟨s(v, w), h⟩)
  have he' := congr(($hp).coeff (-⟨s(v, w), h⟩))
  simp only [cubeEdgeStandardEval_apply, MonoidAlgebra.coeff_add, add_apply,
    coeff_cubeEdgeIncidence_neg, coeff_cubeEdgeIncidence_mk, coeff_cubeEdgeOriented,
    cubeEdgeOrientation_neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at he he'
  exact ⟨h2.mul_left_eq_zero_iff.mp (by linear_combination he + he'),
    h2.mul_left_eq_zero_iff.mp (by linear_combination he - he')⟩

/-- **The two copies of `V₄` in `k[Y]` are independent** when `2` is not a zero divisor:
`(a, b) ↦ TauCeti.cubeEdgeIncidence a + TauCeti.cubeEdgeOriented b` is injective. -/
theorem cubeEdgeStandardEval_injective (h2 : IsLeftRegular (2 : k)) :
    Function.Injective (cubeEdgeStandardEval k) := by
  -- If `(a, b)` is in the kernel, its coefficients on the edges whose diagonals are `{0, 1}`,
  -- `{0, 2}` and `{1, 2}` and on their antipodal edges give `a₀ + a₁ = a₀ + a₂ = a₁ + a₂ = 0` and
  -- `b₀ = b₁ = b₂ = b₃`, while the coefficients of `a` and of `b` sum to zero.
  rw [← Representation.IntertwiningMap.coe_toLinearMap, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  rintro ⟨a, b⟩ hab
  have h8 : IsLeftRegular (8 : k) := by simpa [show (8 : k) = 2 ^ 3 by norm_num] using h2.pow 3
  obtain ⟨ha₀₁, hb₂₃⟩ := coeff_eq_zero_of_cubeEdgeStandardEval_eq_zero h2 hab
    (v := cubeBodyDiagonal 0) (w := -cubeBodyDiagonal 1)
    (mk_mem_cubeEdgeSet.mpr (by rw [cubeBodyDiagonal_def]; decide))
  obtain ⟨ha₀₂, hb₁₃⟩ := coeff_eq_zero_of_cubeEdgeStandardEval_eq_zero h2 hab
    (v := cubeBodyDiagonal 0) (w := -cubeBodyDiagonal 2)
    (mk_mem_cubeEdgeSet.mpr (by rw [cubeBodyDiagonal_def]; decide))
  obtain ⟨ha₁₂, hb₀₃⟩ := coeff_eq_zero_of_cubeEdgeStandardEval_eq_zero h2 hab
    (v := -cubeBodyDiagonal 1) (w := cubeBodyDiagonal 2)
    (mk_mem_cubeEdgeSet.mpr (by rw [cubeBodyDiagonal_def]; decide))
  simp only [cubeBodyDiagonalIndex_neg, cubeBodyDiagonalIndex_cubeBodyDiagonal] at ha₀₁ ha₀₂ ha₁₂
  -- The orientations of the three edges are `(0, 0, 8, -8)`, `(0, -8, 0, 8)` and `(-8, 0, 0, 8)`.
  replace hb₂₃ : 8 * (b : MonoidAlgebra k (Fin 4)).coeff 2 +
      -(8 * (b : MonoidAlgebra k (Fin 4)).coeff 3) = 0 := by
    simpa [cubeEdgeOrientation_mk_zero_one, Fin.sum_univ_four] using hb₂₃
  replace hb₁₃ : -(8 * (b : MonoidAlgebra k (Fin 4)).coeff 1) +
      8 * (b : MonoidAlgebra k (Fin 4)).coeff 3 = 0 := by
    simp only [cubeEdgeOrientation_mk, Fin.sum_univ_four] at hb₁₃
    simpa [cubeBodyDiagonal_def, det_fin_three, dotProduct, Fin.sum_univ_three] using hb₁₃
  replace hb₀₃ : -(8 * (b : MonoidAlgebra k (Fin 4)).coeff 0) +
      8 * (b : MonoidAlgebra k (Fin 4)).coeff 3 = 0 := by
    simp only [cubeEdgeOrientation_mk, Fin.sum_univ_four] at hb₀₃
    simpa [cubeBodyDiagonal_def, det_fin_three, dotProduct, Fin.sum_univ_three] using hb₀₃
  have h32 : IsLeftRegular (32 : k) := by simpa [show (32 : k) = 2 ^ 5 by norm_num] using h2.pow 5
  have hsa : ∑ j, (a : MonoidAlgebra k (Fin 4)).coeff j = 0 := by simpa using a.property
  have hsb : ∑ j, (b : MonoidAlgebra k (Fin 4)).coeff j = 0 := by simpa using b.property
  rw [Fin.sum_univ_four] at hsa hsb
  have ha₀ : (a : MonoidAlgebra k (Fin 4)).coeff 0 = 0 :=
    h2.mul_left_eq_zero_iff.mp (by linear_combination ha₀₁ + ha₀₂ - ha₁₂)
  have hb₃ : (b : MonoidAlgebra k (Fin 4)).coeff 3 = 0 :=
    h32.mul_left_eq_zero_iff.mp (by linear_combination 8 * hsb - hb₂₃ + hb₁₃ + hb₀₃)
  refine Prod.ext (eq_zero_of_coeff_eq_zero ha₀ (by linear_combination ha₀₁ - ha₀)
    (by linear_combination ha₀₂ - ha₀) (by linear_combination hsa - ha₀₁ - ha₀₂ + ha₀))
    (eq_zero_of_coeff_eq_zero (h8.mul_left_eq_zero_iff.mp (by linear_combination -hb₀₃ + 8 * hb₃))
    (h8.mul_left_eq_zero_iff.mp (by linear_combination -hb₁₃ + 8 * hb₃))
    (h8.mul_left_eq_zero_iff.mp (by linear_combination hb₂₃ + 8 * hb₃)) hb₃)

/-- **The two copies of `V₄` in `k[Y]` are linearly independent intertwiners** when `2` is not a
zero divisor. -/
theorem linearIndependent_cubeEdgeIncidence_cubeEdgeOriented (h2 : IsLeftRegular (2 : k)) :
    LinearIndependent k ![cubeEdgeIncidence k, cubeEdgeOriented k] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  -- Evaluate at `u = e₀ - e₁`, whose coefficient at `0` is `1`.
  let u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule :=
    ⟨MonoidAlgebra.single 0 1 - MonoidAlgebra.single 1 1,
      single_sub_single_mem_augmentationSubrepresentation 0 1⟩
  have hu := cubeEdgeStandardEval_injective h2 (a₁ := (s • u, t • u)) (a₂ := 0) <| by
    simpa using congr($hst u)
  obtain ⟨hs, ht⟩ := Prod.mk_eq_zero.mp hu
  have hs0 := congrArg (fun x ↦ MonoidAlgebra.coeff (Subtype.val x) 0) hs
  have ht0 := congrArg (fun x ↦ MonoidAlgebra.coeff (Subtype.val x) 0) ht
  simp only [u, Submodule.coe_smul, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sub,
    MonoidAlgebra.coeff_single, smul_apply, sub_apply, Finsupp.single_apply,
    smul_eq_mul, Submodule.coe_zero, MonoidAlgebra.coeff_zero, FunLike.coe_zero,
    Pi.zero_apply] at hs0 ht0
  simpa using And.intro hs0 ht0

end Injective

/-! ### The multiplicity space at one edge -/

section Isotypic

open scoped MonoidAlgebra

private def baseEdge : cubeEdgeSet :=
  ⟨_, mk_cubeBodyDiagonal_neg_mem_cubeEdgeSet zero_ne_one⟩

private noncomputable def edgeDifference (k : Type*) [Ring k] (i : Fin 4) :
    (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule :=
  ⟨_, single_sub_single_mem_augmentationSubrepresentation i 0⟩

variable (k : Type*) [CommRing k]

/-- Read the coefficient at the base edge on `e₂ - e₀` and `e₃ - e₀`. -/
private noncomputable def edgeCoordinates :
    (standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k) →ₗ[k] k × k where
  toFun f := ((f (edgeDifference k 2)).coeff baseEdge, (f (edgeDifference k 3)).coeff baseEdge)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem edgeCoordinates_injective : Function.Injective (edgeCoordinates k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have h₂ : (f (edgeDifference k 2)).coeff baseEdge = 0 := congrArg Prod.fst hf
  have h₃ : (f (edgeDifference k 3)).coeff baseEdge = 0 := congrArg Prod.snd hf
  -- The half-turn fixes the edge and sends `e₂ - e₀` to `e₂ - e₁`.
  have h₁ : (f (edgeDifference k 1)).coeff baseEdge = 0 := by
    have hfix : cubeEdgeHalfTurn • baseEdge = baseEdge := cubeEdgeHalfTurn_smul_mk_zero_one
    have hswap : standardRepresentation k (Fin 4) (swap 0 1) (edgeDifference k 2) =
        edgeDifference k 2 - edgeDifference k 1 := by
      apply Subtype.ext
      simp only [coe_standardRepresentation_apply, edgeDifference, Submodule.coe_sub, map_sub,
        Representation.ofMulAction_single, Perm.smul_def, swap_apply_left,
        show swap (0 : Fin 4) 1 2 = 2 by decide, sub_sub_sub_cancel_right]
    have hs := Representation.IntertwiningMap.isIntertwining _ _ f (swap 0 1) (edgeDifference k 2)
    have he := congr(($hs).coeff baseEdge)
    rw [hswap, map_sub, cubeEdgeRepresentation_apply,
      cubeRotationEquiv_symm_swap_zero_one, Representation.coeff_ofMulAction,
      inv_smul_eq_iff.mpr hfix.symm] at he
    simpa only [MonoidAlgebra.coeff_sub, sub_apply, sub_eq_self] using he
  let c := (MonoidAlgebra.basis cubeEdgeSet k).coord baseEdge ∘ₗ f.toLinearMap
  have hc (u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) :
      c u = (f u).coeff baseEdge := by
    simp only [c, LinearMap.comp_apply, Module.Basis.coord_apply, MonoidAlgebra.basis_repr,
      Representation.IntertwiningMap.toLinearMap_apply]
  have h : c = 0 := by
    let b := ((MonoidAlgebra.basis (Fin 4) k).sumCoordsKerBasis 0).map
      (LinearEquiv.ofEq _ _
        (toSubmodule_augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).symm)
    refine b.ext fun ⟨i, hi⟩ ↦ ?_
    have hb : b ⟨i, hi⟩ = edgeDifference k i := Subtype.ext (by
      simp only [b, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
        Module.Basis.coe_sumCoordsKerBasis_apply, MonoidAlgebra.basis_apply, edgeDifference])
    rw [hb, hc, LinearMap.zero_apply]
    fin_cases i
    · exact (hi rfl).elim
    · exact h₁
    · exact h₂
    · exact h₃
  -- Transport the vanishing coefficient to every edge.
  ext u e
  obtain ⟨A, hA⟩ := MulAction.exists_smul_eq cubeRotationGroup e baseEdge
  have hu := LinearMap.congr_fun h (standardRepresentation k (Fin 4) (cubeRotationEquiv A) u)
  rw [hc, LinearMap.zero_apply] at hu
  rw [f.isIntertwining, cubeEdgeRepresentation_apply, MulEquiv.symm_apply_apply,
    Representation.coeff_ofMulAction, inv_smul_eq_iff.mpr hA.symm] at hu
  exact hu

/-- Testing the two integer orientations before casting gives embeddings picking out `u₂` and
`u₃` at the base edge. Their linear combinations realize every pair of coordinates. -/
private theorem exists_injective_edgeCoordinates :
    ∃ p q : (standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k),
      Function.Injective p ∧ Function.Injective q ∧
        ∀ a b : k, edgeCoordinates k (a • p + b • q) = (a, b) := by
  have select (i : Fin 4) (hi : i = 2 ∨ i = 3) :
      ∃ f : (standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k),
        Function.Injective f ∧
          ∀ u, (f u).coeff baseEdge = (u : MonoidAlgebra k (Fin 4)).coeff i := by
    let f := standardKernelMap k (fun e j ↦
      if cubeEdgeOrientation e j = cubeEdgeOrientation baseEdge i then 1 else 0)
      (fun A e j ↦ by rw [cubeEdgeOrientation_smul])
    have h (u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) :
        (f u).coeff baseEdge = (u : MonoidAlgebra k (Fin 4)).coeff i := by
      rcases hi with rfl | rfl <;>
        norm_num [f, coeff_standardKernelMap, baseEdge, cubeEdgeOrientation_mk_zero_one,
          Fin.sum_univ_four]
    refine ⟨f, ?_, h⟩
    intro u v huv
    ext j
    have hσ (w : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) :
        (f (standardRepresentation k (Fin 4) (swap j i) w)).coeff baseEdge =
          (w : MonoidAlgebra k (Fin 4)).coeff j := by
      rw [h, coe_standardRepresentation_apply, Representation.coeff_ofMulAction, swap_inv,
        Perm.smul_def, swap_apply_right]
    rw [← hσ u, ← hσ v, f.isIntertwining, f.isIntertwining, huv]
  obtain ⟨p, hp, cp⟩ := select 2 (.inl rfl)
  obtain ⟨q, hq, cq⟩ := select 3 (.inr rfl)
  refine ⟨p, q, hp, hq, fun a b ↦ ?_⟩
  simp [edgeCoordinates, cp, cq, edgeDifference, MonoidAlgebra.coeff_single]

private noncomputable def edgeCoordinatesEquiv :
    (standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k) ≃ₗ[k] k × k := by
  refine LinearEquiv.ofBijective (edgeCoordinates k) ⟨edgeCoordinates_injective k, ?_⟩
  obtain ⟨p, q, -, -, h⟩ := exists_injective_edgeCoordinates k
  exact fun ⟨a, b⟩ ↦ ⟨a • p + b • q, h a b⟩

/-- The standard multiplicity space on the cube edges is free even when `2` is not a unit. -/
instance : Module.Free k
    ((standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k)) :=
  .of_equiv (edgeCoordinatesEquiv k).symm

/-- **The intertwiners `V₄ → k[Y]` have rank two**, even in characteristic `2` where the
oriented map vanishes. -/
theorem finrank_intertwiningMap_standardRepresentation_cubeEdgeRepresentation [Nontrivial k] :
    Module.finrank k
      ((standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k)) = 2 := by
  rw [(edgeCoordinatesEquiv k).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- **The multiplicity space of `V₄` in `k[Y]` has rank two** as a space of `k[S₄]`-linear
maps over every nontrivial commutative ring. -/
theorem finrank_linearMap_standardRepresentation_cubeEdgeRepresentation [Nontrivial k] :
    Module.finrank k ((standardRepresentation k (Fin 4)).asModule →ₗ[k[Perm (Fin 4)]]
      (cubeEdgeRepresentation k).asModule) = 2 := by
  rw [← (Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq]
  exact finrank_intertwiningMap_standardRepresentation_cubeEdgeRepresentation k

/-- Incidence and orientation have coordinates `(-1, -1)` and `(8, -8)`, so their span contains
`16` times every intertwiner, without dividing in `k`. -/
private theorem exists_smul_add_smul_eq_pow_smul
    (f : (standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k)) :
    ∃ a b : k, a • cubeEdgeIncidence k + b • cubeEdgeOriented k = (2 : k) ^ 4 • f := by
  have hi : edgeCoordinates k (cubeEdgeIncidence k) = (-1, -1) := by
    simp [edgeCoordinates, baseEdge, edgeDifference, MonoidAlgebra.coeff_single]
  have ho : edgeCoordinates k (cubeEdgeOriented k) = (8, -8) := by
    norm_num [edgeCoordinates, edgeDifference, baseEdge, cubeEdgeOrientation_mk_zero_one,
      Fin.sum_univ_four, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine ⟨-8 * ((edgeCoordinates k f).1 + (edgeCoordinates k f).2),
    (edgeCoordinates k f).1 - (edgeCoordinates k f).2, edgeCoordinates_injective k ?_⟩
  rw [map_add, map_smul, map_smul, map_smul, hi, ho]
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

variable {k}

/-- **A basis of the multiplicity space of `V₄` in `k[Y]`** when `2` is a unit: the incidence
and oriented copies `TauCeti.cubeEdgeIncidence` and `TauCeti.cubeEdgeOriented`. -/
noncomputable def cubeEdgeStandardBasis (h2 : IsUnit (2 : k)) :
    Module.Basis (Fin 2) k
      ((standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k)) := by
  refine .mk (linearIndependent_cubeEdgeIncidence_cubeEdgeOriented h2.isRegular.left) ?_
  rw [Matrix.range_cons_cons_empty]
  intro f _
  exact (Submodule.smul_mem_iff_of_isUnit _ (h2.pow 4)).mp
    (Submodule.mem_span_pair.mpr (exists_smul_add_smul_eq_pow_smul k f))

/-- The two members of `TauCeti.cubeEdgeStandardBasis` are the incidence and oriented copies. -/
@[simp]
theorem coe_cubeEdgeStandardBasis (h2 : IsUnit (2 : k)) :
    ⇑(cubeEdgeStandardBasis h2) = ![cubeEdgeIncidence k, cubeEdgeOriented k] :=
  Module.Basis.coe_mk _ _

/-! ### The isotypic component -/

private theorem range_cubeEdgeStandardEval_le_isotypicComponent :
    (cubeEdgeStandardEval k).range.asSubmodule ≤
      isotypicComponent k[Perm (Fin 4)] (cubeEdgeRepresentation k).asModule
        (standardRepresentation k (Fin 4)).asModule := by
  -- An embedding has image in the component even without simplicity.
  have hinj (f : (standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k))
      (hf : Function.Injective f)
      (u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) :
      (cubeEdgeRepresentation k).asModuleEquiv.symm (f u) ∈
        isotypicComponent k[Perm (Fin 4)] (cubeEdgeRepresentation k).asModule
          (standardRepresentation k (Fin 4)).asModule := by
    let e := f.equivOfRange hf (Representation.IntertwiningMap.range_toSubmodule _ _ f).symm
    have hle : f.range.asSubmodule ≤ isotypicComponent k[Perm (Fin 4)]
        (cubeEdgeRepresentation k).asModule (standardRepresentation k (Fin 4)).asModule :=
      le_sSup ⟨f.range.asModuleEquivAsSubmodule.symm.trans
        (Representation.asModuleLinearEquivOfEquiv e.symm)⟩
    rw [Representation.asModuleEquiv_symm_apply]
    exact hle ((Subrepresentation.mem_asSubmodule_iff (v := f u)).mpr
      ((Representation.IntertwiningMap.mem_range' _ _ f _).mpr (Set.mem_range_self u)))
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_injective_edgeCoordinates k
  have hmem (f : (standardRepresentation k (Fin 4)).IntertwiningMap (cubeEdgeRepresentation k))
      (u : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) :
      (cubeEdgeRepresentation k).asModuleEquiv.symm (f u) ∈
        isotypicComponent k[Perm (Fin 4)] (cubeEdgeRepresentation k).asModule
          (standardRepresentation k (Fin 4)).asModule := by
    obtain ⟨a, b, hab⟩ : ∃ a b : k, a • p + b • q = f :=
      ⟨(edgeCoordinates k f).1, (edgeCoordinates k f).2, edgeCoordinates_injective k (hpq _ _)⟩
    have hu : f u = p (a • u) + q (b • u) := by simp [← hab]
    rw [hu, map_add]
    exact add_mem (hinj p hp _) (hinj q hq _)
  intro x hx
  obtain ⟨⟨a, b⟩, hab⟩ := (Representation.IntertwiningMap.mem_range _ _ _ _).mp
    ((Subrepresentation.mem_asSubmodule_iff (v := (cubeEdgeRepresentation k).asModuleEquiv x)).mp
      hx)
  rw [← (cubeEdgeRepresentation k).asModuleEquiv.symm_apply_apply x, ← hab,
    cubeEdgeStandardEval_apply, map_add]
  exact add_mem (hmem _ a) (hmem _ b)

private theorem smul_mem_range_cubeEdgeStandardEval {x : (cubeEdgeRepresentation k).asModule}
    (hx : x ∈ isotypicComponent k[Perm (Fin 4)] (cubeEdgeRepresentation k).asModule
      (standardRepresentation k (Fin 4)).asModule) :
    (2 : k) ^ 4 • x ∈ (cubeEdgeStandardEval k).range.asSubmodule := by
  have hle : (cubeEdgeRepresentation k).isotypicComponent (standardRepresentation k (Fin 4)) ≤
      (cubeEdgeStandardEval k).range.toSubmodule.comap ((2 : k) ^ 4 • LinearMap.id) := by
    refine (Representation.isotypicComponent_le_iff _ _).mpr fun f ↦ ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_smul_add_smul_eq_pow_smul k f
    rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
      Representation.IntertwiningMap.toLinearMap_apply, ← Representation.IntertwiningMap.smul_apply,
      ← hab, Subrepresentation.mem_toSubmodule]
    exact (Representation.IntertwiningMap.mem_range _ _ _ _).mpr ⟨(a • u, b • u), by simp⟩
  refine (Subrepresentation.mem_asSubmodule_iff
    (v := (cubeEdgeRepresentation k).asModuleEquiv ((2 : k) ^ 4 • x))).mpr ?_
  rw [map_smul]
  simpa only [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
    Subrepresentation.mem_toSubmodule] using
    hle (Representation.asModuleEquiv_mem_isotypicComponent hx)

/-- **The two copies of `V₄` span its isotypic component in `k[Y]`** when `2` is a unit. By
`TauCeti.cubeEdgeStandardEval_injective`, evaluation `(a, b) ↦ TauCeti.cubeEdgeIncidence a +
TauCeti.cubeEdgeOriented b` is an isomorphism onto this component. -/
theorem asSubmodule_range_cubeEdgeStandardEval (h2 : IsUnit (2 : k)) :
    (cubeEdgeStandardEval k).range.asSubmodule =
      isotypicComponent k[Perm (Fin 4)] (cubeEdgeRepresentation k).asModule
        (standardRepresentation k (Fin 4)).asModule := by
  refine le_antisymm range_cubeEdgeStandardEval_le_isotypicComponent ?_
  intro x hx
  exact (Submodule.smul_mem_iff_of_isUnit
    ((cubeEdgeStandardEval k).range.asSubmodule.restrictScalars k) (h2.pow 4)).mp
      (smul_mem_range_cubeEdgeStandardEval hx)

/-- **The `V₄`-isotypic component of `k[Y]` has rank six** when `2` is not a zero divisor.
In particular it is six-dimensional over any field of characteristic different from `2`. -/
theorem finrank_isotypicComponent_cubeEdgeRepresentation_standardRepresentation [Nontrivial k]
    (h2 : IsLeftRegular (2 : k)) :
    Module.finrank k (isotypicComponent k[Perm (Fin 4)] (cubeEdgeRepresentation k).asModule
      (standardRepresentation k (Fin 4)).asModule) = 6 := by
  -- The range lies in the component and contains `16` times the component.
  let S := isotypicComponent k[Perm (Fin 4)] (cubeEdgeRepresentation k).asModule
    (standardRepresentation k (Fin 4)).asModule
  let T := (cubeEdgeStandardEval k).range.asSubmodule
  have hST := rank_le_of_isRightRegular (S.restrictScalars k) (T.restrictScalars k)
    (isLeftRegular_iff_isRegular.mp (h2.pow 4)).right fun _ hx ↦
      smul_mem_range_cubeEdgeStandardEval hx
  have hTS := Submodule.restrictScalars_mono k
    (range_cubeEdgeStandardEval_le_isotypicComponent (k := k))
  have hdim : Module.finrank k (S.restrictScalars k) = Module.finrank k (T.restrictScalars k) :=
    congrArg Cardinal.toNat (le_antisymm hST (Submodule.rank_mono hTS))
  rw [((Submodule.restrictScalarsEquiv k _ _ _).restrictScalars k).finrank_eq,
    ((Submodule.restrictScalarsEquiv k _ _ _).restrictScalars k).finrank_eq] at hdim
  refine hdim.trans ?_
  rw [← ((cubeEdgeStandardEval k).range.asModuleEquivAsSubmodule.restrictScalars k).finrank_eq,
    (cubeEdgeStandardEval k).range.toRepresentation.asModuleEquiv.finrank_eq,
    Representation.IntertwiningMap.range_toSubmodule,
    LinearMap.finrank_range_of_inj (cubeEdgeStandardEval_injective h2),
    Module.finrank_prod, finrank_augmentationSubrepresentation]
  simp

end Isotypic

/-! ### The trivial, two-dimensional and sign-twisted standard constituents -/

section Constituents

section CommSemiring

variable (k : Type*) [CommSemiring k]

open scoped Classical in
/-- **The trivial constituent of the edge representation**: the intertwiner `1 → k[Y]` sending
the scalar `c` to the constant function `c` on the edges, the identification of the trivial
representation with the invariant line followed by its inclusion. -/
noncomputable def cubeEdgeTrivial :
    (Representation.trivial k (Perm (Fin 4)) k).IntertwiningMap (cubeEdgeRepresentation k) :=
  haveI : Nonempty cubeEdgeSet := ⟨⟨_, mk_cubeBodyDiagonal_neg_mem_cubeEdgeSet (i := 0) (j := 1)
    (by decide)⟩⟩
  ((invariantLine k cubeRotationGroup cubeEdgeSet).subtype.toLinearMap ∘ₗ
      (invariantLineEquivTrivial k cubeRotationGroup cubeEdgeSet).symm.toLinearEquiv.toLinearMap)
    |>.intertwiningMap_of_isIntertwiningMap _ _ fun σ c ↦ by
      simp [cubeEdgeRepresentation_apply]

/-- The trivial constituent is the constant function `c` on the edges. -/
@[simp]
theorem coeff_cubeEdgeTrivial (c : k) (e : cubeEdgeSet) : (cubeEdgeTrivial k c).coeff e = c := by
  classical
  simp [cubeEdgeTrivial]

end CommSemiring

variable (k : Type*) [CommRing k]

/-- `1` when the matching `m` of `Fin 4` pairs the body diagonals through the two endpoints of an
edge, and `0` otherwise. -/
private noncomputable def matchingKernel (e : cubeEdgeSet) (m : Fin 3) : k :=
  Sym2.lift (α := Fin 3 → ℤˣ) (β := k)
    ⟨fun v w ↦ if symmetricGroupFourMatching m (cubeBodyDiagonalIndex v) =
        cubeBodyDiagonalIndex w then 1 else 0,
      fun _ _ ↦ if_congr ((symmetricGroupFourMatching_involutive m).eq_iff.trans eq_comm) rfl
        rfl⟩
    (e : Sym2 (Fin 3 → ℤˣ))

private theorem matchingKernel_smul (A : cubeRotationGroup) (e : cubeEdgeSet) (m : Fin 3) :
    matchingKernel k (A • e) (symmetricGroupFourMatchingHom (cubeBodyDiagonalHom A) m) =
      matchingKernel k e m := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ v w =>
    simp only [matchingKernel, coe_cubeRotationGroup_smul_cubeEdgeSet, Sym2.map_mk, Sym2.lift_mk,
      ← cubeBodyDiagonalHom_apply_cubeBodyDiagonalIndex,
      symmetricGroupFourMatching_symmetricGroupFourMatchingHom_apply, Perm.coe_mul,
      Function.comp_apply, Perm.inv_def, symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]

/-- **The copy of the two-dimensional representation `E` in the edge representation**: the
intertwiner `E → k[Y]` giving an edge the coefficient `u_m`, for `m` the perfect matching of the
body diagonals pairing the two diagonals through its endpoints
(`TauCeti.coeff_cubeEdgeTwoDimensional_mk`). The edges with a given matching are the four edges
parallel to one coordinate axis. -/
noncomputable def cubeEdgeTwoDimensional :
    (symmetricGroupFourTwoDimensionalRepresentation k).IntertwiningMap (cubeEdgeRepresentation k) :=
  (edgeKernelMap k (matchingKernel k) ∘ₗ
      (augmentationSubrepresentation k (Perm (Fin 3)) (Fin 3)).toSubmodule.subtype)
    |>.intertwiningMap_of_isIntertwiningMap _ _ fun σ u ↦ by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply,
        symmetricGroupFourTwoDimensionalRepresentation_apply, coe_standardRepresentation_apply]
      simpa using edgeKernelMap_ofMulAction k symmetricGroupFourMatchingHom (fun _ ↦ 1)
        (matchingKernel k) (fun A e m ↦ by rw [one_mul, matchingKernel_smul]) σ u

/-- The copy of `E` gives the edge `{v, w}` the coefficient `u_m`, for the matching `m` pairing
the body diagonals through `v` and `w`. -/
@[simp]
theorem coeff_cubeEdgeTwoDimensional_mk
    (u : (augmentationSubrepresentation k (Perm (Fin 3)) (Fin 3)).toSubmodule)
    {v w : Fin 3 → ℤˣ} (h : s(v, w) ∈ cubeEdgeSet) :
    (cubeEdgeTwoDimensional k u).coeff ⟨s(v, w), h⟩ =
      ∑ m, if symmetricGroupFourMatching m (cubeBodyDiagonalIndex v) = cubeBodyDiagonalIndex w
        then (u : MonoidAlgebra k (Fin 3)).coeff m else 0 := by
  simp [cubeEdgeTwoDimensional, coeff_edgeKernelMap, matchingKernel]

/-- The copy of `E` takes the same value on antipodal edges. -/
@[simp]
theorem coeff_cubeEdgeTwoDimensional_neg
    (u : (augmentationSubrepresentation k (Perm (Fin 3)) (Fin 3)).toSubmodule) (e : cubeEdgeSet) :
    (cubeEdgeTwoDimensional k u).coeff (-e) = (cubeEdgeTwoDimensional k u).coeff e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ v w => simp [neg_mk_cubeEdgeSet]

/-- `ε` at the body diagonal through an endpoint of an edge whose coordinates have product `ε`,
summed over the two endpoints. -/
private noncomputable def tetrahedronKernel (e : cubeEdgeSet) (j : Fin 4) : k :=
  Sym2.lift (α := Fin 3 → ℤˣ) (β := k)
    ⟨fun v w ↦ (if cubeBodyDiagonalIndex v = j then (((∏ i, v i : ℤˣ) : ℤ) : k) else 0) +
      (if cubeBodyDiagonalIndex w = j then (((∏ i, w i : ℤˣ) : ℤ) : k) else 0),
      fun _ _ ↦ add_comm _ _⟩
    (e : Sym2 (Fin 3 → ℤˣ))

private theorem tetrahedronKernel_smul (A : cubeRotationGroup) (e : cubeEdgeSet) (j : Fin 4) :
    ((Perm.sign (cubeBodyDiagonalHom A) : ℤ) : k) *
        tetrahedronKernel k (A • e) (cubeBodyDiagonalHom A j) = tetrahedronKernel k e j := by
  have hs : ((Perm.sign (cubeBodyDiagonalHom A) : ℤ) : k) *
      ((Perm.sign (cubeBodyDiagonalHom A) : ℤ) : k) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ v w =>
    simp only [tetrahedronKernel, coe_cubeRotationGroup_smul_cubeEdgeSet, Sym2.map_mk,
      Sym2.lift_mk, ← cubeBodyDiagonalHom_apply_cubeBodyDiagonalIndex,
      EmbeddingLike.apply_eq_iff_eq, prod_cubeRotationGroup_smul, Units.val_mul, Int.cast_mul,
      mul_add, mul_ite, ← mul_assoc, hs, one_mul, mul_zero]

/-- **The copy of the sign-twisted standard representation `sgn ⊗ V₄` in the edge
representation**: the intertwiner `sgn ⊗ V₄ → k[Y]` giving the edge `{v, w}` the coefficient
`ε_v d_i + ε_w d_j`, where `i` and `j` are the body diagonals through `v` and `w` and `ε_v = ±1`
is the product of the coordinates of `v` (`TauCeti.coeff_cubeEdgeSignStandard_mk`). Every edge
joins a vertex of the tetrahedron inscribed in the cube on which this product is `1` to a vertex
of the other one, so the coefficient is `d_i - d_j` for `v` on the first tetrahedron. A rotation
inducing an odd permutation of the diagonals exchanges the two tetrahedra, which is where the
sign twist comes from. -/
noncomputable def cubeEdgeSignStandard :
    (Representation.charTwist (signLinearCharacter k (Fin 4))
      (standardRepresentation k (Fin 4))).IntertwiningMap (cubeEdgeRepresentation k) :=
  (edgeKernelMap k (tetrahedronKernel k) ∘ₗ
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule.subtype)
    |>.intertwiningMap_of_isIntertwiningMap _ _ fun σ u ↦ by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply,
        Representation.charTwist_apply_apply, Submodule.coe_smul_of_tower,
        coe_standardRepresentation_apply, coe_signLinearCharacter_apply]
      exact edgeKernelMap_ofMulAction k (MonoidHom.id _) (fun σ ↦ ((Perm.sign σ : ℤ) : k))
        (tetrahedronKernel k) (tetrahedronKernel_smul k) σ u

/-- The copy of `sgn ⊗ V₄` gives the edge `{v, w}` the coefficient `ε_v d_i + ε_w d_j`, where `i`
and `j` are the body diagonals through `v` and `w` and `ε_v` is the product of the coordinates of
`v`. -/
@[simp]
theorem coeff_cubeEdgeSignStandard_mk
    (d : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule)
    {v w : Fin 3 → ℤˣ} (h : s(v, w) ∈ cubeEdgeSet) :
    (cubeEdgeSignStandard k d).coeff ⟨s(v, w), h⟩ =
      (((∏ i, v i : ℤˣ) : ℤ) : k) * (d : MonoidAlgebra k (Fin 4)).coeff (cubeBodyDiagonalIndex v) +
        (((∏ i, w i : ℤˣ) : ℤ) : k) *
          (d : MonoidAlgebra k (Fin 4)).coeff (cubeBodyDiagonalIndex w) := by
  simp [cubeEdgeSignStandard, coeff_edgeKernelMap, tetrahedronKernel, add_mul,
    Finset.sum_add_distrib]

/-- The copy of `sgn ⊗ V₄` takes opposite values on antipodal edges. -/
@[simp]
theorem coeff_cubeEdgeSignStandard_neg
    (d : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) (e : cubeEdgeSet) :
    (cubeEdgeSignStandard k d).coeff (-e) = -(cubeEdgeSignStandard k d).coeff e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ v w =>
    simp [neg_mk_cubeEdgeSet, Finset.prod_neg]
    ring

end Constituents

/-! ### The decomposition of the edge representation -/

section Decomposition

variable (k : Type*) [CommRing k]

/-- **The five constituents of the edge representation together**: the intertwiner
`1 ⊕ E ⊕ V₄ ⊕ V₄ ⊕ (sgn ⊗ V₄) → k[Y]` adding the trivial, two-dimensional, incidence, oriented
and sign-twisted standard copies. It is injective when `2` and `3` are not zero divisors
(`TauCeti.cubeEdgeDecompositionEval_injective`) and bijective when they are units
(`TauCeti.cubeEdgeRepresentationEquiv`). -/
noncomputable def cubeEdgeDecompositionEval :
    ((Representation.trivial k (Perm (Fin 4)) k).prod
      ((symmetricGroupFourTwoDimensionalRepresentation k).prod
        ((standardRepresentation k (Fin 4)).prod
          ((standardRepresentation k (Fin 4)).prod
            (Representation.charTwist (signLinearCharacter k (Fin 4))
              (standardRepresentation k (Fin 4))))))).IntertwiningMap
      (cubeEdgeRepresentation k) :=
  ((cubeEdgeTrivial k).toLinearMap.coprod ((cubeEdgeTwoDimensional k).toLinearMap.coprod
      ((cubeEdgeIncidence k).toLinearMap.coprod ((cubeEdgeOriented k).toLinearMap.coprod
        (cubeEdgeSignStandard k).toLinearMap))))
    |>.intertwiningMap_of_isIntertwiningMap _ _ fun σ x ↦ by
      simp only [LinearMap.coprod_apply, Representation.prod_apply_apply,
        Representation.IntertwiningMap.coe_toLinearMap,
        Representation.IntertwiningMap.isIntertwining, map_add]

/-- The evaluation of the five constituents at `(c, u, a, b, d)` adds the trivial copy of `c`, the
copy of `E` of `u`, the incidence copy of `a`, the oriented copy of `b` and the copy of
`sgn ⊗ V₄` of `d`. -/
@[simp]
theorem cubeEdgeDecompositionEval_apply
    (x : k × (augmentationSubrepresentation k (Perm (Fin 3)) (Fin 3)).toSubmodule ×
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule ×
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule ×
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) :
    cubeEdgeDecompositionEval k x =
      cubeEdgeTrivial k x.1 + cubeEdgeTwoDimensional k x.2.1 + cubeEdgeIncidence k x.2.2.1 +
        cubeEdgeOriented k x.2.2.2.1 + cubeEdgeSignStandard k x.2.2.2.2 := by
  simp [cubeEdgeDecompositionEval, add_assoc]

variable {k}

/-- The trivial, two-dimensional and incidence copies at the edge
`{cubeBodyDiagonal i, -cubeBodyDiagonal j}`. -/
private theorem coeff_cubeEdgeTwoDimensional_add_mk_cubeBodyDiagonal_neg (c : k)
    (u : (augmentationSubrepresentation k (Perm (Fin 3)) (Fin 3)).toSubmodule)
    (a : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule)
    {i j : Fin 4} (h : s(cubeBodyDiagonal i, -cubeBodyDiagonal j) ∈ cubeEdgeSet) :
    c + (cubeEdgeTwoDimensional k u).coeff ⟨_, h⟩ + (cubeEdgeIncidence k a).coeff ⟨_, h⟩ =
      c + (∑ m, if symmetricGroupFourMatching m i = j then
          (u : MonoidAlgebra k (Fin 3)).coeff m else 0) +
        ((a : MonoidAlgebra k (Fin 4)).coeff i + (a : MonoidAlgebra k (Fin 4)).coeff j) := by
  simp

/-- The oriented and sign-twisted copies at the edge `{cubeBodyDiagonal i, -cubeBodyDiagonal j}`. -/
private theorem coeff_cubeEdgeOriented_add_mk_cubeBodyDiagonal_neg
    (b d : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule)
    {i j : Fin 4} (h : s(cubeBodyDiagonal i, -cubeBodyDiagonal j) ∈ cubeEdgeSet) :
    (cubeEdgeOriented k b).coeff ⟨_, h⟩ + (cubeEdgeSignStandard k d).coeff ⟨_, h⟩ =
      ∑ l, (cubeEdgeOrientation ⟨_, h⟩ l : k) * (b : MonoidAlgebra k (Fin 4)).coeff l +
        ((d : MonoidAlgebra k (Fin 4)).coeff i - (d : MonoidAlgebra k (Fin 4)).coeff j) := by
  simp [Finset.prod_neg, sub_eq_add_neg]

/-- If the trivial, two-dimensional and incidence copies of `c`, `u` and `a` add up to zero on
every edge, then `c`, `u` and `a` vanish, once `2` and `3` are not zero divisors. -/
private theorem eq_zero_of_add_cubeEdgeTwoDimensional_add_eq_zero (h2 : IsLeftRegular (2 : k))
    (h3 : IsLeftRegular (3 : k)) {c : k}
    {u : (augmentationSubrepresentation k (Perm (Fin 3)) (Fin 3)).toSubmodule}
    {a : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule}
    (h : ∀ e, c + (cubeEdgeTwoDimensional k u).coeff e + (cubeEdgeIncidence k a).coeff e = 0) :
    c = 0 ∧ u = 0 ∧ a = 0 := by
  -- Read the hypothesis on one edge for each pair of body diagonals.
  have key (i j : Fin 4) (hij : i ≠ j) :=
    (coeff_cubeEdgeTwoDimensional_add_mk_cubeBodyDiagonal_neg c u a
      (mk_cubeBodyDiagonal_neg_mem_cubeEdgeSet hij)).symm.trans (h _)
  have e01 := key 0 1 (by decide)
  have e23 := key 2 3 (by decide)
  have e02 := key 0 2 (by decide)
  have e13 := key 1 3 (by decide)
  have e03 := key 0 3 (by decide)
  have e12 := key 1 2 (by decide)
  norm_num [Fin.sum_univ_three, Perm.mul_apply, swap_apply_of_ne_of_ne]
    at e01 e23 e02 e13 e03 e12
  have hsu : ∑ j, (u : MonoidAlgebra k (Fin 3)).coeff j = 0 := by simpa using u.property
  have hsa : ∑ j, (a : MonoidAlgebra k (Fin 4)).coeff j = 0 := by simpa using a.property
  rw [Fin.sum_univ_three] at hsu
  rw [Fin.sum_univ_four] at hsa
  set U := (u : MonoidAlgebra k (Fin 3)).coeff
  set A := (a : MonoidAlgebra k (Fin 4)).coeff
  have h4 : IsLeftRegular (4 : k) := by simpa [show (4 : k) = 2 ^ 2 by norm_num] using h2.pow 2
  -- Two pairs with the same matching give `a_i + a_j - a_k - a_l`.
  have ha0 : A 0 = 0 := h4.mul_left_eq_zero_iff.mp (by
    linear_combination (e01 - e23) + (e02 - e13) + (e03 - e12) + hsa)
  have ha1 : A 1 = 0 := h4.mul_left_eq_zero_iff.mp (by
    linear_combination (e01 - e23) - (e02 - e13) - (e03 - e12) + hsa)
  have ha2 : A 2 = 0 := h4.mul_left_eq_zero_iff.mp (by
    linear_combination -(e01 - e23) + (e02 - e13) - (e03 - e12) + hsa)
  have ha3 : A 3 = 0 := h4.mul_left_eq_zero_iff.mp (by
    linear_combination -(e01 - e23) - (e02 - e13) + (e03 - e12) + hsa)
  have hc : c = 0 := h3.mul_left_eq_zero_iff.mp (by
    linear_combination e01 + e02 + e03 - hsu - 3 * ha0 - ha1 - ha2 - ha3)
  have hu0 : U 0 = 0 := by linear_combination e01 - hc - ha0 - ha1
  have hu1 : U 1 = 0 := by linear_combination e03 - hc - ha0 - ha3
  have hu2 : U 2 = 0 := by linear_combination e02 - hc - ha0 - ha2
  refine ⟨hc, ?_, eq_zero_of_coeff_eq_zero ha0 ha1 ha2 ha3⟩
  ext j
  fin_cases j <;> simpa

/-- If the oriented and sign-twisted copies of `b` and `d` add up to zero on every edge, then `b`
and `d` vanish, once `2` is not a zero divisor. -/
private theorem eq_zero_of_cubeEdgeOriented_add_eq_zero (h2 : IsLeftRegular (2 : k))
    {b d : (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule}
    (h : ∀ e, (cubeEdgeOriented k b).coeff e + (cubeEdgeSignStandard k d).coeff e = 0) :
    b = 0 ∧ d = 0 := by
  -- Read the hypothesis on the edge `{cubeBodyDiagonal i, -cubeBodyDiagonal j}` for `i < j`.
  have key (i j : Fin 4) (hij : i ≠ j) :=
    (coeff_cubeEdgeOriented_add_mk_cubeBodyDiagonal_neg b d
      (mk_cubeBodyDiagonal_neg_mem_cubeEdgeSet hij)).symm.trans (h _)
  have e01 := key 0 1 (by decide)
  have e02 := key 0 2 (by decide)
  have e03 := key 0 3 (by decide)
  have e12 := key 1 2 (by decide)
  have e13 := key 1 3 (by decide)
  have e23 := key 2 3 (by decide)
  norm_num [Fin.sum_univ_four, cubeEdgeOrientation_mk, cubeBodyDiagonal_def, det_fin_three,
    dotProduct, Fin.sum_univ_three] at e01 e02 e03 e12 e13 e23
  have hsb : ∑ j, (b : MonoidAlgebra k (Fin 4)).coeff j = 0 := by simpa using b.property
  have hsd : ∑ j, (d : MonoidAlgebra k (Fin 4)).coeff j = 0 := by simpa using d.property
  rw [Fin.sum_univ_four] at hsb hsd
  set B := (b : MonoidAlgebra k (Fin 4)).coeff
  set D := (d : MonoidAlgebra k (Fin 4)).coeff
  have h4 : IsLeftRegular (4 : k) := by simpa [show (4 : k) = 2 ^ 2 by norm_num] using h2.pow 2
  have h8 : IsLeftRegular (8 : k) := by simpa [show (8 : k) = 2 ^ 3 by norm_num] using h2.pow 3
  have h32 : IsLeftRegular (32 : k) := by simpa [show (32 : k) = 2 ^ 5 by norm_num] using h2.pow 5
  -- The orientations cancel in the sum over the three edges at one diagonal.
  have hd0 : D 0 = 0 := h4.mul_left_eq_zero_iff.mp (by
    linear_combination e01 + e02 + e03 + hsd)
  have hd1 : D 1 = 0 := h4.mul_left_eq_zero_iff.mp (by
    linear_combination -e01 + e12 + e13 + hsd)
  have hd2 : D 2 = 0 := h4.mul_left_eq_zero_iff.mp (by
    linear_combination -e02 - e12 + e23 + hsd)
  have hd3 : D 3 = 0 := h4.mul_left_eq_zero_iff.mp (by
    linear_combination -e03 - e13 - e23 + hsd)
  have hb3 : B 3 = 0 := h32.mul_left_eq_zero_iff.mp (by
    linear_combination 8 * hsb - e12 + e02 - e01)
  have hb2 : B 2 = 0 := h8.mul_left_eq_zero_iff.mp (by
    linear_combination e01 - hd0 + hd1 + 8 * hb3)
  have hb1 : B 1 = 0 := h8.mul_left_eq_zero_iff.mp (by
    linear_combination -e02 + hd0 - hd2 + 8 * hb3)
  have hb0 : B 0 = 0 := h8.mul_left_eq_zero_iff.mp (by
    linear_combination e12 - hd1 + hd2 + 8 * hb3)
  exact ⟨eq_zero_of_coeff_eq_zero hb0 hb1 hb2 hb3, eq_zero_of_coeff_eq_zero hd0 hd1 hd2 hd3⟩

/-- **The five constituents of the edge representation are independent** when `2` and `3` are not
zero divisors: `TauCeti.cubeEdgeDecompositionEval` is injective. -/
theorem cubeEdgeDecompositionEval_injective (h2 : IsLeftRegular (2 : k))
    (h3 : IsLeftRegular (3 : k)) : Function.Injective (cubeEdgeDecompositionEval k) := by
  rw [← Representation.IntertwiningMap.coe_toLinearMap, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  rintro ⟨c, u, a, b, d⟩ hx
  have hcoeff (e : cubeEdgeSet) := congr(($hx).coeff e)
  simp only [Representation.IntertwiningMap.coe_toLinearMap, cubeEdgeDecompositionEval_apply,
    MonoidAlgebra.coeff_add, add_apply, coeff_cubeEdgeTrivial, MonoidAlgebra.coeff_zero,
    FunLike.coe_zero, Pi.zero_apply] at hcoeff
  -- On the antipodal edge the first three copies take the same value and the last two change
  -- sign, so the sum of the two coefficients sees only `c`, `u` and `a`, and their difference
  -- only `b` and `d`.
  have hneg (e : cubeEdgeSet) := hcoeff (-e)
  simp only [coeff_cubeEdgeTwoDimensional_neg, coeff_cubeEdgeIncidence_neg,
    coeff_cubeEdgeOriented_neg, coeff_cubeEdgeSignStandard_neg] at hneg
  obtain ⟨rfl, rfl, rfl⟩ := eq_zero_of_add_cubeEdgeTwoDimensional_add_eq_zero h2 h3 fun e ↦
    h2.mul_left_eq_zero_iff.mp (by linear_combination hcoeff e + hneg e)
  obtain ⟨rfl, rfl⟩ := eq_zero_of_cubeEdgeOriented_add_eq_zero h2 fun e ↦
    h2.mul_left_eq_zero_iff.mp (by linear_combination hcoeff e - hneg e)
  rfl

/-- An explicit preimage of `1536` times the edge `{cubeBodyDiagonal 0, -cubeBodyDiagonal 1}`
under `TauCeti.cubeEdgeDecompositionEval`, with integer components. -/
private theorem exists_cubeEdgeDecompositionEval_eq_smul_single :
    ∃ y, cubeEdgeDecompositionEval k y = (1536 : k) •
      MonoidAlgebra.single ⟨_, mk_cubeBodyDiagonal_neg_mem_cubeEdgeSet zero_ne_one⟩ 1 := by
  refine ⟨((128 : k),
    (128 : k) • (⟨_, single_sub_single_mem_augmentationSubrepresentation 0 1⟩ +
      ⟨_, single_sub_single_mem_augmentationSubrepresentation 0 2⟩),
    (192 : k) • (⟨_, single_sub_single_mem_augmentationSubrepresentation 0 2⟩ +
      ⟨_, single_sub_single_mem_augmentationSubrepresentation 1 3⟩),
    (24 : k) • ⟨_, single_sub_single_mem_augmentationSubrepresentation 2 3⟩,
    (192 : k) • ⟨_, single_sub_single_mem_augmentationSubrepresentation 0 1⟩), ?_⟩
  ext e
  obtain ⟨i, j, hij, he⟩ := exists_eq_mk_cubeBodyDiagonal_neg e
  obtain rfl : e = ⟨_, mk_cubeBodyDiagonal_neg_mem_cubeEdgeSet hij⟩ := Subtype.ext he
  rw [cubeEdgeDecompositionEval_apply, add_assoc (_ + _ + _)]
  simp only [MonoidAlgebra.coeff_add, add_apply, coeff_cubeEdgeTrivial]
  rw [coeff_cubeEdgeTwoDimensional_add_mk_cubeBodyDiagonal_neg,
    coeff_cubeEdgeOriented_add_mk_cubeBodyDiagonal_neg]
  simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, smul_apply,
    Finsupp.single_apply, Subtype.mk.injEq, mk_cubeBodyDiagonal_neg_inj]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | norm_num [Fin.sum_univ_three, Fin.sum_univ_four, cubeEdgeOrientation_mk,
        cubeBodyDiagonal_def, det_fin_three, dotProduct, Perm.mul_apply, swap_apply_of_ne_of_ne]

/-- **The five constituents span the edge representation** when `2` and `3` are units:
`TauCeti.cubeEdgeDecompositionEval` is surjective. -/
theorem cubeEdgeDecompositionEval_surjective (h2 : IsUnit (2 : k)) (h3 : IsUnit (3 : k)) :
    Function.Surjective (cubeEdgeDecompositionEval k) := by
  -- The range contains one edge, so every edge, since it is stable under the rotations and they
  -- act transitively on the edges.
  have hu : IsUnit (1536 : k) := by
    simpa [show (1536 : k) = 2 ^ 9 * 3 by norm_num] using (h2.pow 9).mul h3
  obtain ⟨y, hy⟩ := exists_cubeEdgeDecompositionEval_eq_smul_single (k := k)
  set e₀ : cubeEdgeSet := ⟨_, mk_cubeBodyDiagonal_neg_mem_cubeEdgeSet zero_ne_one⟩
  have h₀ : MonoidAlgebra.single e₀ (1 : k) =
      cubeEdgeDecompositionEval k (((hu.unit⁻¹ : kˣ) : k) • y) := by
    rw [map_smul, hy, smul_smul, hu.val_inv_mul, one_smul]
  have hmem (e : cubeEdgeSet) : MonoidAlgebra.single e (1 : k) ∈
      LinearMap.range (cubeEdgeDecompositionEval k).toLinearMap := by
    obtain ⟨A, rfl⟩ := MulAction.exists_smul_eq cubeRotationGroup e₀ e
    have hA : MonoidAlgebra.single (A • e₀) (1 : k) =
        cubeEdgeRepresentation k (cubeRotationEquiv A) (MonoidAlgebra.single e₀ 1) := by
      rw [cubeEdgeRepresentation_apply, MulEquiv.symm_apply_apply,
        Representation.ofMulAction_single]
    rw [hA, h₀, ← Representation.IntertwiningMap.isIntertwining]
    exact LinearMap.mem_range_self _ _
  rw [← Representation.IntertwiningMap.coe_toLinearMap, ← LinearMap.range_eq_top, eq_top_iff,
    ← (MonoidAlgebra.basis cubeEdgeSet k).span_eq, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  rw [SetLike.mem_coe, MonoidAlgebra.basis_apply]
  exact hmem e

/-- **The decomposition of the cube edge representation**
`k[Y] ≃ 1 ⊕ E ⊕ V₄ ⊕ V₄ ⊕ (sgn ⊗ V₄)`, whenever `2` and `3` are units. Its inverse adds the
explicit copies `TauCeti.cubeEdgeTrivial`, `TauCeti.cubeEdgeTwoDimensional`,
`TauCeti.cubeEdgeIncidence`, `TauCeti.cubeEdgeOriented` and `TauCeti.cubeEdgeSignStandard`
(`TauCeti.cubeEdgeRepresentationEquiv_symm_apply`). The two copies of `V₄` are the basis
`TauCeti.cubeEdgeStandardBasis` of its multiplicity space. Over a field of characteristic zero
the summands are irreducible. -/
noncomputable def cubeEdgeRepresentationEquiv (h2 : IsUnit (2 : k)) (h3 : IsUnit (3 : k)) :
    (cubeEdgeRepresentation k).Equiv
      ((Representation.trivial k (Perm (Fin 4)) k).prod
        ((symmetricGroupFourTwoDimensionalRepresentation k).prod
          ((standardRepresentation k (Fin 4)).prod
            ((standardRepresentation k (Fin 4)).prod
              (Representation.charTwist (signLinearCharacter k (Fin 4))
                (standardRepresentation k (Fin 4))))))) :=
  ((cubeEdgeDecompositionEval k).ofBijective
    ⟨cubeEdgeDecompositionEval_injective h2.isRegular.left h3.isRegular.left,
      cubeEdgeDecompositionEval_surjective h2 h3⟩).symm

/-- The inverse of `TauCeti.cubeEdgeRepresentationEquiv` is the sum of the five explicit
copies. -/
@[simp]
theorem cubeEdgeRepresentationEquiv_symm_apply (h2 : IsUnit (2 : k)) (h3 : IsUnit (3 : k))
    (x : k × (augmentationSubrepresentation k (Perm (Fin 3)) (Fin 3)).toSubmodule ×
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule ×
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule ×
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) :
    (cubeEdgeRepresentationEquiv h2 h3).symm x = cubeEdgeDecompositionEval k x :=
  (rfl)

end Decomposition

end TauCeti
