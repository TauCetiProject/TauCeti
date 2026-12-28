/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Combinatorics.Young.RowStandardTableau.Dominance
public import TauCeti.RepresentationTheory.Symmetric.Specht.Straightening
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.Algebra.MonoidAlgebra.ComapDomain
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The standard basis of the Specht module

The polytabloid `e_t` of a `μ`-tableau `t` is the signed sum, over the column group of `t`, of the
tabloids `{q t}`, and the Specht module `S^μ` is the span of all of them.  This file proves that
the polytabloids of the **standard** tableaux -- those increasing along rows and down columns --
are a basis of `S^μ` over any commutative ring `R`. Thus `S^μ` is finite free, and when `R` is
nontrivial its rank is the number `f^μ` of standard Young tableaux of shape `μ`.

## Linear independence

The first half is the triangularity of the standard polytabloids against the tabloid basis.  Order
the tabloids by **dominance**: `{t}` dominates `{u}` when, for every `m` and every `i`, at least as
many of the labels below `m` sit in the first `i + 1` rows of `t` as sit in the first `i + 1` rows
of `u` (`TauCeti.YoungTableau.rowCount`, `TauCeti.YoungTableau.TabloidDominates`).  Two facts about
that order do the work.

* **The tabloid of a standard tableau is the largest one occurring in its polytabloid**
  (`TauCeti.YoungTableau.tabloidDominates_relabel_of_mem_colSubgroup`).  Fix a column `j` and a row
  bound `i`.  The labels of `T` in column `j` and in the first `i + 1` rows are, because `T`
  increases down its columns, exactly the smallest ones of that column, so no other set of that
  many labels of the column has more members below a given `m`.  A column permutation `q` replaces
  them by another such set, and summing the resulting inequality over the columns is the claim.
* **A standard tableau is determined by its tabloid**
  (`TauCeti.StandardYoungTableau.rowIndex_injective`), since a standard tableau writes the labels
  of each row in increasing order.

With standard tabloids as rows and standard polytabloids as columns, an entry `(S, T)` vanishes
unless `S ≤ T` in the dominance order on standard tableaux. Applying
`Matrix.det_eq_prod_diag_of_apply_eq_zero_of_not_le` to the transpose gives the product of the
diagonal entries, all one, without choosing a total order. Thus the minor has determinant one over
any commutative ring. For a combination of standard polytabloids, applying the inverse minor to its
standard tabloid coefficients recovers the coefficients of the combination. This proves linear
independence without a spanning assumption.

## Spanning: the straightening algorithm

The second half is `TauCeti.spechtSubrepresentation_eq_span_standard` from
`TauCeti/RepresentationTheory/Symmetric/Specht/Straightening.lean`: over any commutative ring,
straightening writes every polytabloid as a linear combination of standard ones, so the standard
polytabloids span `S^μ`.

## Main results

* `TauCeti.YoungTableau.TabloidDominates.antisymm`: dominance both ways is equality of tabloids.
* `TauCeti.YoungTableau.tabloidDominates_relabel_of_mem_colSubgroup`: a column permutation of a
  column-increasing tableau lowers its tabloid.
* `TauCeti.det_standardPolytabloidMatrix`: the standard tabloid coefficient minor has determinant
  one.
* `TauCeti.standardPolytabloidCoords`: a linear map on the ambient tabloid module that recovers
  the coordinates of a Specht vector in the standard basis
  (`TauCeti.standardPolytabloidCoords_coe_apply`).
* `TauCeti.exists_tabloidForm_eq`: every linear functional on the Specht module is the pairing with
  a vector of the ambient tabloid module.
* `TauCeti.linearIndependent_polytabloid`: the standard polytabloids are linearly independent over
  any commutative ring.
* `TauCeti.standardPolytabloidBasis`: **the standard basis** of the Specht module, with
  `TauCeti.spechtModuleStandardBasis` its partition-indexed form.
* `TauCeti.finrank_spechtSubrepresentation` and `TauCeti.finrank_spechtModule`: the rank over a
  nontrivial commutative ring is `f^μ`.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Sections 7 and 8.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Sections 2.5 and 2.6.
-/

public section

namespace TauCeti

open YoungDiagram (ofPartition)
open scoped BigOperators

namespace YoungTableau

variable {μ : YoungDiagram}

/-! ### The dominance order on tabloids -/

/-- **Dominance depends on the tableaux only through their tabloids.** -/
theorem tabloidDominates_congr {t t' u u' : YoungTableau μ} (ht : tabloid t = tabloid t')
    (hu : tabloid u = tabloid u') : TabloidDominates t u ↔ TabloidDominates t' u' := by
  rw [tabloid_eq_iff_rowIndex_eq] at ht hu
  rw [tabloidDominates_iff, tabloidDominates_iff]
  exact forall_congr' fun m ↦ forall_congr' fun i ↦ by
    rw [rowCount_congr ht m i, rowCount_congr hu m i]

/-- **Dominance is antisymmetric up to equality of tabloids.** -/
theorem TabloidDominates.antisymm {t u : YoungTableau μ} (h : TabloidDominates t u)
    (h' : TabloidDominates u t) : tabloid t = tabloid u :=
  tabloid_eq_iff_rowIndex_eq.mpr
    (rowIndex_eq_of_rowCount_eq fun m _ i _ ↦ le_antisymm (tabloidDominates_iff.mp h' m i)
      (tabloidDominates_iff.mp h m i))

/-! ### A column permutation lowers the tabloid of a column-increasing tableau -/

/-- If `A` is a lower set of `S`, then no subset of `S` with at most as many members as `A` meets a
lower set `p` in more members than `A` does: either `p` contains all of `A`, and cardinality
settles it, or `p` misses a member of `A` and hence lies inside `A` already. -/
private theorem card_filter_le_of_isLowerSet {α : Type*} [LinearOrder α]
    {S A C : Finset α} {p : α → Prop} [DecidablePred p] (hCS : C ⊆ S) (hcard : C.card ≤ A.card)
    (hdown : ∀ x ∈ A, ∀ y ∈ S, y < x → y ∈ A) (hp : ∀ x y : α, y < x → p x → p y) :
    (C.filter p).card ≤ (A.filter p).card := by
  by_cases hall : ∀ x ∈ A, p x
  · rw [Finset.filter_true_of_mem hall]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  · obtain ⟨a, ha, hpa⟩ : ∃ a ∈ A, ¬ p a := by
      by_contra hc
      exact hall fun x hx ↦ not_not.mp fun hpx ↦ hc ⟨x, hx, hpx⟩
    refine Finset.card_le_card fun y hy ↦ ?_
    obtain ⟨hyC, hpy⟩ := Finset.mem_filter.mp hy
    have hlt : y < a := by
      rcases lt_trichotomy y a with h | h | h
      · exact h
      · exact absurd (h ▸ hpy) hpa
      · exact absurd (hp y a h hpy) hpa
    exact Finset.mem_filter.mpr ⟨hdown a ha y (hCS hyC) hlt, hpy⟩

/-- A column permutation lowers the tabloid of a column-increasing tableau: in each column, the
labels of the first rows are the smallest ones of that column. -/
theorem tabloidDominates_relabel_of_mem_colSubgroup (t : YoungTableau μ)
    (hinc : ∀ x y : Fin μ.card, colIndex t x = colIndex t y → rowIndex t x < rowIndex t y → x < y)
    {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ colSubgroup t) :
    TabloidDominates t (relabel q t) := by
  classical
  have hcol : ∀ k, colIndex t (q k) = colIndex t k := mem_colSubgroup.mp hq
  refine tabloidDominates_iff.mpr fun m i ↦ ?_
  -- index the labels of the relabelled tableau by their preimages
  have hreindex : rowCount (relabel q t) m i =
      (Finset.univ.filter fun x : Fin μ.card ↦
        ((q x : Fin μ.card) : ℕ) < m ∧ rowIndex t x ≤ i).card := by
    rw [rowCount_def]
    refine Finset.card_equiv (q⁻¹ : Equiv.Perm (Fin μ.card)) fun k ↦ ?_
    simp [rowIndex_relabel]
  -- both counts split over the columns of `t`
  have hmemJ : ∀ x : Fin μ.card, colIndex t x ∈ Finset.univ.image (colIndex t) := fun x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [hreindex, rowCount_def,
    Finset.card_eq_sum_card_fiberwise (f := colIndex t)
      (t := Finset.univ.image (colIndex t)) fun x _ ↦ hmemJ x,
    Finset.card_eq_sum_card_fiberwise (f := colIndex t)
      (t := Finset.univ.image (colIndex t)) fun x _ ↦ hmemJ x]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  -- the labels of column `j` in the first `i + 1` rows, and their images under `q`
  set A := Finset.univ.filter fun x ↦ colIndex t x = j ∧ rowIndex t x ≤ i with hA
  have hfilter (p : Fin μ.card → Prop) [DecidablePred p] :
      ((Finset.univ.filter fun x ↦ p x ∧ rowIndex t x ≤ i).filter fun x ↦ colIndex t x = j) =
        A.filter p := by
    simp only [hA, Finset.filter_filter]
    exact Finset.filter_congr fun _ _ ↦ by tauto
  rw [hfilter (fun x ↦ ((q x : Fin μ.card) : ℕ) < m), hfilter (fun x ↦ (x : ℕ) < m)]
  -- the image of `A` under `q` is another set of that many labels of the column
  have himage : (A.filter fun x : Fin μ.card ↦ ((q x : Fin μ.card) : ℕ) < m).card =
      ((A.image q).filter fun y : Fin μ.card ↦ (y : ℕ) < m).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ q.injective]
  rw [himage]
  refine card_filter_le_of_isLowerSet (S := Finset.univ.filter fun x ↦ colIndex t x = j)
    (Finset.image_subset_iff.mpr fun x hx ↦ ?_) (Finset.card_image_of_injective _ q.injective).le
    (fun x hx y hy hlt ↦ ?_) fun _ _ hxy hx ↦ (Fin.lt_def.mp hxy).trans hx
  · simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, hcol] at hx ⊢
    exact hx.1
  · simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    refine ⟨hy, le_trans ?_ hx.2⟩
    exact le_of_not_gt fun hxy ↦ hlt.not_gt (hinc x y (hx.1.trans hy.symm) hxy)

/-- The polytabloid of a column-increasing tableau is supported on the tabloids it dominates. -/
theorem polytabloid_coeff_eq_zero_of_not_tabloidDominates {R : Type*} [CommRing R]
    (t : YoungTableau μ)
    (hinc : ∀ x y : Fin μ.card, colIndex t x = colIndex t y → rowIndex t x < rowIndex t y → x < y)
    {u : YoungTableau μ} (h : ¬ TabloidDominates t u) :
    (polytabloid (R := R) t).coeff (tabloid u) = 0 := by
  refine polytabloid_coeff_eq_zero_of_forall_ne _ fun q hq hqu ↦ h ?_
  exact (tabloidDominates_congr rfl ((tabloid_relabel q t).trans hqu)).mp
    (tabloidDominates_relabel_of_mem_colSubgroup t hinc hq)

end YoungTableau

/-! ### The standard tabloid minor and polytabloid coordinates -/

open YoungTableau
open scoped Matrix

section

variable (R : Type*) [CommRing R] (μ : YoungDiagram)

/-- The square minor of the polytabloid expansion with rows indexed by standard tabloids and
columns indexed by standard polytabloids. -/
noncomputable def standardPolytabloidMatrix :
    Matrix (StandardYoungTableau μ) (StandardYoungTableau μ) R :=
  ((permutationModuleBasis (R := R) (shapePartition μ)).toMatrix
    (fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau)).submatrix
      (fun S ↦ tabloid S.toTableau) id

/-- In the tabloid basis, the minor selects the standard rows of the matrix of standard
polytabloids. -/
theorem standardPolytabloidMatrix_def :
    standardPolytabloidMatrix R μ =
      ((permutationModuleBasis (R := R) (shapePartition μ)).toMatrix
        (fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau)).submatrix
          (fun S ↦ tabloid S.toTableau) id :=
  (rfl)

/-- The `(S, T)` entry is the coefficient of the tabloid of `S` in the polytabloid of `T`. -/
@[simp]
theorem standardPolytabloidMatrix_apply (S T : StandardYoungTableau μ) :
    standardPolytabloidMatrix R μ S T = (polytabloid (R := R) T.toTableau).coeff
      (tabloid S.toTableau) := by
  rw [standardPolytabloidMatrix_def, Matrix.submatrix_apply, Module.Basis.toMatrix_apply,
    permutationModuleBasis, MonoidAlgebra.basis_repr, id_eq]

/-- The `(S, T)` entry vanishes unless `T` dominates `S`. -/
theorem standardPolytabloidMatrix_apply_eq_zero_of_not_le {S T : StandardYoungTableau μ}
    (h : ¬ S ≤ T) : standardPolytabloidMatrix R μ S T = 0 := by
  rw [standardPolytabloidMatrix_apply]
  exact polytabloid_coeff_eq_zero_of_not_tabloidDominates T.toTableau
    (fun _ _ hcol hrow ↦ T.lt_of_rowIndex_lt hcol hrow)
    (fun hdom ↦ h (StandardYoungTableau.le_iff_tabloidDominates.mpr hdom))

/-- The standard tabloid minor is unitriangular for dominance, hence has determinant one. -/
@[simp]
theorem det_standardPolytabloidMatrix : (standardPolytabloidMatrix R μ).det = 1 := by
  rw [← Matrix.det_transpose]
  refine (Matrix.det_eq_prod_diag_of_apply_eq_zero_of_not_le
    (N := (standardPolytabloidMatrix R μ)ᵀ) ?_).trans ?_
  · intro T S h
    rw [Matrix.transpose_apply, standardPolytabloidMatrix_apply_eq_zero_of_not_le R μ h]
  · simp

/-- Recover the coefficients of a combination of standard polytabloids by applying the inverse
minor to its standard tabloid coefficients. This map is defined on the entire permutation module. -/
noncomputable def standardPolytabloidCoords :
    (permutationModule (R := R) (shapePartition μ)).V →ₗ[R] (StandardYoungTableau μ → R) :=
  (standardPolytabloidMatrix R μ)⁻¹.mulVecLin ∘ₗ
    (MonoidAlgebra.basis (StandardYoungTableau μ) R).equivFun.toLinearMap ∘ₗ
    MonoidAlgebra.comapDomainOfFinite R (fun S : StandardYoungTableau μ ↦ tabloid S.toTableau)

/-- Only the coefficients of the standard tabloids of `v` enter the coordinate formula. -/
theorem standardPolytabloidCoords_apply (v : (permutationModule (R := R) (shapePartition μ)).V) :
    standardPolytabloidCoords R μ v =
      (standardPolytabloidMatrix R μ)⁻¹ *ᵥ fun S ↦ v.coeff (tabloid S.toTableau) := by
  rewrite [standardPolytabloidCoords, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  exact congrArg (standardPolytabloidMatrix R μ)⁻¹.mulVec <| funext fun S ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_apply,
      MonoidAlgebra.basis_repr, MonoidAlgebra.coeff_comapDomainOfFinite]

/-- The recovered coordinates are the unique solution of the standard tabloid equations. -/
theorem eq_standardPolytabloidCoords_iff (v : (permutationModule (R := R) (shapePartition μ)).V)
    (c : StandardYoungTableau μ → R) :
    c = standardPolytabloidCoords R μ v ↔
      standardPolytabloidMatrix R μ *ᵥ c = fun S ↦ v.coeff (tabloid S.toTableau) := by
  have hdet : IsUnit (standardPolytabloidMatrix R μ).det := by simp
  rw [standardPolytabloidCoords_apply, ← Matrix.toLinearEquiv_basisFun_symm_apply _ hdet,
    LinearEquiv.eq_symm_apply, Matrix.toLinearEquiv_basisFun_apply]

-- Before looking up these coordinate rules, `simp` reduces the permutation module's `Rep.V`
-- projection to the underlying monoid algebra. `dsimp% only` indexes the same reduced carrier.
/-- Multiplying the recovered coordinates by the minor returns the standard tabloid coefficients
of the original ambient vector. -/
@[simp]
theorem standardPolytabloidMatrix_mulVec_standardPolytabloidCoords
    (v : (permutationModule (R := R) (shapePartition μ)).V) :
    (dsimp% only (standardPolytabloidMatrix R μ *ᵥ standardPolytabloidCoords R μ v)) =
      fun S ↦ v.coeff (tabloid S.toTableau) :=
  (eq_standardPolytabloidCoords_iff R μ v _).mp rfl

/-- The recovered coordinate vector of a standard polytabloid is the corresponding unit vector. -/
@[simp]
theorem standardPolytabloidCoords_polytabloid (T : StandardYoungTableau μ) :
    (dsimp% only (standardPolytabloidCoords R μ (polytabloid (R := R) T.toTableau))) =
      Pi.single T 1 := by
  refine ((eq_standardPolytabloidCoords_iff R μ _ _).2 ?_).symm
  funext S
  rw [Matrix.mulVec_single_one, Matrix.col_apply, standardPolytabloidMatrix_apply]

end

/-- **The standard polytabloids are linearly independent over any commutative ring.** -/
theorem linearIndependent_polytabloid {R : Type*} [CommRing R] (μ : YoungDiagram) :
    LinearIndependent R fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau := by
  apply LinearIndependent.of_comp (standardPolytabloidCoords R μ)
  simpa only [Function.comp_def, standardPolytabloidCoords_polytabloid] using
    Pi.linearIndependent_single_one (StandardYoungTableau μ) R

/-! ### The standard basis of the Specht module -/

variable {R : Type*} [CommRing R]

/-- **The standard basis theorem.**  The polytabloids of the standard `μ`-tableaux are a basis of
the Specht module `S^μ`: they are linearly independent by
`TauCeti.linearIndependent_polytabloid` and they span by
`TauCeti.spechtSubrepresentation_eq_span_standard`. -/
noncomputable def standardPolytabloidBasis (μ : YoungDiagram) :
    Module.Basis (StandardYoungTableau μ) R (spechtSubrepresentation (R := R) μ).toSubmodule :=
  Module.Basis.ofSpanEq (linearIndependent_polytabloid (R := R) μ)
    (spechtSubrepresentation_eq_span_standard μ).symm

-- The `simp` lemmas below state their left-hand sides through `dsimp% only` (#8315): the carrier
-- `(permutationModule _).V` of the coercion and of the submodule is indexed unreduced, as
-- `Rep.V` of a `Rep` structure literal, while `simp` reduces it to the underlying monoid
-- algebra before it looks a term up, so the plain form is never found.
/-- The basis vector of the standard polytabloid basis indexed by a standard Young tableau `T` is
the polytabloid of `T`. -/
@[simp]
theorem coe_standardPolytabloidBasis (μ : YoungDiagram) (T : StandardYoungTableau μ) :
    (dsimp% only (standardPolytabloidBasis (R := R) μ T :
      (permutationModule (R := R) (shapePartition μ)).V)) =
      polytabloid (R := R) T.toTableau :=
  Module.Basis.coe_ofSpanEq _ _ T

/-- On the Specht module, the ambient recovery map gives the standard basis coordinates. -/
@[simp]
theorem standardPolytabloidCoords_coe_apply (μ : YoungDiagram)
    (v : (spechtSubrepresentation (R := R) μ).toSubmodule) (T : StandardYoungTableau μ) :
    (dsimp% only (standardPolytabloidCoords R μ v T)) =
      (standardPolytabloidBasis (R := R) μ).repr v T := by
  let f := (standardPolytabloidCoords R μ).comp
    (spechtSubrepresentation (R := R) μ).toSubmodule.subtype
  refine ((standardPolytabloidBasis (R := R) μ).repr_apply_eq f f.map_add f.map_smul ?_ v T).symm
  intro S
  simp only [f, LinearMap.comp_apply, Submodule.subtype_apply, coe_standardPolytabloidBasis,
    standardPolytabloidCoords_polytabloid, Finsupp.coe_single]

/-- **Every linear functional on the Specht module `S^μ` is the pairing with a vector of `M^μ`**
for the tabloid form, over every commutative ring. The form on `S^μ` itself need not be perfect, so
the vector cannot always be taken in `S^μ`. -/
theorem exists_tabloidForm_eq (μ : YoungDiagram)
    (φ : Module.Dual R (spechtSubrepresentation (R := R) μ).toSubmodule) :
    ∃ x : (permutationModule (R := R) (shapePartition μ)).V,
      ∀ w : (spechtSubrepresentation (R := R) μ).toSubmodule,
        tabloidForm (R := R) (shapePartition μ) x w = φ w := by
  classical
  let ψ : Module.Dual R (MonoidAlgebra R (Equiv.Perm (Fin μ.card) ⧸
      youngSubgroup (shapePartition μ))) :=
    φ ∘ₗ (standardPolytabloidBasis (R := R) μ).equivFun.symm.toLinearMap ∘ₗ
      standardPolytabloidCoords R μ
  let x := (MonoidAlgebra.basis _ R).toDualEquiv.symm ψ
  have hx : tabloidForm (R := R) (shapePartition μ) x = ψ :=
    (MonoidAlgebra.basis _ R).ext fun q => by
      simp only [MonoidAlgebra.basis_apply]
      rw [permutationForm_single_right, mul_one]
      exact Module.Dual.coeff_basis_toDualEquiv_symm_apply ψ q
  refine ⟨x, fun w => ?_⟩
  have hw : standardPolytabloidCoords R μ w = (standardPolytabloidBasis (R := R) μ).equivFun w :=
    funext fun T => standardPolytabloidCoords_coe_apply μ w T
  rw [hx]
  refine congrArg φ ?_
  rw [LinearMap.comp_apply, hw]
  exact LinearEquiv.symm_apply_apply _ _

/-- The Specht module is free on the standard tableaux, even over the zero ring. -/
instance (μ : YoungDiagram) :
    Module.Free R (spechtSubrepresentation (R := R) μ).toSubmodule :=
  Module.Free.of_basis (standardPolytabloidBasis (R := R) μ)

/-- **The standard basis of the Specht module `S^μ` of a partition `μ` of `n`**, the
partition-indexed packaging `TauCeti.spechtModule` of
`TauCeti.standardPolytabloidBasis`: `S^μ` has the polytabloids of the standard tableaux of shape
`YoungDiagram.ofPartition μ` as a basis. -/
noncomputable def spechtModuleStandardBasis {n : ℕ} (μ : n.Partition) :
    Module.Basis (StandardYoungTableau (ofPartition μ)) R (spechtModule (R := R) μ) :=
  standardPolytabloidBasis (R := R) (ofPartition μ)

-- `simp` also rewrites the `FGModuleCat` carrier of `spechtModule μ` by
-- `FGModuleCat.of_carrier` before it looks this left-hand side up, so it is stated with that
-- rewrite applied as well.
/-- The basis vector of the standard basis of the Specht module `S^μ` indexed by a standard Young
tableau `T` is the polytabloid of `T`. -/
@[simp]
theorem coe_spechtModuleStandardBasis {n : ℕ} (μ : n.Partition)
    (T : StandardYoungTableau (ofPartition μ)) :
    (dsimp% only [FGModuleCat.of_carrier]
        (spechtModuleStandardBasis (R := R) μ T :
          (permutationModule (R := R) (shapePartition (ofPartition μ))).V)) =
      polytabloid (R := R) T.toTableau :=
  coe_standardPolytabloidBasis (R := R) (ofPartition μ) T

/-- Over a nontrivial commutative ring, the rank of the Specht module is the number of standard
Young tableaux of its shape. -/
@[simp]
theorem finrank_spechtSubrepresentation [Nontrivial R] (μ : YoungDiagram) :
    (dsimp% only (Module.finrank R (spechtSubrepresentation (R := R) μ).toSubmodule)) =
      standardCount μ := by
  rw [standardCount_def]
  exact Module.finrank_eq_card_basis (standardPolytabloidBasis (R := R) μ)

-- Not a `simp` lemma: `simp` rewrites the carrier of `spechtModule μ` by
-- `FGModuleCat.of_carrier` to that of the Specht subrepresentation, and then
-- `finrank_spechtSubrepresentation` proves this statement, so no form of this left-hand side is
-- ever looked up.
/-- Over a nontrivial commutative ring, the Specht module of a partition `μ` has rank `f^μ`,
the number of standard Young tableaux of shape `μ`. -/
theorem finrank_spechtModule [Nontrivial R] {n : ℕ} (μ : n.Partition) :
    Module.finrank R (spechtModule (R := R) μ) = standardCount (ofPartition μ) :=
  finrank_spechtSubrepresentation (R := R) (ofPartition μ)

end TauCeti
