/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.RepresentationTheory.Symmetric.Specht.Straightening
import TauCeti.Combinatorics.Young.RowStandardTableau.Dominance
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The standard basis of the Specht module

The polytabloid `e_t` of a `μ`-tableau `t` is the signed sum, over the column group of `t`, of the
tabloids `{q t}`, and the Specht module `S^μ` is the span of all of them.  This file proves that
the polytabloids of the **standard** tableaux -- those increasing along rows and down columns --
are a basis of `S^μ` over `ℚ`, so its dimension is the number `f^μ` of standard Young tableaux of
shape `μ`.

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
unless `S ≤ T` in the dominance order on standard tableaux. Each diagonal entry is one, so this
square minor has determinant one over any commutative ring. Applying its inverse to the standard
tabloid coefficients of a vector recovers the coefficients of any combination of standard
polytabloids, proving linear independence without a spanning assumption.

## Spanning: the straightening algorithm

The second half is the straightening algorithm
`TauCeti.YoungTableau.polytabloid_mem_span_polytabloid_standard` of
`TauCeti/RepresentationTheory/Symmetric/Specht/Straightening.lean`, which rewrites an arbitrary
polytabloid as a rational combination of standard ones.  The polytabloids span `S^μ` by
definition, so the standard ones already do.

## Main results

* `TauCeti.YoungTableau.TabloidDominates.antisymm`: dominance both ways is equality of tabloids.
* `TauCeti.YoungTableau.tabloidDominates_relabel_of_mem_colSubgroup`: a column permutation of a
  standard tableau lowers its tabloid.
* `TauCeti.det_standardPolytabloidMatrix`: the standard tabloid coefficient minor has determinant
  one.
* `TauCeti.standardPolytabloidCoords`: the linear map recovering standard polytabloid coefficients
  from the ambient tabloid module.
* `TauCeti.linearIndependent_polytabloid`: the standard polytabloids are linearly independent over
  any commutative ring.
* `TauCeti.spechtSubrepresentation_eq_span_standard`: the standard polytabloids span the Specht
  module.
* `TauCeti.standardPolytabloidBasis`: **the standard basis** of the Specht module, with
  `TauCeti.spechtModuleStandardBasis` its partition-indexed form.
* `TauCeti.finrank_spechtSubrepresentation` and `TauCeti.finrank_spechtModule`: **`dim S^μ = f^μ`.**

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

/-! ### A column permutation lowers the tabloid of a standard tableau -/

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

/-- **A column permutation lowers the tabloid of a standard Young tableau.**  In each column of a
standard tableau the labels of the first rows are the smallest ones of the column, so moving them
about inside their columns can only push labels down. -/
theorem tabloidDominates_relabel_of_mem_colSubgroup (T : StandardYoungTableau μ)
    {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ colSubgroup T.toTableau) :
    TabloidDominates T.toTableau (relabel q T.toTableau) := by
  classical
  have hcol : ∀ k, colIndex T.toTableau (q k) = colIndex T.toTableau k := mem_colSubgroup.mp hq
  refine tabloidDominates_iff.mpr fun m i ↦ ?_
  -- index the labels of the relabelled tableau by their preimages
  have hreindex : rowCount (relabel q T.toTableau) m i =
      (Finset.univ.filter fun x : Fin μ.card ↦
        ((q x : Fin μ.card) : ℕ) < m ∧ rowIndex T.toTableau x ≤ i).card := by
    rw [rowCount_def]
    refine Finset.card_equiv (q⁻¹ : Equiv.Perm (Fin μ.card)) fun k ↦ ?_
    simp [rowIndex_relabel]
  -- both counts split over the columns of `T`
  have hmemJ : ∀ x : Fin μ.card,
      colIndex T.toTableau x ∈ Finset.image (colIndex T.toTableau) Finset.univ := fun x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [hreindex, rowCount_def,
    Finset.card_eq_sum_card_fiberwise (f := colIndex T.toTableau)
      (t := Finset.image (colIndex T.toTableau) Finset.univ) fun x _ ↦ hmemJ x,
    Finset.card_eq_sum_card_fiberwise (f := colIndex T.toTableau)
      (t := Finset.image (colIndex T.toTableau) Finset.univ) fun x _ ↦ hmemJ x]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  -- the labels of column `j` in the first `i + 1` rows, and their images under `q`
  set A : Finset (Fin μ.card) :=
    Finset.univ.filter fun x ↦ colIndex T.toTableau x = j ∧ rowIndex T.toTableau x ≤ i with hA
  have hleft : ((Finset.univ.filter fun x : Fin μ.card ↦
        ((q x : Fin μ.card) : ℕ) < m ∧ rowIndex T.toTableau x ≤ i).filter
      fun x ↦ colIndex T.toTableau x = j) =
      A.filter fun x ↦ ((q x : Fin μ.card) : ℕ) < m := by
    ext x
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hright : ((Finset.univ.filter fun x : Fin μ.card ↦
        (x : ℕ) < m ∧ rowIndex T.toTableau x ≤ i).filter fun x ↦ colIndex T.toTableau x = j) =
      A.filter fun x : Fin μ.card ↦ (x : ℕ) < m := by
    ext x
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hleft, hright]
  -- the image of `A` under `q` is another set of that many labels of the column
  have himage : (A.filter fun x : Fin μ.card ↦ ((q x : Fin μ.card) : ℕ) < m).card =
      ((A.image q).filter fun y : Fin μ.card ↦ (y : ℕ) < m).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ q.injective]
  rw [himage]
  refine card_filter_le_of_isLowerSet (S := Finset.univ.filter fun x ↦ colIndex T.toTableau x = j)
    (fun y hy ↦ ?_) (le_of_eq (Finset.card_image_of_injective _ q.injective))
    (fun x hx y hy hlt ↦ ?_) fun _ _ hxy hx ↦ (Fin.lt_def.mp hxy).trans hx
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hcol x]
    exact hx.1
  · simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    refine ⟨hy, le_of_lt (lt_of_lt_of_le ?_ hx.2)⟩
    exact (T.lt_iff_rowIndex_lt (hy.trans hx.1.symm)).mp hlt

/-- The polytabloid of a standard tableau is supported on the tabloids it dominates. -/
theorem polytabloid_coeff_eq_zero_of_not_tabloidDominates {R : Type*} [CommRing R]
    (T : StandardYoungTableau μ) {u : YoungTableau μ} (h : ¬ TabloidDominates T.toTableau u) :
    (polytabloid (R := R) T.toTableau).coeff (tabloid u) = 0 := by
  refine polytabloid_coeff_eq_zero_of_forall_ne _ fun q hq hqu ↦ h ?_
  exact (tabloidDominates_congr rfl ((tabloid_relabel q T.toTableau).trans hqu)).mp
    (tabloidDominates_relabel_of_mem_colSubgroup T hq)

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
  Matrix.of fun S T ↦ (polytabloid (R := R) T.toTableau).coeff (tabloid S.toTableau)

/-- The `(S, T)` entry is the coefficient of the tabloid of `S` in the polytabloid of `T`. -/
@[simp]
theorem standardPolytabloidMatrix_apply (S T : StandardYoungTableau μ) :
    standardPolytabloidMatrix R μ S T = (polytabloid (R := R) T.toTableau).coeff
      (tabloid S.toTableau) :=
  (rfl)

/-- The standard tabloid minor is unitriangular for dominance, hence has determinant one. -/
@[simp]
theorem det_standardPolytabloidMatrix : (standardPolytabloidMatrix R μ).det = 1 := by
  rw [← Matrix.det_transpose]
  refine (Matrix.det_eq_prod_diag_of_apply_eq_zero_of_not_le
    (N := (standardPolytabloidMatrix R μ)ᵀ) ?_).trans ?_
  · intro T S h
    exact polytabloid_coeff_eq_zero_of_not_tabloidDominates T
      (fun hdom ↦ h (StandardYoungTableau.le_iff_tabloidDominates.mpr hdom))
  · simp

/-- Recover the coefficients of a combination of standard polytabloids by applying the inverse
minor to its standard tabloid coefficients. This map is defined on the entire permutation module. -/
noncomputable def standardPolytabloidCoords :
    (permutationModule (R := R) (shapePartition μ)).V →ₗ[R] (StandardYoungTableau μ → R) :=
  (standardPolytabloidMatrix R μ)⁻¹.mulVecLin ∘ₗ LinearMap.pi fun S ↦
    (permutationModuleBasis (R := R) (shapePartition μ)).coord (tabloid S.toTableau)

/-- Only the coefficients of the standard tabloids of `v` enter the coordinate formula. -/
theorem standardPolytabloidCoords_apply (v : (permutationModule (R := R) (shapePartition μ)).V) :
    standardPolytabloidCoords R μ v =
      (standardPolytabloidMatrix R μ)⁻¹ *ᵥ fun S ↦ v.coeff (tabloid S.toTableau) :=
  (rfl)

/-- The recovered coordinate vector of a standard polytabloid is the corresponding unit vector. -/
@[simp]
theorem standardPolytabloidCoords_polytabloid (T : StandardYoungTableau μ) :
    (dsimp% only (standardPolytabloidCoords R μ (polytabloid (R := R) T.toTableau))) =
      Pi.single T 1 := by
  change (standardPolytabloidMatrix R μ)⁻¹ *ᵥ (standardPolytabloidMatrix R μ).col T = _
  rw [← Matrix.mulVec_single_one, Matrix.nonsing_inv_mulVec_mulVec (by simp)]

end

/-- **The standard polytabloids are linearly independent over any commutative ring.** -/
theorem linearIndependent_polytabloid {R : Type*} [CommRing R] (μ : YoungDiagram) :
    LinearIndependent R fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau := by
  apply LinearIndependent.of_comp (standardPolytabloidCoords R μ)
  simpa only [Function.comp_def, standardPolytabloidCoords_polytabloid] using
    Pi.linearIndependent_single_one (StandardYoungTableau μ) R


/-! ### The standard basis of the Specht module -/

open YoungTableau

/-- **The standard polytabloids span the Specht module.**  The polytabloids span `S^μ` by
definition, and every one of them is a combination of the standard ones by
`TauCeti.YoungTableau.polytabloid_mem_span_polytabloid_standard`. -/
theorem spechtSubrepresentation_eq_span_standard (μ : YoungDiagram) :
    (spechtSubrepresentation (R := ℚ) μ).toSubmodule =
      Submodule.span ℚ (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := ℚ)
        T.toTableau) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [spechtSubrepresentation_toSubmodule]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, rfl⟩
    exact polytabloid_mem_span_polytabloid_standard t
  · rintro _ ⟨T, rfl⟩
    exact polytabloid_mem_spechtSubrepresentation _

/-- **The standard basis theorem.**  The polytabloids of the standard `μ`-tableaux are a basis of
the Specht module `S^μ`: they are linearly independent by
`TauCeti.linearIndependent_polytabloid` and they span by
`TauCeti.spechtSubrepresentation_eq_span_standard`. -/
noncomputable def standardPolytabloidBasis (μ : YoungDiagram) :
    Module.Basis (StandardYoungTableau μ) ℚ (spechtSubrepresentation (R := ℚ) μ).toSubmodule :=
  (Module.Basis.span (linearIndependent_polytabloid (R := ℚ) μ)).map
    (LinearEquiv.ofEq _ _ (spechtSubrepresentation_eq_span_standard μ).symm)

-- The `simp` lemmas below state their left-hand sides through `dsimp% only` (#8315): the carrier
-- `(permutationModule _).V` of the coercion and of the submodule is indexed unreduced, as
-- `Rep.V` of a `Rep` structure literal, while `simp` reduces it to the underlying monoid
-- algebra before it looks a term up, so the plain form is never found.
/-- The basis vector of the standard polytabloid basis indexed by a standard Young tableau `T` is
the polytabloid of `T`. -/
@[simp]
theorem coe_standardPolytabloidBasis (μ : YoungDiagram) (T : StandardYoungTableau μ) :
    (dsimp% only (standardPolytabloidBasis μ T : (permutationModule (R := ℚ) (shapePartition
      μ)).V)) =
      polytabloid (R := ℚ) T.toTableau := by
  simp [standardPolytabloidBasis]

/-- **The standard basis of the Specht module `S^μ` of a partition `μ` of `n`**, the
partition-indexed packaging `TauCeti.spechtModule` of
`TauCeti.standardPolytabloidBasis`: `S^μ` has the polytabloids of the standard tableaux of shape
`YoungDiagram.ofPartition μ` as a basis. -/
noncomputable def spechtModuleStandardBasis {n : ℕ} (μ : n.Partition) :
    Module.Basis (StandardYoungTableau (ofPartition μ)) ℚ (spechtModule (R := ℚ) μ) :=
  standardPolytabloidBasis (ofPartition μ)

-- `simp` also rewrites the `FGModuleCat` carrier of `spechtModule μ` by
-- `FGModuleCat.of_carrier` before it looks this left-hand side up, so it is stated with that
-- rewrite applied as well.
/-- The basis vector of the standard basis of the Specht module `S^μ` indexed by a standard Young
tableau `T` is the polytabloid of `T`. -/
@[simp]
theorem coe_spechtModuleStandardBasis {n : ℕ} (μ : n.Partition)
    (T : StandardYoungTableau (ofPartition μ)) :
    (dsimp% only [FGModuleCat.of_carrier]
        (spechtModuleStandardBasis μ T : (permutationModule (R := ℚ) (shapePartition
          (ofPartition μ))).V)) =
      polytabloid (R := ℚ) T.toTableau :=
  coe_standardPolytabloidBasis (ofPartition μ) T

/-- **The dimension of the Specht module is the number of standard Young tableaux**, `dim S^μ =
f^μ`. -/
@[simp]
theorem finrank_spechtSubrepresentation (μ : YoungDiagram) :
    (dsimp% only (Module.finrank ℚ (spechtSubrepresentation (R := ℚ) μ).toSubmodule)) =
      standardCount μ := by
  rw [standardCount_def]
  exact Module.finrank_eq_card_basis (standardPolytabloidBasis μ)

-- Not a `simp` lemma: `simp` rewrites the carrier of `spechtModule μ` by
-- `FGModuleCat.of_carrier` to that of the Specht subrepresentation, and then
-- `finrank_spechtSubrepresentation` proves this statement, so no form of this left-hand side is
-- ever looked up.
/-- **The dimension of the Specht module `S^μ` of a partition `μ` of `n` is the number `f^μ` of
standard Young tableaux of shape `μ`.** -/
theorem finrank_spechtModule {n : ℕ} (μ : n.Partition) :
    Module.finrank ℚ (spechtModule (R := ℚ) μ) = standardCount (ofPartition μ) :=
  finrank_spechtSubrepresentation (ofPartition μ)

end TauCeti
