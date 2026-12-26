/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.SignedMurphy.Basis
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Faithful

import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RepresentationTheory.Symmetric.MurphyPairing

/-!
# Härterich's lemma: the kernel of the place action

The group algebra `R[𝔖_n]` acts on the tensor space `(R^d)^{⊗n}` by permuting the tensor places.
Härterich's lemma identifies the kernel of this action, over every commutative ring `R`, with the
span of Murphy's signed elements `y_st` (`TauCeti.signedMurphyElement`) whose common shape has
first row longer than `d`.

These elements lie in the kernel by the pigeonhole principle. The element `y_st = d(s)⁻¹ y_μ d(t)`
factors through the signed sum `y_μ` over the row group of the row-reading tableau, which contains
every transposition of the `μ₁` places in its first row. When `μ₁ > d`, every basis tensor `v_I`
repeats a letter at two of those places, so the transposition of those places fixes `v_I`; it
pairs off the terms of `y_μ v_I` with opposite signs. This argument is
`TauCeti.permTensorActionAlgHom_subgroupCharSum_sign_eq_zero`, and works over every commutative
ring, with no assumption that `2` is a nonzerodivisor.

Conversely, the `y_st` form a basis of `R[𝔖_n]` (`TauCeti.signedMurphyBasis`), so it suffices to
show that a combination `b = ∑ b_st y_st` of the elements with `μ₁ ≤ d` acting by zero has all
coefficients zero. For such `s`, the column word of `s`, whose letter at the place `k` is the
column of the label `k` in `s`, has letters below `d`. The coefficient of the basis tensor of the
column word of `s` in `y_ce` applied to that of `t` is Murphy's pairing `⟨x_{s′t′}, y_ce⟩`
(`TauCeti.repr_permTensorActionAlgHom_tensorPowerBasis`). By Murphy's pairing lemma
(`Nat.Partition.rowCount_le_of_sum_coeff_signedMurphyElement_ne_zero`,
`Nat.Partition.sum_coeff_signedMurphyElement_filter_colIndex_eq_one`) it is `1` for
`(c, e) = (s, t)`, and vanishes unless `s′ ⊴ c′` and `t′ ⊴ e′`. So these coefficients form a
unitriangular matrix, and the operators of the `y_st` with `μ₁ ≤ d` are linearly independent
(`Module.Basis.linearIndependent_of_sub_smul_mem_span_image_apply_lt`). Hence they form a basis of
the image of the place action (`TauCeti.signedMurphyRangeBasis`), whose rank over a nontrivial
ring is `∑_{μ₁ ≤ d} (f^μ)²`, with `f^μ` the number of standard `μ`-tableaux.

## Main results

* `TauCeti.permTensorActionAlgHom_signedMurphyElement_eq_zero`: if the first row of `μ` is longer
  than `d`, then `y_st` acts by zero on `(R^d)^{⊗n}`.
* `TauCeti.span_signedMurphyElement_le_ker_permTensorActionAlgHom`: the span of these signed
  Murphy elements lies in the kernel of the place action.
* `TauCeti.ker_permTensorActionAlgHom_eq_span_signedMurphy`: **Härterich's lemma**, the kernel of
  the place action is exactly this span.
* `TauCeti.linearIndependent_permTensorActionAlgHom_signedMurphyElement_rowLen_le` and
  `TauCeti.span_range_permTensorActionAlgHom_signedMurphyElement_rowLen_le`: the operators of
  the signed Murphy elements with first row of length at most `d` form a basis of the image of
  the place action.
* `TauCeti.signedMurphyRangeBasis`: that basis of the image of the place action, so the image is
  a free module.
* `TauCeti.finrank_range_permTensorActionAlgHom`: the rank of that image.

## References

* M. Härterich, *Murphy bases of generalized Temperley–Lieb algebras*, Arch. Math. 72 (1999),
  Lemma 3.
* S. Doty, *Schur–Weyl duality in positive characteristic*, Contemp. Math. 478 (2009), §6,
  Lemma 9, Proposition 11 and Corollary 12.
* G. E. Murphy, *The representations of Hecke algebras of type `A_n`*, J. Algebra 173 (1995),
  97–121, Lemma 4.16.
-/

public section

open scoped TensorProduct

namespace TauCeti

open StandardYoungTableau YoungTableau

variable {R : Type*} [CommRing R] {d n : ℕ}

/-- **Signed Murphy elements with a long first row kill tensor space.** If the first row of the
partition `μ` of `n` is longer than `d`, then Murphy's signed element `y_st` acts by zero on
`(R^d)^{⊗n}`, over every commutative ring `R`. -/
theorem permTensorActionAlgHom_signedMurphyElement_eq_zero {μ : n.Partition}
    (h : d < (YoungDiagram.ofPartition μ).rowLen 0)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    permTensorActionAlgHom R d n (signedMurphyElement R μ s t) = 0 := by
  classical
  set row := (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau
  -- The signed row sum of `t^μ` kills the tensor space on the labels of the diagram.
  have hrow : permTensorActionAlgHom R d (YoungDiagram.ofPartition μ).card
      (subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R _)) (rowSubgroup row)) = 0 :=
    permTensorActionAlgHom_subgroupCharSum_sign_eq_zero
      (X := Finset.univ.filter fun k => rowIndex row k = 0)
      (by rwa [card_filter_rowIndex_eq])
      fun i hi j hj => swap_mem_rowSubgroup (by simp_all)
  -- Hence so does `d(s)⁻¹ y_μ d(t)`, and transporting the labels to `Fin n` preserves this.
  have hrange := map_reindex_range_permTensorAction_asAlgebraHom R d n
    (YoungDiagram.card_ofPartition μ)
    (MonoidAlgebra.single (relabelPerm s.toTableau row)⁻¹ 1 *
      subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R _)) (rowSubgroup row) *
      MonoidAlgebra.single (relabelPerm t.toTableau row) 1)
  rw [← permTensorActionAlgHom_def, ← permTensorActionAlgHom_def, map_mul, map_mul, hrow,
    mul_zero, zero_mul, LinearMap.range_zero, Submodule.map_bot, eq_comm,
    LinearMap.range_eq_bot] at hrange
  rw [signedMurphyElement_def]
  exact hrange

variable (R d n) in
/-- **Härterich's lemma, the easy inclusion.** The span of Murphy's signed elements whose shape
has first row longer than `d` lies in the kernel of the place action of `R[𝔖_n]` on
`(R^d)^{⊗n}`, over every commutative ring `R`. -/
theorem span_signedMurphyElement_le_ker_permTensorActionAlgHom :
    Submodule.span R {a | ∃ (μ : n.Partition)
        (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)),
        d < (YoungDiagram.ofPartition μ).rowLen 0 ∧ a = signedMurphyElement R μ s t} ≤
      LinearMap.ker (permTensorActionAlgHom R d n).toLinearMap := by
  rw [Submodule.span_le]
  rintro _ ⟨μ, s, t, h, rfl⟩
  exact permTensorActionAlgHom_signedMurphyElement_eq_zero h s t

/-! ### The reverse inclusion -/

section Reverse

open YoungDiagram (ofPartition card_ofPartition)

/-- The column word of a standard tableau whose first row has at most `d` cells: its letter at the
place `k` is the column of the label `k`, that is the row filling of the transpose. -/
private def colWord {μ : n.Partition} (s : StandardYoungTableau (ofPartition μ))
    (h : (ofPartition μ).rowLen 0 ≤ d) (k : Fin n) : Fin d :=
  rowFilling s.transpose.toTableau (by rwa [YoungDiagram.colLen_transpose])
    (Fin.cast ((YoungDiagram.card_transpose _).trans (card_ofPartition μ)).symm k)

/-- Murphy's pairing of `y_st` with the column words of `s` and `t` is `1`. -/
private theorem sum_coeff_signedMurphyElement_colWord {μ : n.Partition}
    (s t : StandardYoungTableau (ofPartition μ)) (h : (ofPartition μ).rowLen 0 ≤ d) :
    ∑ σ : Equiv.Perm (Fin n) with (∀ k, colWord s h (σ k) = colWord t h k),
      (signedMurphyElement R μ s t).coeff σ = 1 := by
  simpa only [colWord, Fin.ext_iff, val_rowFilling, transpose_toTableau, rowIndex_transpose,
    Fin.cast_cast] using
    Nat.Partition.sum_coeff_signedMurphyElement_filter_colIndex_eq_one (R := R) μ s t

/-- If the pairing of `y_ce` with the column words of `s` and `t` is nonzero, then `s′ ⊴ c′` and
`t′ ⊴ e′` for the transposed tableaux. -/
private theorem rowCount_transpose_le_of_sum_coeff_colWord_ne_zero {μ ν : n.Partition}
    (s t : StandardYoungTableau (ofPartition μ)) (h : (ofPartition μ).rowLen 0 ≤ d)
    (c e : StandardYoungTableau (ofPartition ν))
    (hne : ∑ σ : Equiv.Perm (Fin n) with (∀ k, colWord s h (σ k) = colWord t h k),
      (signedMurphyElement R ν c e).coeff σ ≠ 0) :
    (∀ m i, rowCount s.transpose.toTableau m i ≤ rowCount c.transpose.toTableau m i) ∧
      ∀ m i, rowCount t.transpose.toTableau m i ≤ rowCount e.transpose.toTableau m i := by
  refine Nat.Partition.rowCount_le_of_sum_coeff_signedMurphyElement_ne_zero (R := R) ν c e
    s.transpose.toTableau t.transpose.toTableau
    ((YoungDiagram.card_transpose _).trans (card_ofPartition μ)) ?_
  simpa only [colWord, Fin.ext_iff, val_rowFilling] using hne

/-- The row counts of the transposes of the two tableaux of a basis index. Murphy's pairing is
triangular for the pointwise order on these counts. -/
private def transposeRowCounts (x : Σ μ : n.Partition, StandardYoungTableau (ofPartition μ) ×
    StandardYoungTableau (ofPartition μ)) : (ℕ → ℕ → ℕ) × (ℕ → ℕ → ℕ) :=
  (rowCount x.2.1.transpose.toTableau, rowCount x.2.2.transpose.toTableau)

/-- The row counts of the transposes determine a basis index. -/
private theorem transposeRowCounts_injective :
    Function.Injective (transposeRowCounts (n := n)) := by
  rintro ⟨μ, s, t⟩ ⟨ν, c, e⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hs := sigma_rowCount_transpose_injective (a₁ := ⟨_, s⟩) (a₂ := ⟨_, c⟩) h₁
  have ht := sigma_rowCount_transpose_injective (a₁ := ⟨_, t⟩) (a₂ := ⟨_, e⟩) h₂
  obtain rfl : μ = ν := YoungDiagram.ofPartition_injective (congrArg Sigma.fst hs)
  rw [eq_of_heq (Sigma.mk.inj hs).2, eq_of_heq (Sigma.mk.inj ht).2]

variable (R d n) in
/-- **The signed Murphy elements with a short first row act independently.** Over every
commutative ring `R`, the operators on `(R^d)^{⊗n}` given by Murphy's signed elements `y_st` whose
common shape has first row of length at most `d` are linearly independent. -/
theorem linearIndependent_permTensorActionAlgHom_signedMurphyElement_rowLen_le :
    LinearIndependent R fun x : {x : Σ μ : n.Partition, StandardYoungTableau (ofPartition μ) ×
        StandardYoungTableau (ofPartition μ) // (ofPartition x.1).rowLen 0 ≤ d} =>
      permTensorActionAlgHom R d n (signedMurphyElement R x.val.1 x.val.2.1 x.val.2.2) := by
  classical
  let I := {x : Σ μ : n.Partition, StandardYoungTableau (ofPartition μ) ×
    StandardYoungTableau (ofPartition μ) // (ofPartition x.1).rowLen 0 ≤ d}
  -- Read off the matrix entries of an operator at the column words of the pairs `(s, t)`.
  let entries : Module.End R (⨂[R] _ : Fin n, Fin d → R) →ₗ[R] I → R := LinearMap.pi fun y =>
    Matrix.entryLinearMap R R (colWord y.val.2.1 y.prop) (colWord y.val.2.2 y.prop) ∘ₗ
      (LinearMap.toMatrix (tensorPowerBasis R d n) (tensorPowerBasis R d n)).toLinearMap
  have hentries (x y : I) :
      entries (permTensorActionAlgHom R d n (signedMurphyElement R x.val.1 x.val.2.1 x.val.2.2)) y =
        ∑ σ : Equiv.Perm (Fin n) with
          (∀ k, colWord y.val.2.1 y.prop (σ k) = colWord y.val.2.2 y.prop k),
          (signedMurphyElement R x.val.1 x.val.2.1 x.val.2.2).coeff σ := by
    simp only [entries, LinearMap.pi_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Matrix.entryLinearMap_apply, LinearMap.toMatrix_apply,
      repr_permTensorActionAlgHom_tensorPowerBasis]
  -- These entries are unitriangular for the row counts of the transposes.
  refine .of_comp entries <| (Pi.basisFun R I).linearIndependent_of_sub_smul_mem_span_image_apply_lt
    (fun y => transposeRowCounts y.val) (u := 1) (fun _ => isRegular_one.right) fun x =>
      (Pi.basisFun R I).mem_span_image.mpr fun y hy => ?_
  have hy' : entries (permTensorActionAlgHom R d n
      (signedMurphyElement R x.val.1 x.val.2.1 x.val.2.2)) y - (Pi.single x 1 : I → R) y ≠ 0 := by
    simpa using hy
  -- The diagonal entries are `1`, so only pairs other than `x` remain.
  have hyx : y ≠ x := by
    rintro rfl
    exact hy' (by rw [hentries, sum_coeff_signedMurphyElement_colWord, Pi.single_eq_same, sub_self])
  rw [Pi.single_eq_of_ne hyx, sub_zero, hentries] at hy'
  have hle : transposeRowCounts y.val ≤ transposeRowCounts x.val :=
    rowCount_transpose_le_of_sum_coeff_colWord_ne_zero _ _ y.prop _ _ hy'
  exact hle.lt_of_ne fun h => hyx (Subtype.ext (transposeRowCounts_injective h))

variable (R d n) in
/-- **Härterich's lemma.** Over every commutative ring `R`, the kernel of the place action of
`R[𝔖_n]` on `(R^d)^{⊗n}` is the span of Murphy's signed elements `y_st` whose common shape has
first row longer than `d`. -/
theorem ker_permTensorActionAlgHom_eq_span_signedMurphy :
    LinearMap.ker (permTensorActionAlgHom R d n).toLinearMap =
      Submodule.span R {a | ∃ (μ : n.Partition)
        (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)),
        d < (YoungDiagram.ofPartition μ).rowLen 0 ∧ a = signedMurphyElement R μ s t} := by
  symm
  set B := signedMurphyBasis R n
  -- The long and short parts of the signed Murphy basis together span the group algebra.
  have hcod := Submodule.codisjoint_span_image_of_codisjoint B.span_eq
    (isCompl_compl (x := {x | d < (ofPartition x.1).rowLen 0})).codisjoint
  -- The short part meets the kernel trivially, as its operators are linearly independent.
  have hdisj := Submodule.range_ker_disjoint (f := (permTensorActionAlgHom R d n).toLinearMap)
    (linearIndependent_permTensorActionAlgHom_signedMurphyElement_rowLen_le R d n)
  refine (le_iff_eq_of_codisjoint_of_disjoint ?_ hdisj).mp
    (span_signedMurphyElement_le_ker_permTensorActionAlgHom R d n)
  convert hcod using 2
  · ext a
    simp [B, eq_comm]
  · ext a
    simp [B]

variable (R d n) in
/-- The image of the place action of `R[𝔖_n]` on `(R^d)^{⊗n}` is spanned by the operators of
Murphy's signed elements whose common shape has first row of length at most `d`; by
`TauCeti.linearIndependent_permTensorActionAlgHom_signedMurphyElement_rowLen_le` they form a
basis of it, `TauCeti.signedMurphyRangeBasis`. -/
theorem span_range_permTensorActionAlgHom_signedMurphyElement_rowLen_le :
    Submodule.span R (Set.range fun x : {x : Σ μ : n.Partition,
        StandardYoungTableau (ofPartition μ) × StandardYoungTableau (ofPartition μ) //
          (ofPartition x.1).rowLen 0 ≤ d} =>
        permTensorActionAlgHom R d n (signedMurphyElement R x.val.1 x.val.2.1 x.val.2.2)) =
      LinearMap.range (permTensorActionAlgHom R d n).toLinearMap := by
  rw [(signedMurphyBasis R n).range_eq_span_comp,
    Submodule.span_range_eq_span_range_comp_of_eq_zero
      (Subtype.val : {x : Σ μ : n.Partition, StandardYoungTableau (ofPartition μ) ×
        StandardYoungTableau (ofPartition μ) // (ofPartition x.1).rowLen 0 ≤ d} → _) fun x hx => ?_]
  · simp only [Function.comp_def, signedMurphyBasis_apply, AlgHom.toLinearMap_apply]
  · rw [Function.comp_apply, signedMurphyBasis_apply, AlgHom.toLinearMap_apply]
    exact permTensorActionAlgHom_signedMurphyElement_eq_zero (by simpa using hx) _ _

variable (R d n) in
/-- **The signed Murphy basis of the place image.** Over every commutative ring `R`, the operators
on `(R^d)^{⊗n}` of Murphy's signed elements `y_st` whose common shape has first row of length at
most `d` form a basis of the image of the place action of `R[𝔖_n]`. -/
noncomputable def signedMurphyRangeBasis :
    Module.Basis {x : Σ μ : n.Partition, StandardYoungTableau (ofPartition μ) ×
        StandardYoungTableau (ofPartition μ) // (ofPartition x.1).rowLen 0 ≤ d} R
      (LinearMap.range (permTensorActionAlgHom R d n).toLinearMap) :=
  (Module.Basis.span
    (linearIndependent_permTensorActionAlgHom_signedMurphyElement_rowLen_le R d n)).map
    (LinearEquiv.ofEq _ _ (span_range_permTensorActionAlgHom_signedMurphyElement_rowLen_le R d n))

/-- The vectors of the signed Murphy basis of the place image are the operators of Murphy's signed
elements. -/
@[simp]
theorem signedMurphyRangeBasis_apply (x : {x : Σ μ : n.Partition,
    StandardYoungTableau (ofPartition μ) × StandardYoungTableau (ofPartition μ) //
      (ofPartition x.1).rowLen 0 ≤ d}) :
    (signedMurphyRangeBasis R d n x : Module.End R (⨂[R] _ : Fin n, Fin d → R)) =
      permTensorActionAlgHom R d n (signedMurphyElement R x.val.1 x.val.2.1 x.val.2.2) := by
  simp [signedMurphyRangeBasis, Module.Basis.span_apply]

/-- The image of the place action is a free module, with basis `TauCeti.signedMurphyRangeBasis`. -/
instance : Module.Free R (LinearMap.range (permTensorActionAlgHom R d n).toLinearMap) :=
  .of_basis (signedMurphyRangeBasis R d n)

variable (R d n) in
/-- **The rank of the place image.** Over a nontrivial commutative ring `R`, the image of the
place action of `R[𝔖_n]` on `(R^d)^{⊗n}` has rank `∑ (f^μ)²`, the sum running over the partitions
`μ` of `n` whose first row has length at most `d`, where `f^μ` is the number of standard
`μ`-tableaux. -/
theorem finrank_range_permTensorActionAlgHom [Nontrivial R] :
    Module.finrank R (LinearMap.range (permTensorActionAlgHom R d n).toLinearMap) =
      ∑ μ : n.Partition with (ofPartition μ).rowLen 0 ≤ d,
        Fintype.card (StandardYoungTableau (ofPartition μ)) ^ 2 := by
  classical
  rw [Module.finrank_eq_card_basis (signedMurphyRangeBasis R d n),
    Fintype.card_congr (Equiv.subtypeSigmaEquiv
      (fun μ : n.Partition => StandardYoungTableau (ofPartition μ) ×
        StandardYoungTableau (ofPartition μ)) fun μ => (ofPartition μ).rowLen 0 ≤ d),
    Fintype.card_sigma,
    Finset.sum_subtype (p := fun μ : n.Partition => (ofPartition μ).rowLen 0 ≤ d) _
      fun μ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]]
  exact Finset.sum_congr rfl fun μ _ => by rw [Fintype.card_prod, sq]

end Reverse

end TauCeti
