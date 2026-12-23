/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.SignedMurphy.Basis
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Faithful

import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.StandardTableau.Order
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
`(c, e) = (s, t)`, and vanishes unless `s′ ⊴ c′` and `t′ ⊴ e′`. Choosing `(s, t)` with
`b_st ≠ 0` maximal for this order, the coefficient of that basis tensor in `b` applied to the
column word of `t` is `b_st`, which therefore vanishes. So the operators of the `y_st` with
`μ₁ ≤ d` form a basis of the image of the place action, whose rank over a nontrivial ring is
`∑_{μ₁ ≤ d} (f^μ)²`, with `f^μ` the number of standard `μ`-tableaux.

## Main results

* `TauCeti.permTensorActionAlgHom_signedMurphyElement_eq_zero`: if the first row of `μ` is longer
  than `d`, then `y_st` acts by zero on `(R^d)^{⊗n}`.
* `TauCeti.span_signedMurphyElement_le_ker_permTensorActionAlgHom`: the span of these signed
  Murphy elements lies in the kernel of the place action.
* `TauCeti.ker_permTensorActionAlgHom_eq_span_signedMurphy`: **Härterich's lemma**, the kernel of
  the place action is exactly this span.
* `TauCeti.linearIndependent_permTensorActionAlgHom_signedMurphyElement` and
  `TauCeti.span_range_permTensorActionAlgHom_signedMurphyElement`: the operators of the signed
  Murphy elements with first row of length at most `d` form a basis of the image of the place
  action.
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
place `k` is the column of the label `k`. -/
private def colWord {μ : n.Partition} (s : StandardYoungTableau (ofPartition μ))
    (h : (ofPartition μ).rowLen 0 ≤ d) (k : Fin n) : Fin d :=
  ⟨colIndex s.toTableau (Fin.cast (card_ofPartition μ).symm k),
    ((colIndex_lt_rowLen _ _).trans_le ((ofPartition μ).rowLen_anti 0 _ (Nat.zero_le _))).trans_le
      h⟩

/-- Murphy's pairing of `y_st` with the column words of `s` and `t` is `1`. -/
private theorem sum_coeff_signedMurphyElement_colWord {μ : n.Partition}
    (s t : StandardYoungTableau (ofPartition μ)) (h : (ofPartition μ).rowLen 0 ≤ d) :
    ∑ σ : Equiv.Perm (Fin n) with (∀ k, colWord s h (σ k) = colWord t h k),
      (signedMurphyElement R μ s t).coeff σ = 1 := by
  simpa only [colWord, Fin.mk.injEq] using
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
  simpa only [colWord, Fin.mk.injEq, transpose_toTableau, rowIndex_transpose, Fin.cast_cast]
    using hne

/-- The rows of the transpose of a standard tableau count the labels by column: from the labels
below `k` to those below `k + 1`, the count of labels in the first `i + 1` rows of the transpose
grows exactly when the label `k` lies in one of the first `i + 1` columns. -/
private theorem rowCount_transpose_succ {μ : n.Partition} (c : StandardYoungTableau (ofPartition μ))
    (k : Fin n) (i : ℕ) :
    rowCount c.transpose.toTableau ((k : ℕ) + 1) i = rowCount c.transpose.toTableau k i +
      if colIndex c.toTableau (Fin.cast (card_ofPartition μ).symm k) ≤ i then 1 else 0 := by
  simpa only [Fin.val_cast, transpose_toTableau, rowIndex_transpose, Fin.cast_cast] using
    rowCount_succ c.transpose.toTableau
      (Fin.cast ((YoungDiagram.card_transpose _).trans (card_ofPartition μ)).symm k) i

/-- Two standard tableaux of `n` cells whose transposes have the same row counts on the labels
`0, …, n - 1` put each label in the same column. -/
private theorem colIndex_eq_of_rowCount_transpose_eq {μ ν : n.Partition}
    {c : StandardYoungTableau (ofPartition μ)} {c' : StandardYoungTableau (ofPartition ν)}
    (h : ∀ m ≤ n, ∀ i < n,
      rowCount c.transpose.toTableau m i = rowCount c'.transpose.toTableau m i) (k : Fin n) :
    colIndex c.toTableau (Fin.cast (card_ofPartition μ).symm k) =
      colIndex c'.toTableau (Fin.cast (card_ofPartition ν).symm k) := by
  have hlt {ρ : n.Partition} (e : StandardYoungTableau (ofPartition ρ)) :
      colIndex e.toTableau (Fin.cast (card_ofPartition ρ).symm k) < n :=
    (colIndex_lt_rowLen _ _).trans_le
      (((ofPartition ρ).rowLen_le_card _).trans (card_ofPartition ρ).le)
  have hiff : ∀ i < n, colIndex c.toTableau (Fin.cast (card_ofPartition μ).symm k) ≤ i ↔
      colIndex c'.toTableau (Fin.cast (card_ofPartition ν).symm k) ≤ i := by
    intro i hi
    have h1 := h ((k : ℕ) + 1) k.isLt i hi
    rw [rowCount_transpose_succ, rowCount_transpose_succ, h k k.isLt.le i hi] at h1
    split_ifs at h1 with hc hc' hc' <;> constructor <;> intro <;> omega
  exact le_antisymm ((hiff _ (hlt c')).2 le_rfl) ((hiff _ (hlt c)).1 le_rfl)

/-- The columns of the labels of a standard tableau determine its shape. -/
private theorem eq_of_colIndex_eq {μ ν : n.Partition}
    {c : StandardYoungTableau (ofPartition μ)} {c' : StandardYoungTableau (ofPartition ν)}
    (h : ∀ k : Fin n, colIndex c.toTableau (Fin.cast (card_ofPartition μ).symm k) =
      colIndex c'.toTableau (Fin.cast (card_ofPartition ν).symm k)) :
    μ = ν := by
  -- A column of the shape has as many cells as labels in that column.
  have hcol {ρ : n.Partition} (e : StandardYoungTableau (ofPartition ρ)) (j : ℕ) :
      (ofPartition ρ).colLen j =
        (Finset.univ.filter fun k : Fin n =>
          colIndex e.toTableau (Fin.cast (card_ofPartition ρ).symm k) = j).card := by
    rw [← card_filter_colIndex_eq e.toTableau j]
    exact Finset.card_equiv (finCongr (card_ofPartition ρ)) fun y => by simp
  refine YoungDiagram.ofPartition_injective (YoungDiagram.transpose_eq_iff.mp
    (YoungDiagram.rowLen_injective (funext fun j => ?_)))
  simp only [YoungDiagram.rowLen_transpose, hcol c, hcol c', h]

/-- Two standard tableaux of the same shape putting each label in the same column are equal. -/
private theorem eq_of_colIndex_cast_eq {μ : n.Partition}
    {c c' : StandardYoungTableau (ofPartition μ)}
    (h : ∀ k : Fin n, colIndex c.toTableau (Fin.cast (card_ofPartition μ).symm k) =
      colIndex c'.toTableau (Fin.cast (card_ofPartition μ).symm k)) :
    c = c' :=
  StandardYoungTableau.colIndex_injective _ (funext fun y => by
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using h (Fin.cast (card_ofPartition μ) y))

/-- The sum, over the labels below `n` and the rows below `n`, of the row counts of the transposes
of the two tableaux of a basis index. It increases along Murphy's pairing order. -/
private def rowCountSum (x : Σ μ : n.Partition, StandardYoungTableau (ofPartition μ) ×
    StandardYoungTableau (ofPartition μ)) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range n,
    (rowCount x.2.1.transpose.toTableau m i + rowCount x.2.2.transpose.toTableau m i)

/-- **Murphy's pairing separates the maximal pairs.** If `y_ce` pairs nonzero with the column
words of `s` and `t`, then `s′ ⊴ c′` and `t′ ⊴ e′`; if moreover the row counts of `c′` and `e′` are
not larger in total than those of `s′` and `t′`, then `(c, e) = (s, t)`. -/
private theorem eq_of_sum_coeff_colWord_ne_zero {μ ν : n.Partition}
    (s t : StandardYoungTableau (ofPartition μ)) (h : (ofPartition μ).rowLen 0 ≤ d)
    (c e : StandardYoungTableau (ofPartition ν))
    (hne : ∑ σ : Equiv.Perm (Fin n) with (∀ k, colWord s h (σ k) = colWord t h k),
      (signedMurphyElement R ν c e).coeff σ ≠ 0)
    (hle : rowCountSum ⟨ν, c, e⟩ ≤ rowCountSum ⟨μ, s, t⟩) :
    (⟨ν, c, e⟩ : Σ μ : n.Partition, StandardYoungTableau (ofPartition μ) ×
      StandardYoungTableau (ofPartition μ)) = ⟨μ, s, t⟩ := by
  obtain ⟨h1, h2⟩ := rowCount_transpose_le_of_sum_coeff_colWord_ne_zero s t h c e hne
  have hpt (m : ℕ) : ∑ i ∈ Finset.range n,
      (rowCount s.transpose.toTableau m i + rowCount t.transpose.toTableau m i) ≤
        ∑ i ∈ Finset.range n,
          (rowCount c.transpose.toTableau m i + rowCount e.transpose.toTableau m i) :=
    Finset.sum_le_sum fun i _ => add_le_add (h1 m i) (h2 m i)
  -- The total row counts agree, hence so do the row counts themselves.
  have heq := le_antisymm (Finset.sum_le_sum fun m _ => hpt m) hle
  rw [Finset.sum_eq_sum_iff_of_le fun m _ => hpt m] at heq
  have hrc : ∀ m ≤ n, ∀ i < n,
      rowCount c.transpose.toTableau m i = rowCount s.transpose.toTableau m i ∧
        rowCount e.transpose.toTableau m i = rowCount t.transpose.toTableau m i := by
    intro m hm i hi
    have := (Finset.sum_eq_sum_iff_of_le fun i _ => add_le_add (h1 m i) (h2 m i)).mp
      (heq m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))) i (Finset.mem_range.mpr hi)
    exact ⟨by have := h1 m i; have := h2 m i; omega, by have := h1 m i; have := h2 m i; omega⟩
  -- Equal row counts of the transposes give equal columns, hence equal tableaux.
  have hc := colIndex_eq_of_rowCount_transpose_eq fun m hm i hi => (hrc m hm i hi).1
  have he := colIndex_eq_of_rowCount_transpose_eq fun m hm i hi => (hrc m hm i hi).2
  obtain rfl := eq_of_colIndex_eq hc
  rw [eq_of_colIndex_cast_eq hc, eq_of_colIndex_cast_eq he]

variable (R d n) in
/-- **The signed Murphy elements with a short first row act independently.** Over every
commutative ring `R`, the operators on `(R^d)^{⊗n}` given by Murphy's signed elements `y_st` whose
common shape has first row of length at most `d` are linearly independent. -/
theorem linearIndependent_permTensorActionAlgHom_signedMurphyElement :
    LinearIndependent R fun x : {x : Σ μ : n.Partition, StandardYoungTableau (ofPartition μ) ×
        StandardYoungTableau (ofPartition μ) // (ofPartition x.1).rowLen 0 ≤ d} =>
      permTensorActionAlgHom R d n (signedMurphyElement R x.val.1 x.val.2.1 x.val.2.2) := by
  classical
  refine Fintype.linearIndependent_iffₛ.mpr fun f f' hff' i => by_contra fun hi => ?_
  -- Choose `(s, t)` where the two coefficients differ, maximizing the row counts of the
  -- transposes.
  obtain ⟨y, hyS, hmax⟩ := Finset.exists_max_image ({y | f y ≠ f' y} : Finset _)
    (fun y => rowCountSum y.val) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyS hmax
  obtain ⟨⟨μ, s, t⟩, hy⟩ := y
  -- Read off the coefficient of `v_J` in the image of `v_I`, for the column words `I` of `t` and
  -- `J` of `s`: only the pair `(s, t)` contributes, with pairing `1`.
  have h0 := congrArg (fun φ => (tensorPowerBasis R d n).repr (φ (tensorPowerBasis R d n
    (colWord t hy))) (colWord s hy)) hff'
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, sum_apply, smul_apply,
    repr_permTensorActionAlgHom_tensorPowerBasis, smul_eq_mul] at h0
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h0
  simp only [← sub_mul] at h0
  rw [Finset.sum_eq_single_of_mem ⟨⟨μ, s, t⟩, hy⟩ (Finset.mem_univ _) fun z _ hzy => ?_,
    sum_coeff_signedMurphyElement_colWord, mul_one] at h0
  · exact hyS (sub_eq_zero.mp h0)
  obtain ⟨⟨ν, c', e'⟩, hz⟩ := z
  by_cases hfz : f ⟨⟨ν, c', e'⟩, hz⟩ = f' ⟨⟨ν, c', e'⟩, hz⟩
  · rw [hfz, sub_self, zero_mul]
  by_cases hπ : ∑ σ : Equiv.Perm (Fin n) with (∀ k, colWord s hy (σ k) = colWord t hy k),
      (signedMurphyElement R ν c' e').coeff σ = 0
  · rw [hπ, mul_zero]
  exact absurd (Subtype.ext (eq_of_sum_coeff_colWord_ne_zero s t hy c' e' hπ (hmax _ hfz))) hzy

variable (R d n) in
/-- **Härterich's lemma.** Over every commutative ring `R`, the kernel of the place action of
`R[𝔖_n]` on `(R^d)^{⊗n}` is the span of Murphy's signed elements `y_st` whose common shape has
first row longer than `d`. -/
theorem ker_permTensorActionAlgHom_eq_span_signedMurphy :
    LinearMap.ker (permTensorActionAlgHom R d n).toLinearMap =
      Submodule.span R {a | ∃ (μ : n.Partition)
        (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)),
        d < (YoungDiagram.ofPartition μ).rowLen 0 ∧ a = signedMurphyElement R μ s t} := by
  classical
  refine le_antisymm (fun a ha => ?_) (span_signedMurphyElement_le_ker_permTensorActionAlgHom R d n)
  set B := signedMurphyBasis R n
  -- Split the expansion of `a` in the signed Murphy basis by the length of the first row.
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x => d < (ofPartition x.1).rowLen 0) fun x => B.repr a x • B x
  rw [B.sum_repr a] at hsplit
  have hlong : ∑ x with d < (ofPartition x.1).rowLen 0, B.repr a x • B x ∈
      Submodule.span R {a | ∃ (μ : n.Partition)
        (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)),
        d < (YoungDiagram.ofPartition μ).rowLen 0 ∧ a = signedMurphyElement R μ s t} :=
    Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨x.1, x.2.1, x.2.2, (Finset.mem_filter.mp hx).2, signedMurphyBasis_apply R n x⟩)
  -- The part with a short first row also lies in the kernel, so it vanishes.
  have hfilter (x : Σ μ : n.Partition, StandardYoungTableau (ofPartition μ) ×
      StandardYoungTableau (ofPartition μ)) :
      x ∈ ({x | ¬d < (ofPartition x.1).rowLen 0} : Finset _) ↔
        (ofPartition x.1).rowLen 0 ≤ d := by
    simp
  have hshort : ∑ x with ¬d < (ofPartition x.1).rowLen 0, B.repr a x • B x ∈
      LinearMap.ker (permTensorActionAlgHom R d n).toLinearMap := by
    rw [eq_sub_of_add_eq' hsplit]
    exact sub_mem ha (span_signedMurphyElement_le_ker_permTensorActionAlgHom R d n hlong)
  rw [Finset.sum_subtype (F := inferInstance) _ hfilter, LinearMap.mem_ker, map_sum] at hshort
  simp only [map_smul, B, signedMurphyBasis_apply, AlgHom.toLinearMap_apply] at hshort
  have hg := Fintype.linearIndependent_iffₛ.mp
    (linearIndependent_permTensorActionAlgHom_signedMurphyElement R d n) _ 0
    (by simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] using hshort)
  have hzero : ∑ x with ¬d < (ofPartition x.1).rowLen 0, B.repr a x • B x = 0 := by
    rw [Finset.sum_subtype (F := inferInstance) _ hfilter]
    exact Finset.sum_eq_zero fun x _ => by simp only [B, hg x, Pi.zero_apply, zero_smul]
  rw [← hsplit, hzero, add_zero]
  exact hlong

variable (R d n) in
/-- The image of the place action of `R[𝔖_n]` on `(R^d)^{⊗n}` is spanned by the operators of
Murphy's signed elements whose common shape has first row of length at most `d`; by
`TauCeti.linearIndependent_permTensorActionAlgHom_signedMurphyElement` they form a basis of it. -/
theorem span_range_permTensorActionAlgHom_signedMurphyElement :
    Submodule.span R (Set.range fun x : {x : Σ μ : n.Partition,
        StandardYoungTableau (ofPartition μ) × StandardYoungTableau (ofPartition μ) //
          (ofPartition x.1).rowLen 0 ≤ d} =>
        permTensorActionAlgHom R d n (signedMurphyElement R x.val.1 x.val.2.1 x.val.2.2)) =
      LinearMap.range (permTensorActionAlgHom R d n).toLinearMap := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨a, rfl⟩
    rw [← (signedMurphyBasis R n).sum_repr a, map_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [map_smul, signedMurphyBasis_apply, AlgHom.toLinearMap_apply]
    by_cases h : d < (ofPartition x.1).rowLen 0
    · rw [permTensorActionAlgHom_signedMurphyElement_eq_zero h, smul_zero]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, not_lt.mp h⟩, rfl⟩)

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
  rw [← span_range_permTensorActionAlgHom_signedMurphyElement,
    finrank_span_eq_card (linearIndependent_permTensorActionAlgHom_signedMurphyElement R d n),
    Fintype.card_congr (Equiv.subtypeSigmaEquiv
      (fun μ : n.Partition => StandardYoungTableau (ofPartition μ) ×
        StandardYoungTableau (ofPartition μ)) fun μ => (ofPartition μ).rowLen 0 ≤ d),
    Fintype.card_sigma,
    Finset.sum_subtype (p := fun μ : n.Partition => (ofPartition μ).rowLen 0 ≤ d) _
      fun μ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]]
  exact Finset.sum_congr rfl fun μ _ => by rw [Fintype.card_prod, sq]

end Reverse

end TauCeti
