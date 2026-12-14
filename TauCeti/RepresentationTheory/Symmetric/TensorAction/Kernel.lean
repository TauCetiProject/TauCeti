/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.SignedMurphy
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Faithful

/-!
# Signed Murphy elements in the kernel of the place action

The group algebra `R[𝔖_n]` acts on the tensor space `(R^d)^{⊗n}` by permuting the tensor places.
Härterich's lemma identifies the kernel of this action, over every commutative ring `R`, with the
span of Murphy's signed elements `y_st` (`TauCeti.signedMurphyElement`) whose common shape has
first row longer than `d`. This file proves that these elements do lie in the kernel.

The reason is the pigeonhole principle. The element `y_st = d(s)⁻¹ y_μ d(t)` factors through the
signed sum `y_μ` over the row group of the row-reading tableau, which contains every transposition
of the `μ₁` places in its first row. When `μ₁ > d`, every basis tensor `v_I` repeats a letter at
two of those places, so the transposition of those places fixes `v_I`; it pairs off the terms of
`y_μ v_I` with opposite signs. This argument is
`TauCeti.permTensorActionAlgHom_subgroupCharSum_sign_eq_zero`, and works over every commutative
ring, with no assumption that `2` is a nonzerodivisor.

## Main results

* `TauCeti.permTensorActionAlgHom_signedMurphyElement_eq_zero`: if the first row of `μ` is longer
  than `d`, then `y_st` acts by zero on `(R^d)^{⊗n}`.
* `TauCeti.span_signedMurphyElement_le_ker_permTensorActionAlgHom`: the span of these signed
  Murphy elements lies in the kernel of the place action.

## References

* M. Härterich, *Murphy bases of generalized Temperley–Lieb algebras*, Arch. Math. 72 (1999),
  Lemma 3.
* S. Doty, *Schur–Weyl duality in positive characteristic*, Contemp. Math. 478 (2009), §6.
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

end TauCeti
