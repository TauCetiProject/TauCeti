/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.BisetProduct
public import TauCeti.RepresentationTheory.OfMulAction.Biset.Tensor
import TauCeti.RepresentationTheory.OfMulAction

/-!
# The tensor product of two permutation modules is the permutation module of the balanced product

Let `H` be a group, `X` a set with a right action of `H` (written as a left action of `Hᵐᵒᵖ`,
`x · h = op h • x`) and `Y` a set with a left action of `H`. Over a commutative ring `k`, the free
module `k[X]` is a right module over the group algebra `k[H]` and `k[Y]` is a left module, and

`k[X] ⊗_{k[H]} k[Y] ≃ k[X ×_H Y]`, `[x] ⊗ [y] ↦ [⟦x, y⟧]`,

where `X ×_H Y` is the balanced product `TauCeti.BisetProduct H X Y`: tensoring permutation
bimodules is composition of bisets. No finiteness is assumed.

As in Mathlib's induced representation `Representation.IndV` and its functor
`Rep.coinvariantsTensor`, the tensor product over `k[H]` is formed as the module of coinvariants
of a representation of `H` on `k[X] ⊗[k] k[Y]`. Here it is `Representation.bisetTprod` applied to
the permutation representation `Representation.ofMulAction k H Y`, in which `h` sends `[x] ⊗ [y]`
to `[x · h⁻¹] ⊗ [h • y]`: its coinvariants are the quotient of `k[X] ⊗[k] k[Y]` by the submodule
spanned by the balancing relations `(a · h) ⊗ b - a ⊗ (h • b)`
(`Representation.coinvariantsKer_bisetTprod_eq_span`).

A left action on `X` commuting with the right action of `H` acts on both sides, through the first
tensor factor (`Representation.bisetTensor`) and through `TauCeti.BisetProduct`'s residual left
action, and the equivalence intertwines the two; likewise for a right action on `Y` commuting with
the left action of `H`. So for an `(L, H)`-biset `X` and an `(H, M)`-biset `Y` the equivalence is
an isomorphism of `(k[L], k[M])`-bimodules. This is the step that turns a decomposition of a biset
into pieces `X ×_H Y` into a decomposition of its permutation bimodule into tensor products, as in
the proof of the Mackey formula for Harish-Chandra induction and restriction.

## Main definitions

* `TauCeti.BisetProduct.coinvariantsTprodLEquiv k H X Y`: the equivalence
  `k[X] ⊗_{k[H]} k[Y] ≃ₗ[k] k[X ×_H Y]`.
* `TauCeti.BisetProduct.coinvariantsTprodRight k H X Y M`: the representation of `Mᵐᵒᵖ` on
  `k[X] ⊗_{k[H]} k[Y]` through the second factor. It commutes with the representation
  `Representation.bisetTensor` of `L` through the first factor
  (`TauCeti.BisetProduct.commute_bisetTensor_coinvariantsTprodRight`).
* `TauCeti.BisetProduct.coinvariantsTprodLeftEquiv`,
  `TauCeti.BisetProduct.coinvariantsTprodRightEquiv`: the equivalence as an equivalence of
  representations of `L` and of `Mᵐᵒᵖ`, with the permutation representations on `X ×_H Y`.

## References

* S. Bouc, *Biset functors for finite groups*, Lecture Notes in Math. **1990**, Springer, 2010,
  Chapters 1 and 2 (the permutation bimodule of a biset, the composition `X ×_H Y` of bisets, and
  the isomorphism `k[X] ⊗_{k[H]} k[Y] ≃ k[X ×_H Y]`).
* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations* (2015),
  §9, Theorem 9.6 and Lemmas 9.9–9.11 (the Mackey formula from a decomposition of the biset
  `U\G/V`).
-/

public noncomputable section

open MonoidAlgebra MulOpposite Representation
open scoped TensorProduct

namespace TauCeti.BisetProduct

variable {k H X Y : Type*} [CommRing k] [Group H] [MulAction Hᵐᵒᵖ X] [MulAction H Y]

/-! ### The linearization equivalence -/

variable (k H X Y) in
/-- The `k`-bilinear map `k[X] × k[Y] → k[X ×_H Y]`, `([x], [y]) ↦ [⟦x, y⟧]`. -/
private def linearizationBilin : k[X] →ₗ[k] k[Y] →ₗ[k] k[BisetProduct H X Y] :=
  Finsupp.linearCombination k (fun x ↦ mapDomainLinearMap k k (mk H x)) ∘ₗ
    (coeffLinearEquiv k).toLinearMap

private theorem linearizationBilin_single_single (x : X) (y : Y) (r s : k) :
    linearizationBilin k H X Y (single x r) (single y s) = single (mk H x y) (r * s) := by
  simp [linearizationBilin]

variable (k H X Y) in
/-- The `k`-linear map `k[X ×_H Y] → k[X] ⊗_{k[H]} k[Y]`, `[⟦x, y⟧] ↦ [x] ⊗ [y]`. -/
private def linearizationInv :
    k[BisetProduct H X Y] →ₗ[k] ((ofMulAction k H Y).bisetTprod X).Coinvariants :=
  Finsupp.linearCombination k
      (lift (fun x y ↦ Coinvariants.mk ((ofMulAction k H Y).bisetTprod X)
          (single x 1 ⊗ₜ single y 1)) fun h x y ↦ by
        rw [coinvariants_mk_single_op_smul_tmul, ofMulAction_single]) ∘ₗ
    (coeffLinearEquiv k).toLinearMap

private theorem linearizationInv_single_mk (x : X) (y : Y) (r : k) :
    linearizationInv k H X Y (single (mk H x y) r) =
      Coinvariants.mk ((ofMulAction k H Y).bisetTprod X) (single x r ⊗ₜ single y 1) := by
  simp [linearizationInv, ← map_smul, TensorProduct.smul_tmul']

variable (k H X Y) in
/-- **Linearization of the balanced product of bisets**: for a right `H`-set `X` and a left
`H`-set `Y`, the tensor product `k[X] ⊗_{k[H]} k[Y]` of the two permutation modules, formed as the
coinvariants of `Representation.bisetTprod`, is the free module `k[X ×_H Y]` on the balanced
product, by `[x] ⊗ [y] ↦ [⟦x, y⟧]`. -/
def coinvariantsTprodLEquiv :
    ((ofMulAction k H Y).bisetTprod X).Coinvariants ≃ₗ[k] k[BisetProduct H X Y] :=
  LinearEquiv.ofLinearMap
    (Coinvariants.lift _ (TensorProduct.lift (linearizationBilin k H X Y)) fun h ↦ by
      ext x y
      simp [linearizationBilin_single_single, ← mk_op_smul])
    (linearizationInv k H X Y)
    (by
      ext z
      induction z using ind with
      | h x y => simp [linearizationInv_single_mk, linearizationBilin_single_single])
    (by
      ext x y
      simp [linearizationInv_single_mk, linearizationBilin_single_single])

@[simp]
theorem coinvariantsTprodLEquiv_mk_single_tmul_single (x : X) (y : Y) (r s : k) :
    coinvariantsTprodLEquiv k H X Y (Coinvariants.mk _ (single x r ⊗ₜ single y s)) =
      single (mk H x y) (r * s) :=
  linearizationBilin_single_single x y r s

@[simp]
theorem coinvariantsTprodLEquiv_symm_single_mk (x : X) (y : Y) (r : k) :
    (coinvariantsTprodLEquiv k H X Y).symm (single (mk H x y) r) =
      Coinvariants.mk _ (single x r ⊗ₜ single y 1) :=
  linearizationInv_single_mk x y r

/-! ### The left action -/

section Left

variable (k H X Y) (L : Type*) [Monoid L] [MulAction L X] [SMulCommClass L Hᵐᵒᵖ X]

/-- The linearization `k[X] ⊗_{k[H]} k[Y] ≃ k[X ×_H Y]` is an equivalence of representations of
`L`, for a left action of `L` on `X` commuting with the right action of `H`. -/
def coinvariantsTprodLeftEquiv :
    ((ofMulAction k H Y).bisetTensor L X).Equiv (ofMulAction k L (BisetProduct H X Y)) :=
  .mk (coinvariantsTprodLEquiv k H X Y) fun l ↦ by
    ext x y
    simp

variable {k H X Y L}

@[simp]
theorem coinvariantsTprodLeftEquiv_apply (z : ((ofMulAction k H Y).bisetTprod X).Coinvariants) :
    coinvariantsTprodLeftEquiv k H X Y L z = coinvariantsTprodLEquiv k H X Y z :=
  (rfl)

@[simp]
theorem coinvariantsTprodLeftEquiv_symm_apply (z : k[BisetProduct H X Y]) :
    (coinvariantsTprodLeftEquiv k H X Y L).symm z = (coinvariantsTprodLEquiv k H X Y).symm z :=
  (rfl)

end Left

/-! ### The right action -/

section Right

variable (k H X Y) (M : Type*) [Monoid M] [MulAction Mᵐᵒᵖ Y] [SMulCommClass H Mᵐᵒᵖ Y]

/-- A right action of `M` on `Y`, written as a left action of `Mᵐᵒᵖ`, commuting with the left
action of `H` gives a representation of `Mᵐᵒᵖ` on `k[X] ⊗_{k[H]} k[Y]`, through the second factor:
`(a ⊗ b) · m = a ⊗ (b · m)`. -/
def coinvariantsTprodRight :
    Representation k Mᵐᵒᵖ ((ofMulAction k H Y).bisetTprod X).Coinvariants where
  toFun m := Coinvariants.map _ _ ⟨(ofMulAction k Mᵐᵒᵖ Y m).lTensor _, fun h ↦ by
    -- The action of `m` on `k[Y]` commutes with the left action of `H`, so it is an intertwining
    -- map, and so is the tensor product of the identity of `k[X]` with it.
    rw [bisetTprod_def]
    exact (IntertwiningMap.lTensor _ (σ := ofMulAction k H Y) (τ := ofMulAction k H Y)
      ⟨ofMulAction k Mᵐᵒᵖ Y m, fun h ↦ (commute_ofMulAction h m).eq.symm⟩).isIntertwining' h⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

variable {k H X Y M}

@[simp]
theorem coinvariantsTprodRight_mk_tmul (m : Mᵐᵒᵖ) (a : k[X]) (b : k[Y]) :
    coinvariantsTprodRight k H X Y M m (Coinvariants.mk _ (a ⊗ₜ b)) =
      Coinvariants.mk _ (a ⊗ₜ ofMulAction k Mᵐᵒᵖ Y m b) := by
  simp [coinvariantsTprodRight]

variable (k H X Y M) in
/-- The linearization `k[X] ⊗_{k[H]} k[Y] ≃ k[X ×_H Y]` is an equivalence of representations of
`Mᵐᵒᵖ`, for a right action of `M` on `Y` commuting with the left action of `H`. -/
def coinvariantsTprodRightEquiv :
    (coinvariantsTprodRight k H X Y M).Equiv (ofMulAction k Mᵐᵒᵖ (BisetProduct H X Y)) :=
  .mk (coinvariantsTprodLEquiv k H X Y) fun m ↦ by
    ext x y
    simp

@[simp]
theorem coinvariantsTprodRightEquiv_apply (z : ((ofMulAction k H Y).bisetTprod X).Coinvariants) :
    coinvariantsTprodRightEquiv k H X Y M z = coinvariantsTprodLEquiv k H X Y z :=
  (rfl)

@[simp]
theorem coinvariantsTprodRightEquiv_symm_apply (z : k[BisetProduct H X Y]) :
    (coinvariantsTprodRightEquiv k H X Y M).symm z = (coinvariantsTprodLEquiv k H X Y).symm z :=
  (rfl)

/-- The left and right actions on `k[X] ⊗_{k[H]} k[Y]` commute: for an `(L, H)`-biset `X` and an
`(H, M)`-biset `Y` it is a `(k[L], k[M])`-bimodule. -/
theorem commute_bisetTensor_coinvariantsTprodRight {L : Type*} [Monoid L]
    [MulAction L X] [SMulCommClass L Hᵐᵒᵖ X] (l : L) (m : Mᵐᵒᵖ) :
    Commute ((ofMulAction k H Y).bisetTensor L X l) (coinvariantsTprodRight k H X Y M m) := by
  ext x y
  simp

end Right

end TauCeti.BisetProduct
