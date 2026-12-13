/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.BisetProduct
public import TauCeti.RepresentationTheory.Tensor.Coinvariants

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
of a representation of `H` on `k[X] ⊗[k] k[Y]`. Here it is `TauCeti.BisetProduct.tprod`, in which
`h` sends `[x] ⊗ [y]` to `[x · h⁻¹] ⊗ [h • y]`: its coinvariants are the quotient of
`k[X] ⊗[k] k[Y]` by the submodule spanned by the balancing relations
`(a · h) ⊗ b - a ⊗ (h • b)` (`TauCeti.BisetProduct.coinvariantsKer_tprod_eq_span`, an instance of
`Representation.coinvariantsKer_tprod_eq_span`).

A left action on `X` commuting with the right action of `H` acts on both sides, through the first
tensor factor and through `TauCeti.BisetProduct`'s residual left action, and the equivalence
intertwines the two; likewise for a right action on `Y` commuting with the left action of `H`. So
for an `(L, H)`-biset `X` and an `(H, M)`-biset `Y` the equivalence is an isomorphism of
`(k[L], k[M])`-bimodules. This is the step that turns a decomposition of a biset into pieces
`X ×_H Y` into a decomposition of its permutation bimodule into tensor products, as in the proof
of the Mackey formula for Harish-Chandra induction and restriction.

## Main definitions

* `TauCeti.BisetProduct.tprod k H X Y`: the representation of `H` on `k[X] ⊗[k] k[Y]` whose
  coinvariants are `k[X] ⊗_{k[H]} k[Y]`.
* `TauCeti.BisetProduct.coinvariantsTprodLEquiv k H X Y`: the equivalence
  `k[X] ⊗_{k[H]} k[Y] ≃ₗ[k] k[X ×_H Y]`.
* `TauCeti.BisetProduct.coinvariantsTprodLeft k H X Y L`,
  `TauCeti.BisetProduct.coinvariantsTprodRight k H X Y M`: the representations of `L` and of `Mᵐᵒᵖ`
  on `k[X] ⊗_{k[H]} k[Y]` through the first and the second factor. They commute
  (`TauCeti.BisetProduct.commute_coinvariantsTprodLeft_coinvariantsTprodRight`).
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

variable (k H X Y : Type*) [CommRing k] [Group H] [MulAction Hᵐᵒᵖ X] [MulAction H Y]

/-- The representation of `H` on `k[X] ⊗[k] k[Y]`, for a right `H`-set `X` and a left `H`-set `Y`,
in which `h` sends `[x] ⊗ [y]` to `[x · h⁻¹] ⊗ [h • y]`. Its coinvariants are the tensor product
`k[X] ⊗_{k[H]} k[Y]` of the right `k[H]`-module `k[X]` and the left `k[H]`-module `k[Y]`. -/
def tprod : Representation k H (k[X] ⊗[k] k[Y]) :=
  Representation.tprod ((ofMulAction k Hᵐᵒᵖ X).comp (MulEquiv.inv' H).toMonoidHom)
    (ofMulAction k H Y)

variable {k H X Y}

/-- The action of `h` under `TauCeti.BisetProduct.tprod` is right translation by `h⁻¹` on `k[X]`
tensored with left translation by `h` on `k[Y]`. -/
theorem tprod_apply (h : H) :
    tprod k H X Y h =
      TensorProduct.map (ofMulAction k Hᵐᵒᵖ X (op h)⁻¹) (ofMulAction k H Y h) := by
  simp [tprod]

@[simp]
theorem tprod_apply_tmul (h : H) (a : k[X]) (b : k[Y]) :
    tprod k H X Y h (a ⊗ₜ b) = ofMulAction k Hᵐᵒᵖ X (op h)⁻¹ a ⊗ₜ ofMulAction k H Y h b := by
  rw [tprod_apply, TensorProduct.map_tmul]

/-- The coinvariant kernel of `TauCeti.BisetProduct.tprod` is spanned by the balancing relations
`(a · h) ⊗ b - a ⊗ (h • b)` of the tensor product over `k[H]`: the coinvariants are
`k[X] ⊗_{k[H]} k[Y]`. -/
theorem coinvariantsKer_tprod_eq_span :
    Coinvariants.ker (tprod k H X Y) = Submodule.span k {z | ∃ (a : k[X]) (b : k[Y]) (h : H),
      z = ofMulAction k Hᵐᵒᵖ X (op h) a ⊗ₜ b - a ⊗ₜ ofMulAction k H Y h b} := by
  rw [tprod, Representation.coinvariantsKer_tprod_eq_span]
  simp

/-- **The balancing relation** in `k[X] ⊗_{k[H]} k[Y]`: `(a · h) ⊗ b = a ⊗ (h • b)`. -/
theorem coinvariants_mk_ofMulAction_op_tmul (h : H) (a : k[X]) (b : k[Y]) :
    Coinvariants.mk (tprod k H X Y) (ofMulAction k Hᵐᵒᵖ X (op h) a ⊗ₜ b) =
      Coinvariants.mk (tprod k H X Y) (a ⊗ₜ ofMulAction k H Y h b) := by
  rw [← Coinvariants.mk_self_apply (tprod k H X Y) h, tprod_apply_tmul, inv_self_apply]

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
private def linearizationInv : k[BisetProduct H X Y] →ₗ[k] (tprod k H X Y).Coinvariants :=
  Finsupp.linearCombination k
      (lift (fun x y ↦ Coinvariants.mk (tprod k H X Y) (single x 1 ⊗ₜ single y 1)) fun h x y ↦ by
        simpa using
          coinvariants_mk_ofMulAction_op_tmul h (single x (1 : k)) (single y (1 : k))) ∘ₗ
    (coeffLinearEquiv k).toLinearMap

private theorem linearizationInv_single_mk (x : X) (y : Y) (r : k) :
    linearizationInv k H X Y (single (mk H x y) r) =
      Coinvariants.mk (tprod k H X Y) (single x r ⊗ₜ single y 1) := by
  simp [linearizationInv, ← map_smul, TensorProduct.smul_tmul']

variable (k H X Y) in
/-- **Linearization of the balanced product of bisets**: for a right `H`-set `X` and a left
`H`-set `Y`, the tensor product `k[X] ⊗_{k[H]} k[Y]` of the two permutation modules, formed as the
coinvariants of `TauCeti.BisetProduct.tprod`, is the free module `k[X ×_H Y]` on the balanced
product, by `[x] ⊗ [y] ↦ [⟦x, y⟧]`. -/
def coinvariantsTprodLEquiv : (tprod k H X Y).Coinvariants ≃ₗ[k] k[BisetProduct H X Y] :=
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

/-- A left action of `L` on `X` commuting with the right action of `H` gives a representation of
`L` on `k[X] ⊗_{k[H]} k[Y]`, through the first factor: `l • (a ⊗ b) = (l • a) ⊗ b`. -/
def coinvariantsTprodLeft : Representation k L (tprod k H X Y).Coinvariants where
  toFun l := Coinvariants.map _ _ ⟨(ofMulAction k L X l).rTensor _, fun h ↦ by
    ext x y
    simp [smul_comm l (op h)⁻¹ x]⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

variable {k H X Y L}

@[simp]
theorem coinvariantsTprodLeft_mk_tmul (l : L) (a : k[X]) (b : k[Y]) :
    coinvariantsTprodLeft k H X Y L l (Coinvariants.mk _ (a ⊗ₜ b)) =
      Coinvariants.mk _ (ofMulAction k L X l a ⊗ₜ b) := by
  simp [coinvariantsTprodLeft]

variable (k H X Y L) in
/-- The linearization `k[X] ⊗_{k[H]} k[Y] ≃ k[X ×_H Y]` is an equivalence of representations of
`L`, for a left action of `L` on `X` commuting with the right action of `H`. -/
def coinvariantsTprodLeftEquiv :
    (coinvariantsTprodLeft k H X Y L).Equiv (ofMulAction k L (BisetProduct H X Y)) :=
  .mk (coinvariantsTprodLEquiv k H X Y) fun l ↦ by
    ext x y
    simp

@[simp]
theorem coinvariantsTprodLeftEquiv_apply (z : (tprod k H X Y).Coinvariants) :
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
def coinvariantsTprodRight : Representation k Mᵐᵒᵖ (tprod k H X Y).Coinvariants where
  toFun m := Coinvariants.map _ _ ⟨(ofMulAction k Mᵐᵒᵖ Y m).lTensor _, fun h ↦ by
    ext x y
    simp [smul_comm h m y]⟩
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
theorem coinvariantsTprodRightEquiv_apply (z : (tprod k H X Y).Coinvariants) :
    coinvariantsTprodRightEquiv k H X Y M z = coinvariantsTprodLEquiv k H X Y z :=
  (rfl)

@[simp]
theorem coinvariantsTprodRightEquiv_symm_apply (z : k[BisetProduct H X Y]) :
    (coinvariantsTprodRightEquiv k H X Y M).symm z = (coinvariantsTprodLEquiv k H X Y).symm z :=
  (rfl)

/-- The left and right actions on `k[X] ⊗_{k[H]} k[Y]` commute: for an `(L, H)`-biset `X` and an
`(H, M)`-biset `Y` it is a `(k[L], k[M])`-bimodule. -/
theorem commute_coinvariantsTprodLeft_coinvariantsTprodRight {L : Type*} [Monoid L]
    [MulAction L X] [SMulCommClass L Hᵐᵒᵖ X] (l : L) (m : Mᵐᵒᵖ) :
    Commute (coinvariantsTprodLeft k H X Y L l) (coinvariantsTprodRight k H X Y M m) := by
  ext x y
  simp

end Right

end TauCeti.BisetProduct
