/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.BisetProduct
public import TauCeti.Topology.Covering.BalancedProduct.Basic

/-!
# Balanced products with bisets

The balanced product `E ×_G A` (`TauCeti.BalancedProduct`) of two left `G`-sets is the quotient of
`E × A` by the diagonal action, so that `⟦g • e, a⟧ = ⟦e, g⁻¹ • a⟧`. Reading the left action on `E`
as the right action `e · g = g⁻¹ • e`, this is the composition of a right `G`-set with a left
`G`-set, written with left actions only. This is the convention of the type `A` module gradings of
bordered Floer homology (`TauCeti.LowDimTopology.Bordered.Grading.Basic`), whose grading sets carry
the right action of the grading group through inverses. The composition of bisets written with
both actions explicit, a right action as a left action of the opposite group, is
`TauCeti.BisetProduct`. This file relates the two.

* **The residual right action.** If `A` carries in addition a right action of a group `H`, written
  as a left action of `Hᵐᵒᵖ` and commuting with that of `G`, then `H` acts on `E ×_G A` through
  `A`, again in the inverse convention: `h • ⟦e, a⟧ = ⟦e, a · h⁻¹⟧`
  (`TauCeti.BalancedProduct.smul_mk`). So `E ×_G A` is a right `H`-set written through inverses,
  like `E`; for the regular biset `A = G`, the identification `E ×_G G ≃ E` is equivariant
  (`TauCeti.BalancedProduct.equivSelf_smul`).
* **The associator.** For a `(G, K)`-biset `U` and a left `K`-set `W`, the two ways of composing
  `E`, `U` and `W` agree: `(E ×_G U) ×_K W ≃ E ×_G (U ×_K W)`
  (`TauCeti.BalancedProduct.bisetProductAssoc`), where the inner product on the right is the biset
  composition. It is equivariant for a residual right action on `W`
  (`TauCeti.BalancedProduct.bisetProductAssoc_smul`), and it matches the actions of central
  elements `c` of `K` and `c'` of `G` acting alike on `U`
  (`TauCeti.BalancedProduct.bisetProductAssoc_center_smul`).

In bordered Floer homology, `E` is the grading set of a type `A` module over an algebra graded by
`G`, `U` that of a type `DA` bimodule and `W` that of a type `D` structure or of a further type `DA`
bimodule. The residual right action grades the type `A` module `M ⊠ P`, and the associator
matches the gradings of the two sides of `(M ⊠ P) ⊠ N = M ⊠ (P ⊠ N)`
(`TauCeti.LowDimTopology.Bordered.Grading.BoxTypeDA`).

## Main definitions

* The action `h • ⟦e, a⟧ = ⟦e, a · h⁻¹⟧` of a group acting on the right of `A`.
* `TauCeti.BalancedProduct.bisetProductAssoc`: the associator
  `(E ×_G U) ×_K W ≃ E ×_G (U ×_K W)`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (gradings by sets with commuting left and right actions, and the balanced products grading box
  tensor products).
* S. Bouc, *Biset functors for finite groups*, Lecture Notes in Math. **1990**, Springer, 2010,
  Chapter 2 (the composition of bisets and its associativity).
-/

public section

open MulOpposite

namespace TauCeti

namespace BalancedProduct

variable {G : Type*} [Group G] {E A : Type*} [MulAction G E] [MulAction G A]

/-! ### The residual right action -/

section RightAction

variable {H : Type*} [Group H] [MulAction Hᵐᵒᵖ A] [SMulCommClass G Hᵐᵒᵖ A]

/-- A right action of `H` on `A`, written as a left action of `Hᵐᵒᵖ` and commuting with the action
of `G`, acts on the balanced product through `A`, in the inverse convention
`h • ⟦e, a⟧ = ⟦e, a · h⁻¹⟧`. -/
instance : SMul H (BalancedProduct G E A) where
  smul h := mapRight (op h⁻¹ • ·) fun g a ↦ (smul_comm g (op h⁻¹) a).symm

/-- The residual action moves the label by the inverse, from the right. -/
@[simp]
theorem smul_mk (h : H) (e : E) (a : A) : h • mk G e a = mk G e (op h⁻¹ • a) :=
  mapRight_mk _ _ e a

/-- Acting on the label from the right by `h` acts on the class by `h⁻¹`. -/
theorem mk_op_smul (h : H) (e : E) (a : A) : mk G e (op h • a) = h⁻¹ • mk G e a := by
  rw [smul_mk, inv_inv]

/-- The residual action of `H` on the balanced product, written through inverses: `E ×_G A` is a
right `H`-set in the convention of `E`. -/
instance : MulAction H (BalancedProduct G E A) where
  one_smul z := by
    induction z using ind with
    | h e a => rw [smul_mk, inv_one, op_one, one_smul]
  mul_smul h h' z := by
    induction z using ind with
    | h e a => rw [smul_mk, smul_mk, smul_mk, mul_inv_rev, op_mul, mul_smul]

/-- For the regular biset `A = G`, the identification `E ×_G G ≃ E`, `⟦e, g⟧ ↦ g⁻¹ • e`, carries
the residual action of `G` by right multiplication to the action on `E`. -/
theorem equivSelf_smul (g : G) (z : BalancedProduct G E G) :
    equivSelf (g • z) = g • equivSelf z := by
  induction z using ind with
  | h e a => rw [smul_mk, equivSelf_mk, equivSelf_mk, op_smul_eq_mul, mul_inv_rev, inv_inv,
      mul_smul]

end RightAction

/-! ### The associator -/

section Assoc

variable {K : Type*} [Group K] {U W : Type*} [MulAction G U] [MulAction Kᵐᵒᵖ U]
  [SMulCommClass G Kᵐᵒᵖ U] [MulAction K W]

variable (G E K U W) in
/-- **The associator of balanced products with a biset**: for a left `G`-set `E`, a `(G, K)`-biset
`U` and a left `K`-set `W`, `(E ×_G U) ×_K W ≃ E ×_G (U ×_K W)`, sending `⟦⟦e, u⟧, w⟧` to
`⟦e, ⟦u, w⟧⟧`. On the left `K` acts on `E ×_G U` through the right action on `U`, written through
inverses; on the right `U ×_K W` is the biset composition, with `G` acting through `U`. -/
def bisetProductAssoc :
    BalancedProduct K (BalancedProduct G E U) W ≃ BalancedProduct G E (BisetProduct K U W) where
  toFun :=
    Quotient.lift (fun p : BalancedProduct G E U × W ↦ mapRight (BisetProduct.mk K · p.2)
        (fun g u ↦ (BisetProduct.smul_mk g u p.2).symm) p.1) fun ⟨_, _⟩ ⟨v, w⟩ ⟨k, hk⟩ ↦ by
      simp only [Prod.smul_mk, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      induction v using ind with
      | h e u => rw [smul_mk, mapRight_mk, mapRight_mk, BisetProduct.mk_op_smul, inv_smul_smul]
  invFun :=
    Quotient.lift (fun p : E × BisetProduct K U W ↦ BisetProduct.lift
        (fun u w ↦ mk K (mk G p.1 u) w) (fun k u w ↦ by rw [mk_op_smul, mk_smul_left, inv_inv])
        p.2) fun ⟨_, _⟩ ⟨e, y⟩ ⟨g, hg⟩ ↦ by
      simp only [Prod.smul_mk, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      induction y using BisetProduct.ind with
      | h u w => rw [BisetProduct.smul_mk, BisetProduct.lift_mk, BisetProduct.lift_mk,
          mk_smul_left, inv_smul_smul]
  left_inv z := by
    induction z using ind with
    | h v w =>
      induction v using ind with
      | h e u => simp only [Quotient.lift_mk, mapRight_mk, BisetProduct.lift_mk]
  right_inv z := by
    induction z using ind with
    | h e y =>
      induction y using BisetProduct.ind with
      | h u w => simp only [Quotient.lift_mk, mapRight_mk, BisetProduct.lift_mk]

@[simp]
theorem bisetProductAssoc_mk_mk (e : E) (u : U) (w : W) :
    bisetProductAssoc G E K U W (mk K (mk G e u) w) = mk G e (BisetProduct.mk K u w) := by
  simp only [bisetProductAssoc, Equiv.coe_fn_mk, Quotient.lift_mk, mapRight_mk]

@[simp]
theorem bisetProductAssoc_symm_mk_mk (e : E) (u : U) (w : W) :
    (bisetProductAssoc G E K U W).symm (mk G e (BisetProduct.mk K u w)) = mk K (mk G e u) w := by
  simp only [bisetProductAssoc, Equiv.coe_fn_symm_mk, Quotient.lift_mk, BisetProduct.lift_mk]

/-- The associator is equivariant for residual right actions through `W`, written through
inverses on both sides. -/
theorem bisetProductAssoc_smul {L : Type*} [Group L] [MulAction Lᵐᵒᵖ W] [SMulCommClass K Lᵐᵒᵖ W]
    (l : L) (z : BalancedProduct K (BalancedProduct G E U) W) :
    bisetProductAssoc G E K U W (l • z) = l • bisetProductAssoc G E K U W z := by
  induction z using ind with
  | h v w =>
    induction v using ind with
    | h e u => rw [smul_mk, bisetProductAssoc_mk_mk, bisetProductAssoc_mk_mk, smul_mk,
        BisetProduct.op_smul_mk]

/-- The associator matches the actions of central elements: if a central `c` of `K` acts on the
right of `U` as a central `c'` of `G` acts on the left, `u · c = c' • u`, then the associator
carries the action of `c` through `W` to the action of `c'` through `U ×_K W`. In bordered Floer
homology these are the degree shifts of the differentials of `(M ⊠ P) ⊠ N` and `M ⊠ (P ⊠ N)`. -/
theorem bisetProductAssoc_center_smul {c : Subgroup.center K} {c' : Subgroup.center G}
    (h : ∀ u : U, op (c : K) • u = (c' : G) • u)
    (z : BalancedProduct K (BalancedProduct G E U) W) :
    bisetProductAssoc G E K U W (c • z) = c' • bisetProductAssoc G E K U W z := by
  induction z using ind with
  | h v w =>
    induction v using ind with
    | h e u => rw [center_smul_mk, bisetProductAssoc_mk_mk, bisetProductAssoc_mk_mk,
        center_smul_mk, ← BisetProduct.mk_op_smul, h, BisetProduct.smul_mk]

end Assoc

end BalancedProduct

end TauCeti
