/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction
import TauCeti.GroupTheory.GroupAction.Burnside
import TauCeti.RepresentationTheory.Invariants

/-!
# Permutation representations of products

For a monoid `G` acting on `X` and `Y`, `TauCeti.ofMulActionProdEquiv` identifies the permutation
representation on the diagonal `G`-set `X × Y` with the tensor product of the two permutation
representations. The sets need not be finite or live in the same universe.

For finite groups and finite sets, `TauCeti.dotProduct_natCard_fixedBy` expresses the integral
dot product of the two fixed-point count vectors as the order of `G` times the rank of the
tensor product's invariants. The orbit-sum basis counts the orbits on `X × Y` even when the
characteristic divides the group order, so this pairing retains information lost by traces.
-/

public section

open MonoidAlgebra MulAction Representation
open scoped TensorProduct

namespace TauCeti

section Monoid

variable (k G X Y : Type*) [CommSemiring k] [Monoid G] [MulAction G X] [MulAction G Y]

/-- The permutation representation on `X × Y` with the diagonal action is the tensor product
of those on `X` and `Y`, by sending the basis vector at `(x, y)` to `[x] ⊗ [y]`. -/
noncomputable def ofMulActionProdEquiv :
    (ofMulAction k G (X × Y)).Equiv ((ofMulAction k G X).tprod (ofMulAction k G Y)) :=
  .mk (MonoidAlgebra.tensorEquiv k).symm fun _ ↦
    (MonoidAlgebra.basis (X × Y) k).ext fun _ ↦ by
      simp [MonoidAlgebra.tensorEquiv_symm_single_eq_single_one_tmul]

variable {k X Y}

/-- On a single basis term, the coefficient goes into the second tensor factor. -/
@[simp]
theorem ofMulActionProdEquiv_apply_single (p : X × Y) (r : k) :
    ofMulActionProdEquiv k G X Y (single p r) = single p.1 1 ⊗ₜ[k] single p.2 r := by
  simp [ofMulActionProdEquiv, MonoidAlgebra.tensorEquiv_symm_single_eq_single_one_tmul]

/-- The inverse sends a tensor of two single terms to the term with the product coefficient. -/
@[simp]
theorem ofMulActionProdEquiv_symm_apply_single_tmul_single (x : X) (y : Y) (r s : k) :
    (ofMulActionProdEquiv k G X Y).symm (single x r ⊗ₜ[k] single y s) =
      single (x, y) (r * s) := by
  simp [ofMulActionProdEquiv]

end Monoid

/-- **Integral Burnside pairing.** For two finite `G`-sets, the dot product of their fixed-point
counts over `ℤ` equals the group order times the rank of the invariants of `k[X] ⊗ k[Y]`,
over any nontrivial commutative ring `k`. -/
theorem dotProduct_natCard_fixedBy (k G X Y : Type*) [CommRing k] [Nontrivial k] [Group G]
    [Fintype G] [MulAction G X] [MulAction G Y] [Finite X] [Finite Y] :
    (fun g : G ↦ (Nat.card (fixedBy X g) : ℤ)) ⬝ᵥ (fun g : G ↦ (Nat.card (fixedBy Y g) : ℤ)) =
      (Module.finrank k ((ofMulAction k G X).tprod (ofMulAction k G Y)).invariants : ℤ) *
        Nat.card G := by
  rw [← (ofMulActionProdEquiv k G X Y).invariantsLinearEquiv.finrank_eq,
    Module.finrank_eq_nat_card_basis (invariantOrbitSumBasis k G (X × Y)), dotProduct]
  exact_mod_cast sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group (G := G) X Y

end TauCeti
