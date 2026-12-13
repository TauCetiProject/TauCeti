/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.CartanMap.ResolutionClass
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic

/-!
# Inverse Cartan map of the generalized Kronecker quiver

For a generalized Kronecker quiver `Kronecker A` with finite arrow type `A`, the first-arrow
projective resolution `0 ⟶ P_tgt^{⊕ #A} ⟶ P_src ⟶ S_src ⟶ 0` expresses the inverse Cartan
image of the source vertex simple `[S_src]` in `K₀(proj kQ)` as `[P_src] - (#A) • [P_tgt]`.
This specializes `TauCeti.PathAlgebra.cartanEquiv_symm_vertexSimpleModuleFG`.

## Main results

* `TauCeti.Quiver.Kronecker.cartanEquiv_symm_vertexSimpleModuleFG_src`: the inverse of the Cartan
  equivalence sends `[S_src]` to `[P_src] - (#A) • [P_tgt]`.

## References

* I. Assem, D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras I*, Chapter III, Sections 2--3.
-/

public section

noncomputable section

namespace TauCeti

open _root_.Quiver

universe v

namespace Quiver.Kronecker

variable {A : Type v}

/-- **The inverse of the Cartan equivalence on the source vertex simple** of a generalized
Kronecker quiver sends `[S_src]` to `[P_src] - (#A) • [P_tgt]`. -/
theorem cartanEquiv_symm_vertexSimpleModuleFG_src [Finite A] (k : Type v) [Field k] :
    (cartanEquiv (pathAlgebra k (Kronecker A))
        (PathAlgebra.finiteModules_le_admitsFiniteResolution k (Kronecker A))).symm
        (ExactK0.of.{v} (vertexSimpleModuleFG k (Kronecker A) src)) =
      ExactK0.of.{v} (PathAlgebra.vertexProjective k (Kronecker A) src) -
        (Nat.card A : ℤ) • ExactK0.of.{v} (PathAlgebra.vertexProjective k (Kronecker A) tgt) := by
  let _ : Fintype A := Fintype.ofFinite A
  have hcard : Nat.card ((src : Kronecker A) ⟶ tgt) = Nat.card A := by
    rw [Nat.card_eq_fintype_card, card_hom_src_tgt, Nat.card_eq_fintype_card]
  simp only [PathAlgebra.cartanEquiv_symm_vertexSimpleModuleFG, sum_univ, Nat.card_of_isEmpty,
    CharP.cast_eq_zero, zero_smul, hcard, zero_add]

end Quiver.Kronecker

end TauCeti
