/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim
public import TauCeti.RepresentationTheory.FDRep.Pivotal
import TauCeti.RepresentationTheory.FDRep.SimpleClasses

/-!
# The global dimension of the representations of a finite group

Let `k` be an algebraically closed field and `G` a finite group whose order is invertible in `k`.
The quantum dimension of a representation is its dimension, and the squares of the dimensions of the
simple representations add up to the order of `G`
(`TauCeti.FDRep.sum_finrank_repr_sq`), so the global dimension of `FDRep k G` is the order of `G`.

The condition on the order is stated as `NeZero (Nat.card G : k)`, which implies that `G` is finite.

For `G = S₃` over `ℂ`, the simple objects have dimensions `1`, `1` and `2`, and the global dimension
is `1 + 1 + 4 = 6`.

## Main results

* `TauCeti.FDRep.globalDim_eq_smul`: the global dimension is the order of the group.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.21.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.FDRep

universe u v

variable (k : Type u) (G : Type v) [Field k] [Group G] [IsAlgClosed k] [NeZero (Nat.card G : k)]

/-- **The global dimension of the category of representations is the order of the group**, as a
scalar endomorphism of the trivial representation. The pivotal structure is the standard one; by
`TauCeti.globalDim_pivotalCategory_eq` the global dimension does not depend on it. -/
@[simp]
theorem globalDim_eq_smul [Fintype (SimpleClasses (FDRep k G))] :
    globalDim (FDRep k G) = (Nat.card G : k) • 𝟙 (𝟙_ (FDRep k G)) := by
  simp only [globalDim_eq_sum_quantumDim_comp_quantumDim, FDRep.quantumDim_eq_smul,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← Finset.sum_smul,
    ← sum_finrank_repr_sq k G, Nat.cast_sum, Nat.cast_mul, sq]

end TauCeti.FDRep
