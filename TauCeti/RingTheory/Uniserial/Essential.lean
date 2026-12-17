/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Essential
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Essential uniserial submodules

In a direct sum decomposition the summands have disjoint traces on an essential
submodule. When these traces are comparable, one of the summands must vanish.
-/

public section

namespace TauCeti

open Submodule

/-- A nonzero module with an essential uniserial submodule is indecomposable. -/
theorem IsEssential.isIndecomposableModule_of_total {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [Nontrivial M] {U : Submodule R M}
    [Std.Total (α := Submodule R U) (· ≤ ·)] (h : IsEssential U) :
    IsIndecomposableModule R M := by
  refine isIndecomposableModule_of_forall_isCompl fun X Y hXY ↦ ?_
  have hd : Disjoint (X.comap U.subtype) (Y.comap U.subtype) := by
    rw [disjoint_iff, ← comap_inf, hXY.inf_eq_bot, comap_bot, ker_subtype]
  have aux (Z : Submodule R M) (hz : Z.comap U.subtype = ⊥) : Z = ⊥ :=
    h.eq_bot_of_disjoint (disjoint_iff_comap_eq_bot.mpr hz)
  exact (total_of (· ≤ ·) _ _).imp
    (fun hl ↦ aux X (hd.eq_bot_of_le hl)) (fun hl ↦ aux Y (hd.eq_bot_of_ge hl))

end TauCeti
