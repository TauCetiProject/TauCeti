/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.TopCat.ToSSet
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Evaluating singular homotopies

Mathlib's `TopCat.Homotopy.toSSet` applies the singular functor to a continuous
homotopy. Take a singular simplex of `X` and a simplex of the simplicial interval
`Δ[1]`. The value of the singular homotopy on this pair, at a barycentric point `w`,
is the original homotopy at the point of `X` and the time obtained by evaluating
the two simplices at the same `w`.
This formula makes prescribed restrictions of singular homotopies explicit.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory Convexity
open scoped Simplicial

namespace TopCat.Homotopy

/-- On singular simplices, the singular homotopy evaluates the original homotopy
at the time specified by the simplex of the simplicial interval. -/
@[simp]
lemma toSSet_h_app_apply {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : Homotopy f g)
    {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) (e : (Δ[1] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    dsimp% Y.toSSetObjEquiv _ (H.toSSet.h.app _ (σ, e)) w =
      H (StdSimplex.homeomorphI (w.map (SSet.stdSimplex.objEquiv e)),
        X.toSSetObjEquiv _ σ w) := by
  -- Expose only Mathlib's construction of the singular cylinder map.
  change Y.toSSetObjEquiv _ ((TopCat.toSSet.map H.h).app _
    ((Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I).app _
      (σ, (SSet.stdSimplex.toSSetObjI).app _ e))) w = _
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply,
    TopCat.toSSetObjEquiv_μ_apply]
  -- Evaluation of the monoidal map exposes a pair behind TopCat's tensor wrapper.
  erw [h_hom_apply]
  have ht : I.homeomorph (I.toSSetObjEquiv _ (SSet.stdSimplex.toSSetObjI.app _ e) w) =
      StdSimplex.homeomorphI (w.map (SSet.stdSimplex.objEquiv e)) :=
    Subtype.ext ((SSet.stdSimplex.coe_homeomorph_toSSetObjEquiv_toSSetObjI_app e w).trans
      (StdSimplex.homeomorphI_apply_coe _).symm)
  exact congrArg (fun t ↦ H (t, X.toSSetObjEquiv _ σ w)) ht

end TopCat.Homotopy
