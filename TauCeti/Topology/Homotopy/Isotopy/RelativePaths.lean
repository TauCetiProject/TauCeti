/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Topology.Homotopy.Isotopy.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Homotopy.Path

/-!
# Relative paths under an ambient isotopy correction

Applying the inverse isotopy to the image of a path gives a homotopy that fixes its
endpoints. This preserves the relative path condition used for successive curve and arc
corrections in TeichmullerGeometry §0.0d.
-/

public section

namespace TauCeti

open Set
open scoped unitInterval

/-- If `f` fixes `S` and every path with endpoints in `S` is homotopic to its image under `f`
relative to its endpoints, postcomposing `f` with the inverse final map of an ambient isotopy
that fixes `S` throughout preserves both properties. -/
theorem AmbientIsotopy.path_condition_of_correction {X : Type*} [TopologicalSpace X]
    (Φ : AmbientIsotopy X) (f : C(X, X)) {S : Set X} (hf : EqOn f id S)
    (hΦ : ∀ t : I, EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id S)
    (hBase : ∀ a (ha : a ∈ S) b (hb : b ∈ S) (α : Path a b),
      α.Homotopic ((α.map f.continuous).cast (hf ha).symm (hf hb).symm)) :
    let g := Φ.symm.final.comp f
    ∃ hg : EqOn g id S, ∀ a (ha : a ∈ S) b (hb : b ∈ S) (α : Path a b),
      α.Homotopic ((α.map g.continuous).cast (hg ha).symm (hg hb).symm) := by
  let g := Φ.symm.final.comp f
  have hInv (t : I) : EqOn (fun x ↦ Φ.symm.toContinuousMap (t, x)) id S :=
    fun _ hx ↦ Φ.symm_apply_eq_self_iff.mpr (hΦ t hx)
  have hg : EqOn g id S := by
    intro x hx
    simpa only [g, ContinuousMap.comp_apply, hf hx, id_eq, AmbientIsotopy.final_apply]
      using hInv 1 hx
  refine ⟨hg, fun a ha b hb α ↦ ?_⟩
  let β := (α.map f.continuous).cast (hf ha).symm (hf hb).symm
  apply (hBase a ha b hb α).trans
  refine Path.homotopic_of_continuous_square (fun p ↦ Φ.symm.toContinuousMap (p.1, β p.2))
    (Φ.symm.toContinuousMap.continuous.comp
      (continuous_fst.prodMk (β.continuous.comp continuous_snd)))
    (fun t ↦ Φ.symm.map_zero_left (β t)) ?_ ?_ ?_
  · intro t
    simp only [β, Path.cast_coe, Path.map_coe, Function.comp_apply,
      ContinuousMap.comp_apply, AmbientIsotopy.final_apply]
  · intro t
    rw [β.source]
    exact hInv t ha
  · intro t
    rw [β.target]
    exact hInv t hb

end TauCeti
