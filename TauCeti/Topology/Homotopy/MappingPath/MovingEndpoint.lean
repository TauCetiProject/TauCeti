/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Transport
import Mathlib.Topology.Subpath

/-!
# Maps of homotopy fibres with a moving endpoint

A homotopy of maps of fibrations need not fix the map of bases. At a given point of the
source base the two induced maps of homotopy fibres then have different targets.
Transport along the trace of the base homotopy identifies these maps up to homotopy.

This extends the fixed-endpoint construction `TauCeti.MappingPathFiber.mapHomotopy`.
At each time we append the remaining part of the trace to the image path, so that the
result always ends over the final base point.
-/

public section

open unitInterval

namespace TauCeti.MappingPathFiber

variable {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace E'] [TopologicalSpace B']
  {p : C(E, B)} {p' : C(E', B')} {a₀ a₁ : C(E, E')} {g₀ g₁ : C(B, B')}

/-- For a homotopy of commutative squares, the map on homotopy fibres at the initial time
followed by transport along the base trace is homotopic to the map at the final time. -/
theorem transport_comp_map_homotopic (A : a₀.Homotopy a₁) (G : g₀.Homotopy g₁)
    (hs : ∀ t x, G (t, p x) = p' (A (t, x))) (b : B) :
    ((transport p' (G.evalAt b)).comp (map a₀ g₀
      (f := p) (f' := p') (ContinuousMap.ext fun x ↦ by simpa using hs 0 x) rfl)).Homotopic
        (map a₁ g₁ (f := p) (f' := p') (ContinuousMap.ext fun x ↦ by simpa using hs 1 x) rfl) := by
  let P (z : I × MappingPathFiber p b) : Path (p' (A (z.1, z.2.val.1))) (G (z.1, b)) :=
    ⟨⟨fun s ↦ G (z.1, z.2.val.2 s), by fun_prop⟩,
      by simpa only [ContinuousMap.coe_mk, z.2.property.1] using hs z.1 z.2.val.1,
      by simp only [z.2.property.2]⟩
  let Q (z : I × MappingPathFiber p b) : Path (G (z.1, b)) (g₁ b) :=
    ((G.evalAt b).subpath z.1 1).cast rfl (G.evalAt b).target.symm
  have hP : Continuous ↿P :=
    G.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (((continuous_snd.comp continuous_fst).subtypeVal.snd).eval continuous_snd))
  have hQ : Continuous ↿Q :=
    (G.evalAt b).subpath_continuous_family.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  -- At time one there is still a constant segment at the end of the image path.
  refine ContinuousMap.Homotopic.trans ?_ (ContinuousMap.Homotopic.comp
    ((transport_refl_homotopicWith p' (g₁ b)).map ContinuousMap.HomotopyWith.toHomotopy)
    (.refl _))
  refine ⟨{
    toFun z := ⟨(A (z.1, z.2.val.1), ((P z).trans (Q z)).toContinuousMap),
      Path.source _, Path.target _⟩
    continuous_toFun := (Continuous.prodMk
      (A.continuous.comp (continuous_fst.prodMk continuous_snd.subtypeVal.fst))
      (ContinuousMap.continuous_of_continuous_uncurry (fun z ↦ ((P z).trans (Q z)).toContinuousMap)
        (Path.trans_continuous_family P hP Q hQ))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  all_goals
    intro x
    apply Subtype.ext
    refine Prod.ext (by simp) (ContinuousMap.ext fun t ↦ ?_)
    simp [P, Q, Path.trans_apply, Path.cast]

end TauCeti.MappingPathFiber
