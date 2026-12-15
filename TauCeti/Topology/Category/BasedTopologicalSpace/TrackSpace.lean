/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Category.BasedTopologicalSpace

/-!
# The track space of a based space

The track space of a based space `Z` is the space `C(I, Z)` of tracks in `Z`, with the
compact-open topology, based at the constant track at the basepoint. A based map `W → C(I, Z)`
is the same as a homotopy of based maps `W → Z` relative to the basepoint, read off by evaluating
the tracks.

## Main declarations

* `TauCeti.BasedTopologicalSpace.trackSpace`: the track space.
* `TauCeti.BasedTopologicalSpace.trackSpace.eval`: evaluation of tracks at a time, as a based map.
* `TauCeti.BasedTopologicalSpace.trackSpace.homotopyRel`: a based map into the track space as a
  homotopy relative to the basepoint between its evaluations at `0` and `1`.
-/

public section

noncomputable section

universe u

open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace

/-- The **track space** of a based space `Z`: the space `C(I, Z)` of tracks in `Z`, based at the
constant track at the basepoint. A based map into it is a homotopy of based maps relative to the
basepoint (`TauCeti.BasedTopologicalSpace.trackSpace.homotopyRel`). -/
abbrev trackSpace (Z : BasedTopologicalSpace.{u}) : BasedTopologicalSpace.{u} :=
  ⟨C(I, Z.carrier), .const _ Z.basepoint⟩

namespace trackSpace

variable {W Z : BasedTopologicalSpace.{u}}

/-- Evaluation of tracks at the time `t`, as a based map. -/
def eval (t : I) : Hom (trackSpace Z) Z where
  toContinuousMap := ⟨fun γ ↦ γ t, continuous_eval_const t⟩
  map_basepoint := rfl

@[simp]
theorem eval_apply (t : I) (γ : C(I, Z.carrier)) : eval t γ = γ t :=
  (rfl)

/-- A based map `e : W → trackSpace Z` is the homotopy `(t, w) ↦ e w t` relative to the basepoint,
from the map `k₀` it gives at time `0` to the map `k₁` it gives at time `1`. -/
def homotopyRel (e : Hom W (trackSpace Z)) {k₀ k₁ : Hom W Z} (h₀ : ∀ w, e w 0 = k₀ w)
    (h₁ : ∀ w, e w 1 = k₁ w) :
    k₀.toContinuousMap.HomotopyRel k₁.toContinuousMap {W.basepoint} where
  toContinuousMap := e.toContinuousMap.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  map_zero_left := h₀
  map_one_left := h₁
  prop' t w hw := by
    obtain rfl := Set.mem_singleton_iff.1 hw
    exact (DFunLike.congr_fun e.map_basepoint t).trans (Hom.map_basepoint_apply k₀).symm

@[simp]
theorem homotopyRel_apply (e : Hom W (trackSpace Z)) {k₀ k₁ : Hom W Z} (h₀ : ∀ w, e w 0 = k₀ w)
    (h₁ : ∀ w, e w 1 = k₁ w) (t : I) (w : W.carrier) :
    homotopyRel e h₀ h₁ (t, w) = e w t :=
  (rfl)

end trackSpace

end TauCeti.BasedTopologicalSpace
