/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.OverMap.Pullback

/-!
# Homotopies between maps of homotopy pullbacks

Let `p : E → B` be a map, and `E' = {(e, γ) | γ starts at p e}` the total space of its Moore-path
replacement. A map `φ : D → D'` and a homotopy `H` from `θ₀ : D → B` to `θ ∘ φ`, for `θ : D' → B`,
induce the map of homotopy pullbacks `D ×_B E' → D' ×_B E'`, `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ H_d))`,
where `H_d` is the track of `H` at `d` (`TauCeti.MooreOverMap.pullbackMap` for
`TauCeti.MooreOverMap.ofHomotopy φ H`). This file shows how it depends on `φ` and `H` up to
homotopy.

* If `H` is the composite of `θ` with a homotopy from `φ₀` to `φ`, the map is homotopic to the base
  change `(d, x) ↦ (φ₀ d, x)` of `φ₀`
  (`TauCeti.MooreReplacementPullback.homotopic_pullbackMap_ofHomotopy_mapPullbackFst`). For
  instance the map of a constant homotopy is homotopic to the base change of `φ`.
* The map of a concatenation of homotopies is homotopic to the composite of the maps
  (`TauCeti.MooreReplacementPullback.homotopic_pullbackMap_ofHomotopy_trans`).
* A homotopy between two maps `θ₀, θ₁ : D → B` induces a homotopy equivalence of their homotopy
  pullbacks with `p` (`TauCeti.MooreReplacementPullback.homotopyEquivOfHomotopy`), whose homotopy
  inverse appends the reversed tracks.

So the homotopy pullbacks of `p` along homotopic maps are identified by the homotopy, compatibly
with concatenation. This is what allows one to replace an evaluation map on an approximation of `B`
by a homotopic one.

## Main definitions

* `TauCeti.MooreReplacementPullback.homotopyEquivOfHomotopy`: the homotopy equivalence of homotopy
  pullbacks induced by a homotopy.

## Main results

* `TauCeti.MooreReplacementPullback.homotopic_pullbackMap_ofHomotopy_mapPullbackFst`: the map of a
  homotopy which moves only the parameter map.
* `TauCeti.MooreReplacementPullback.homotopic_pullbackMap_ofHomotopy_trans`: the map of a
  concatenation.
* `TauCeti.MooreReplacementPullback.mapPullbackFst_comp_homotopyEquivOfHomotopy`: the map of a
  homotopy is the homotopy equivalence of the homotopy, followed by a base change.
* `TauCeti.MooreReplacementPullback.homotopic_pullbackMap_ofHomotopy_trans_compContinuousMap`:
  changing the target map along a homotopy.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7.
-/

public noncomputable section

open Function

/-! ### Homotopies of maps of homotopy pullbacks -/

namespace TauCeti.MooreReplacementPullback

open MooreReplacement

variable {D D' B E : Type*} [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace B]
  [TopologicalSpace E] {θ₀ : C(D, B)} {θ : C(D', B)} {φ₀ φ : C(D, D')} (p : C(E, B))

/-- **A homotopy which only moves the parameter map**: if `H` is the composite of `θ` with a
homotopy `K` from `φ₀` to `φ`, the map `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ H_d))` of homotopy pullbacks is
homotopic to the base change `(d, x) ↦ (φ₀ d, x)` of `φ₀`. For `K` constant this says that the track
of a constant homotopy can be left out. -/
theorem homotopic_pullbackMap_ofHomotopy_mapPullbackFst (K : φ₀.Homotopy φ)
    (H : θ₀.Homotopy (θ.comp φ)) (hH : ∀ x, H x = θ (K x)) :
    ((MooreOverMap.ofHomotopy φ H).pullbackMap p).Homotopic (ContinuousMap.mapPullbackFst φ₀
      (by funext d; simpa using (hH (0, d)).symm) (endpoint p)) := by
  -- `θ₀` is `θ ∘ φ₀` and `H` is the composite of `θ` with `K`.
  obtain rfl : θ₀ = θ.comp φ₀ := ContinuousMap.ext fun d ↦ by simpa using hH (0, d)
  obtain rfl : H = (ContinuousMap.Homotopy.refl θ).comp K := by ext x; simp [hH]
  rw [← MooreOverMap.ofComp_comp_ofTrack, ← MooreOverMap.pullbackMap_ofComp]
  exact (MooreOverMap.homotopic_ofComp_comp_ofTrack K θ).pullbackMap p

/-! ### The homotopy equivalence of a homotopy -/

/-- **The homotopy equivalence of homotopy pullbacks induced by a homotopy** `H` from `θ₀` to `θ₁`,
for a map `p : E → B`: `(d, (e, γ)) ↦ (d, (e, γ ⋆ H_d))`, where `H_d` is the track of `H` at `d`.
Its homotopy inverse is the map of the reversed homotopy. -/
def homotopyEquivOfHomotopy {θ₁ : C(D, B)} (H : θ₀.Homotopy θ₁) :
    ContinuousMap.HomotopyEquiv (MooreReplacementPullback p θ₀)
      (MooreReplacementPullback p θ₁) where
  toFun := (MooreOverMap.ofTrack H).pullbackMap p
  invFun := (MooreOverMap.ofTrack H.symm).pullbackMap p
  left_inv := by
    rw [← MooreOverMap.pullbackMap_comp, ← MooreOverMap.pullbackMap_id]
    exact (MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack H).pullbackMap p
  right_inv := by
    rw [← MooreOverMap.pullbackMap_comp, ← MooreOverMap.pullbackMap_id]
    simpa using (MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack H.symm).pullbackMap p

variable {θ₁ : C(D, B)}

/-- The homotopy equivalence of a homotopy is the map of homotopy pullbacks along it. -/
theorem homotopyEquivOfHomotopy_toFun (H : θ₀.Homotopy θ₁) :
    (homotopyEquivOfHomotopy p H).toFun = (MooreOverMap.ofTrack H).pullbackMap p :=
  (rfl)

/-- The homotopy inverse of the homotopy equivalence of a homotopy is the homotopy equivalence of
the reversed homotopy. -/
@[simp]
theorem symm_homotopyEquivOfHomotopy (H : θ₀.Homotopy θ₁) :
    (homotopyEquivOfHomotopy p H).symm = homotopyEquivOfHomotopy p H.symm := by
  simp only [homotopyEquivOfHomotopy, ContinuousMap.HomotopyEquiv.symm,
    ContinuousMap.Homotopy.symm_symm]

@[simp]
theorem fst_homotopyEquivOfHomotopy_apply (H : θ₀.Homotopy θ₁) (y : MooreReplacementPullback p θ₀) :
    (homotopyEquivOfHomotopy p H y).fst = y.fst :=
  (MooreOverMap.fst_pullbackMap (.ofTrack H) p y).trans (by simp)

@[simp]
theorem snd_homotopyEquivOfHomotopy_apply (H : θ₀.Homotopy θ₁) (y : MooreReplacementPullback p θ₀) :
    (homotopyEquivOfHomotopy p H y).snd =
      mk y.snd.point (y.snd.path.trans (H.mooreTrack y.fst) (by simp)) (by simp) :=
  (MooreOverMap.snd_pullbackMap (.ofTrack H) p y).trans (by simp)

/-- **The map of a concatenation of homotopies** from `θ₀` to `θ₁` and from `θ₁` to `θ ∘ φ` is
homotopic to the homotopy equivalence of the first, followed by the map of the second. -/
theorem homotopic_pullbackMap_ofHomotopy_trans (H : θ₀.Homotopy θ₁)
    (K : θ₁.Homotopy (θ.comp φ)) :
    ((MooreOverMap.ofHomotopy φ (H.trans K)).pullbackMap p).Homotopic
      (((MooreOverMap.ofHomotopy φ K).pullbackMap p).comp (homotopyEquivOfHomotopy p H).toFun) := by
  rw [homotopyEquivOfHomotopy_toFun, ← MooreOverMap.ofComp_comp_ofTrack,
    ← MooreOverMap.ofComp_comp_ofTrack, ← MooreOverMap.pullbackMap_comp, MooreOverMap.comp_assoc]
  exact ((MooreOverMap.homotopic_ofTrack_trans H K).comp_right _).pullbackMap p

/-- The map of homotopy pullbacks along a homotopy `H` from `θ₀` to `θ ∘ φ` is the homotopy
equivalence of `H`, followed by the base change of `φ`. -/
theorem mapPullbackFst_comp_homotopyEquivOfHomotopy (H : θ₀.Homotopy (θ.comp φ)) :
    (ContinuousMap.mapPullbackFst φ (θ.coe_comp φ).symm (endpoint p)).comp
      (homotopyEquivOfHomotopy p H).toFun = (MooreOverMap.ofHomotopy φ H).pullbackMap p :=
  ContinuousMap.ext fun y ↦ Pullback.ext (by simp) (MooreReplacement.ext (by simp) (by simp))

/-- **Moving the target map along a homotopy**: let `H` be a homotopy from `θ₀` to `θ ∘ φ` and `G`
one from `θ` to `θ'`. The map of homotopy pullbacks of `H` followed by `G ∘ φ` is homotopic to the
map of `H` followed by the homotopy equivalence of `G`. -/
theorem homotopic_pullbackMap_ofHomotopy_trans_compContinuousMap {θ' : C(D', B)}
    (H : θ₀.Homotopy (θ.comp φ)) (G : θ.Homotopy θ') :
    ((MooreOverMap.ofHomotopy (θ₁ := θ') φ
        (H.trans (G.compContinuousMap φ))).pullbackMap p).Homotopic
      ((homotopyEquivOfHomotopy p G).toFun.comp ((MooreOverMap.ofHomotopy φ H).pullbackMap p)) := by
  have h : (homotopyEquivOfHomotopy p G).toFun.comp
      ((MooreOverMap.ofHomotopy φ H).pullbackMap p) =
      ((MooreOverMap.ofHomotopy (θ₁ := θ') φ (G.compContinuousMap φ)).pullbackMap p).comp
        (homotopyEquivOfHomotopy p H).toFun := by
    rw [homotopyEquivOfHomotopy_toFun, homotopyEquivOfHomotopy_toFun,
      ← MooreOverMap.ofComp_comp_ofTrack, ← MooreOverMap.ofComp_comp_ofTrack,
      ← MooreOverMap.pullbackMap_comp, ← MooreOverMap.pullbackMap_comp,
      ← MooreOverMap.comp_assoc, MooreOverMap.ofComp_comp_ofTrack_compContinuousMap,
      MooreOverMap.comp_assoc]
  exact h ▸ homotopic_pullbackMap_ofHomotopy_trans p H (G.compContinuousMap φ)

end TauCeti.MooreReplacementPullback
