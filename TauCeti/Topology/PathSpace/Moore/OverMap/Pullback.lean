/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.OverMap
public import TauCeti.Topology.PathSpace.Moore.Replacement.Append.Pullback

/-!
# Maps of homotopy pullbacks induced by maps over a space

Let `p : E → B` be a map, with Moore-path replacement `E' = {(e, γ) | γ starts at p e}`, and let
`θ₀ : D → B` and `θ₁ : D' → B` be maps from parameter spaces. A map over `B` up to Moore paths
(`TauCeti.MooreOverMap θ₀ θ₁`), that is a map `φ : D → D'` with Moore paths `τ d` from `θ₀ d` to
`θ₁ (φ d)`, induces a map of homotopy pullbacks

`D ×_B E' → D' ×_B E'`,  `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ τ d))`

(`TauCeti.MooreOverMap.pullbackMap`). It is strictly functorial, natural in `p`, leaves the point
`e` of `E` unchanged, and only depends on the homotopy class of the map over `B` up to homotopy. So
maps over `B` which are inverse to each other up to homotopy induce homotopy equivalences.

It corresponds to the map of pulled-back based path fibrations `TauCeti.MooreOverMap.pathMap` under
appending paths to the points of a fibre of `p`
(`TauCeti.MooreOverMap.pullbackMap_comp_appendFromMap`).

## Main definitions

* `TauCeti.MooreOverMap.pullbackMap`: the map of homotopy pullbacks.
* `TauCeti.MooreOverMap.pullbackHomotopyEquiv`: the homotopy equivalence of homotopy pullbacks
  induced by a homotopy equivalence over `B`.

## Main results

* `TauCeti.MooreOverMap.pullbackMap_id`, `TauCeti.MooreOverMap.pullbackMap_comp`: functoriality.
* `TauCeti.MooreOverMap.Homotopic.pullbackMap`: homotopy invariance.
* `TauCeti.MooreOverMap.mapOver_comp_pullbackMap`: naturality in maps over `B`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7.
-/

public section

noncomputable section

open Function

namespace TauCeti.MooreOverMap

open MooreReplacement hiding incl
open MooreReplacementPullback

variable {D D' D'' B E E' : Type*} [TopologicalSpace D] [TopologicalSpace D']
  [TopologicalSpace D''] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace E']
  {θ₀ : C(D, B)} {θ₁ : C(D', B)} {θ₂ : C(D'', B)}

private theorem source_path_snd_trans_path {p : C(E, B)} (f : MooreOverMap θ₀ θ₁)
    (y : MooreReplacementPullback p θ₀) :
    (y.snd.path.trans (f.path y.fst) (by simp)).source = p y.snd.point := by simp

private theorem apply_toMap_eq_endpoint_mk {p : C(E, B)} (f : MooreOverMap θ₀ θ₁)
    (y : MooreReplacementPullback p θ₀) :
    θ₁ (f.toMap y.fst) = endpoint p (MooreReplacement.mk y.snd.point
      (y.snd.path.trans (f.path y.fst) (by simp)) (source_path_snd_trans_path f y)) := by simp

/-- **The map of homotopy pullbacks** with a map `p : E → B` induced by a map over `B` up to Moore
paths: `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ τ d))`. -/
def pullbackMap (f : MooreOverMap θ₀ θ₁) (p : C(E, B)) :
    C(MooreReplacementPullback p θ₀, MooreReplacementPullback p θ₁) where
  toFun y := ⟨(f.toMap y.fst, MooreReplacement.mk y.snd.point (y.snd.path.trans (f.path y.fst) _)
    (source_path_snd_trans_path f y)), apply_toMap_eq_endpoint_mk f y⟩
  continuous_toFun := ((f.toMap.continuous.comp Pullback.continuous_fst).prodMk
    (continuous_mk (MooreReplacement.continuous_point.comp Pullback.continuous_snd)
      ((continuous_path.comp Pullback.continuous_snd).moorePath_trans
        (f.path.continuous.comp Pullback.continuous_fst) _) _)).subtype_mk
          (apply_toMap_eq_endpoint_mk f)

@[simp]
theorem fst_pullbackMap (f : MooreOverMap θ₀ θ₁) (p : C(E, B))
    (y : MooreReplacementPullback p θ₀) : (f.pullbackMap p y).fst = f.toMap y.fst :=
  (rfl)

@[simp]
theorem snd_pullbackMap (f : MooreOverMap θ₀ θ₁) (p : C(E, B))
    (y : MooreReplacementPullback p θ₀) :
    (f.pullbackMap p y).snd =
      MooreReplacement.mk y.snd.point (y.snd.path.trans (f.path y.fst) (by simp)) (by simp) :=
  (rfl)

/-- The identity over `B` induces the identity of homotopy pullbacks. -/
@[simp]
theorem pullbackMap_id (p : C(E, B)) : (MooreOverMap.id θ₀).pullbackMap p = .id _ :=
  ContinuousMap.ext fun y ↦ Pullback.ext (by simp) (MooreReplacement.ext (by simp) (by simp))

/-- A composite over `B` induces the composite of the maps of homotopy pullbacks. -/
theorem pullbackMap_comp (g : MooreOverMap θ₁ θ₂) (f : MooreOverMap θ₀ θ₁) (p : C(E, B)) :
    (g.comp f).pullbackMap p = (g.pullbackMap p).comp (f.pullbackMap p) :=
  ContinuousMap.ext fun y ↦ Pullback.ext (by simp) <|
    MooreReplacement.ext (by simp) (by simp [MoorePath.trans_assoc])

/-- A map of parameter spaces, as a map over `B` with constant paths, induces the base change
`(d, x) ↦ (φ d, x)`. -/
theorem pullbackMap_ofComp (φ : C(D, D')) (θ₁ : C(D', B)) (p : C(E, B)) :
    (ofComp φ θ₁).pullbackMap p =
      ContinuousMap.mapPullbackFst φ (θ₁.coe_comp φ).symm (endpoint p) :=
  ContinuousMap.ext fun y ↦ Pullback.ext (by simp) (MooreReplacement.ext (by simp) (by simp))

/-- For a map `φ` of parameter spaces, the map of homotopy pullbacks is the base change
`(d, e) ↦ (φ d, e)` on the pullbacks of `p`, included by constant paths. -/
theorem pullbackMap_ofComp_comp_incl (φ : C(D, D')) (θ₁ : C(D', B)) (p : C(E, B)) :
    ((ofComp φ θ₁).pullbackMap p).comp (incl p (θ₁.comp φ)) =
      (incl p θ₁).comp (ContinuousMap.mapPullbackFst φ (θ₁.coe_comp φ).symm p) :=
  ContinuousMap.ext fun y ↦ Pullback.ext (by simp) (MooreReplacement.ext (by simp) (by simp))

/-- **The map of homotopy pullbacks does not move the point of `E`**: followed by the projection to
`E`, it is the projection to `E`. -/
theorem proj_comp_pullbackSnd_comp_pullbackMap (f : MooreOverMap θ₀ θ₁) (p : C(E, B)) :
    ((proj p).comp (ContinuousMap.pullbackSnd θ₁ (endpoint p))).comp (f.pullbackMap p) =
      (proj p).comp (ContinuousMap.pullbackSnd θ₀ (endpoint p)) :=
  ContinuousMap.ext fun y ↦ by simp

/-- **Naturality in maps over `B`**: the map of homotopy pullbacks induced by a map of parameter
spaces over `B` commutes with the one induced by a map `l : E → E'` over `B`. -/
theorem mapOver_comp_pullbackMap (f : MooreOverMap θ₀ θ₁) {p : C(E, B)} {q : C(E', B)}
    (l : C(E, E')) (hl : q.comp l = p) :
    (mapOver θ₁ l hl).comp (f.pullbackMap p) = (f.pullbackMap q).comp (mapOver θ₀ l hl) :=
  ContinuousMap.ext fun y ↦ Pullback.ext (by simp) (MooreReplacement.ext (by simp) (by simp))

/-- **Appending paths and then the paths of a map over `B`** is appending the extended paths: the
map of homotopy pullbacks and the map of pulled-back based path fibrations induced by a map over `B`
correspond under appending paths to the points of the fibre of `p` over `b`. -/
theorem pullbackMap_comp_appendFromMap (f : MooreOverMap θ₀ θ₁) (p : C(E, B)) (b : B) :
    (f.pullbackMap p).comp (appendFromMap p θ₀ b) =
      (appendFromMap p θ₁ b).comp ((ContinuousMap.id _).prodMap (f.pathMap b)) :=
  ContinuousMap.ext fun z ↦ Pullback.ext (by simp) <| MooreReplacement.ext (by simp) <| by
    simp [MoorePath.trans_assoc]

/-! ### Homotopy invariance -/

/-- **Homotopic maps over `B` induce homotopic maps of homotopy pullbacks.** -/
theorem Homotopic.pullbackMap {f g : MooreOverMap θ₀ θ₁} (h : f.Homotopic g) (p : C(E, B)) :
    (f.pullbackMap p).Homotopic (g.pullbackMap p) := by
  obtain ⟨F, h₀, h₁⟩ := homotopic_iff.1 h
  -- The homotopy pullback over `[0, 1] × D` is the product of `[0, 1]` with the one over `D`.
  let j : C(unitInterval × MooreReplacementPullback p θ₀,
      MooreReplacementPullback p (θ₀.comp .snd : C(unitInterval × D, B))) :=
    ⟨fun z ↦ ⟨((z.1, z.2.fst), z.2.snd), z.2.property⟩,
      ((continuous_fst.prodMk (Pullback.continuous_fst.comp continuous_snd)).prodMk
        (Pullback.continuous_snd.comp continuous_snd)).subtype_mk _⟩
  have hj₁ (z) : (j z).fst = (z.1, z.2.fst) := rfl
  have hj₂ (z) : (j z).snd = z.2.snd := rfl
  refine ⟨⟨(F.pullbackMap p).comp j, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · exact Pullback.ext (by simp [hj₁, h₀])
      (MooreReplacement.ext (by simp [hj₂]) (by simp [hj₁, hj₂, h₀]))
  · exact Pullback.ext (by simp [hj₁, h₁])
      (MooreReplacement.ext (by simp [hj₂]) (by simp [hj₁, hj₂, h₁]))

/-- **A homotopy equivalence over `B` induces a homotopy equivalence of homotopy pullbacks.** -/
def pullbackHomotopyEquiv (f : MooreOverMap θ₀ θ₁) (g : MooreOverMap θ₁ θ₀)
    (hgf : (g.comp f).Homotopic (.id θ₀)) (hfg : (f.comp g).Homotopic (.id θ₁)) (p : C(E, B)) :
    ContinuousMap.HomotopyEquiv (MooreReplacementPullback p θ₀)
      (MooreReplacementPullback p θ₁) where
  toFun := f.pullbackMap p
  invFun := g.pullbackMap p
  left_inv := by simpa only [pullbackMap_comp, pullbackMap_id] using hgf.pullbackMap p
  right_inv := by simpa only [pullbackMap_comp, pullbackMap_id] using hfg.pullbackMap p

@[simp]
theorem pullbackHomotopyEquiv_toFun (f : MooreOverMap θ₀ θ₁) (g : MooreOverMap θ₁ θ₀)
    (hgf : (g.comp f).Homotopic (.id θ₀)) (hfg : (f.comp g).Homotopic (.id θ₁)) (p : C(E, B)) :
    (pullbackHomotopyEquiv f g hgf hfg p).toFun = f.pullbackMap p :=
  (rfl)

@[simp]
theorem pullbackHomotopyEquiv_invFun (f : MooreOverMap θ₀ θ₁) (g : MooreOverMap θ₁ θ₀)
    (hgf : (g.comp f).Homotopic (.id θ₀)) (hfg : (f.comp g).Homotopic (.id θ₁)) (p : C(E, B)) :
    (pullbackHomotopyEquiv f g hgf hfg p).invFun = g.pullbackMap p :=
  (rfl)

end TauCeti.MooreOverMap
