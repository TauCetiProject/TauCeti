/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.OverMap
public import TauCeti.Topology.PathSpace.Moore.Replacement.Append.Pullback

/-!
# Maps over a space up to Moore paths and homotopy pullbacks

Let `p : E → X` be a map, with Moore-path replacement `E' = {(e, γ) | γ starts at p e} → X`. The
homotopy pullback of `p` along a map `θ₀ : D → X` is `D ×_X E'`
(`TauCeti.MooreReplacementPullback`), the space of triples `(d, (e, γ))` where `γ` goes from `p e`
to `θ₀ d`. A map over `X` up to Moore paths from `θ₀` to `θ₁ : D' → X`, that is, a map `φ : D → D'`
with a continuous family of Moore paths `τ d` from `θ₀ d` to `θ₁ (φ d)` (`TauCeti.MooreOverMap`),
induces a map of homotopy pullbacks

`D ×_X E' → D' ×_X E'`,  `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ τ d))`

(`TauCeti.MooreOverMap.replacementPullbackMap`). As concatenation of Moore paths is strictly
associative and unital, this is strictly functorial in the map over `X`; homotopic maps over `X`
induce homotopic maps. It is the identity on the points `e`, so it lies over `E`. For a homotopy `H`
from `θ₀` to `θ₁ ∘ φ` and the map over `X` given by its tracks (`TauCeti.MooreOverMap.ofHomotopy`),
it is `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ H_d))`, where `H_d` is the track of `H` at `d`.

Appending paths sends the fibre `F'_b` of `E'` over a point `b` and the pulled-back based path
fibration `θ₀^* P_b X` to the homotopy pullback. Under this operation the map of homotopy pullbacks
corresponds to the map `TauCeti.MooreOverMap.pathMap` of the pulled-back path fibrations
(`TauCeti.MooreOverMap.replacementPullbackMap_comp_appendFromMap`). This is how a statement about
chains on the path fibrations becomes one about the homotopy pullbacks of all maps `p`.

## Main definitions

* `TauCeti.MooreOverMap.replacementPullbackMap`: the map of homotopy pullbacks.
* `TauCeti.MooreOverMap.replacementPullbackHomotopyEquiv`: the homotopy equivalence of homotopy
  pullbacks induced by a homotopy equivalence over `X`.

## Main results

In the namespace `TauCeti.MooreOverMap`:

* `replacementPullbackMap_id`, `replacementPullbackMap_comp`: functoriality.
* `Homotopic.replacementPullbackMap`: homotopy invariance.
* `homotopic_replacementPullbackMap_ofHomotopy`: the map of a homotopy which only moves the map of
  parameter spaces is homotopic to a base change.
* `mapOver_comp_replacementPullbackMap`: naturality in maps over `X`.
* `replacementPullbackMap_comp_appendFromMap`: compatibility with appending paths.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7.
-/

public section

noncomputable section

open Function

namespace TauCeti.MooreOverMap

open MooreReplacement MooreReplacementPullback

variable {D D' D'' X E : Type*} [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace D'']
  [TopologicalSpace X] [TopologicalSpace E]
  {θ₀ : C(D, X)} {θ₁ : C(D', X)} {θ₂ : C(D'', X)}

/-- **The map of homotopy pullbacks** of `p : E → X` induced by a map over `X` up to Moore paths:
`(d, (e, γ)) ↦ (φ d, (e, γ ⋆ τ d))`. -/
def replacementPullbackMap (f : MooreOverMap θ₀ θ₁) (p : C(E, X)) :
    C(MooreReplacementPullback p θ₀, MooreReplacementPullback p θ₁) where
  toFun y := ⟨(f.toMap y.fst, MooreReplacement.mk y.snd.point
    (y.snd.path.trans (f.path y.fst) (by simp)) (by simp)), by simp⟩
  continuous_toFun := by
    refine ((f.toMap.continuous.comp Pullback.continuous_fst).prodMk
      (continuous_mk (MooreReplacement.continuous_point.comp Pullback.continuous_snd) ?_ _)
        ).subtype_mk _
    exact (continuous_path.comp Pullback.continuous_snd).moorePath_trans
      (f.path.continuous.comp Pullback.continuous_fst) _

@[simp]
theorem fst_replacementPullbackMap (f : MooreOverMap θ₀ θ₁) (p : C(E, X))
    (y : MooreReplacementPullback p θ₀) :
    (f.replacementPullbackMap p y).fst = f.toMap y.fst :=
  (rfl)

@[simp]
theorem snd_replacementPullbackMap (f : MooreOverMap θ₀ θ₁) (p : C(E, X))
    (y : MooreReplacementPullback p θ₀) :
    (f.replacementPullbackMap p y).snd =
      MooreReplacement.mk y.snd.point (y.snd.path.trans (f.path y.fst) (by simp)) (by simp) :=
  (rfl)

/-- The identity over `X` induces the identity of homotopy pullbacks. -/
@[simp]
theorem replacementPullbackMap_id (p : C(E, X)) :
    (MooreOverMap.id θ₀).replacementPullbackMap p = .id _ :=
  ContinuousMap.ext fun _ ↦ Pullback.ext (by simp) <| MooreReplacement.ext (by simp) (by simp)

/-- A composite over `X` induces the composite of the maps of homotopy pullbacks. -/
theorem replacementPullbackMap_comp (g : MooreOverMap θ₁ θ₂) (f : MooreOverMap θ₀ θ₁)
    (p : C(E, X)) :
    (g.comp f).replacementPullbackMap p =
      (g.replacementPullbackMap p).comp (f.replacementPullbackMap p) :=
  ContinuousMap.ext fun _ ↦ Pullback.ext (by simp) <| MooreReplacement.ext (by simp) <| by
    simp [MoorePath.trans_assoc]

/-- For a map `φ` of parameter spaces, with constant paths, the map of homotopy pullbacks of
`θ₁ ∘ φ` and `θ₁` is the base change of `φ`. -/
theorem replacementPullbackMap_ofComp (φ : C(D, D')) (θ₁ : C(D', X)) (p : C(E, X)) :
    (ofComp φ θ₁).replacementPullbackMap p =
      ContinuousMap.mapPullbackFst φ (θ₁.coe_comp φ).symm (endpoint p) :=
  ContinuousMap.ext fun _ ↦ Pullback.ext (by simp) <| MooreReplacement.ext (by simp) (by simp)

/-- For a map `φ` of parameter spaces, the map of homotopy pullbacks is the base change
`(d, e) ↦ (φ d, e)` on the pullbacks of `p`, included by constant paths. -/
theorem replacementPullbackMap_ofComp_comp_incl (φ : C(D, D')) (θ₁ : C(D', X)) (p : C(E, X)) :
    ((ofComp φ θ₁).replacementPullbackMap p).comp (MooreReplacementPullback.incl p (θ₁.comp φ)) =
      (MooreReplacementPullback.incl p θ₁).comp
        (ContinuousMap.mapPullbackFst φ (θ₁.coe_comp φ).symm p) :=
  ContinuousMap.ext fun _ ↦ Pullback.ext (by simp) <| MooreReplacement.ext (by simp) (by simp)

/-- The map of homotopy pullbacks covers the map of parameter spaces. -/
theorem pullbackFst_comp_replacementPullbackMap (f : MooreOverMap θ₀ θ₁) (p : C(E, X)) :
    (ContinuousMap.pullbackFst θ₁ (endpoint p)).comp (f.replacementPullbackMap p) =
      f.toMap.comp (ContinuousMap.pullbackFst θ₀ (endpoint p)) :=
  ContinuousMap.ext fun _ ↦ by simp

/-- **The map of homotopy pullbacks lies over `E`**: it does not change the point `e` of
`(d, (e, γ))`. -/
theorem proj_comp_pullbackSnd_comp_replacementPullbackMap (f : MooreOverMap θ₀ θ₁) (p : C(E, X)) :
    ((proj p).comp (ContinuousMap.pullbackSnd θ₁ (endpoint p))).comp (f.replacementPullbackMap p) =
      (proj p).comp (ContinuousMap.pullbackSnd θ₀ (endpoint p)) :=
  ContinuousMap.ext fun _ ↦ by simp

/-- **The map of homotopy pullbacks is natural in maps over `X`**: it commutes with the maps induced
by a map `h : E → E'` over `X`. -/
theorem mapOver_comp_replacementPullbackMap {E' : Type*} [TopologicalSpace E'] {p : C(E, X)}
    {p' : C(E', X)} (h : C(E, E')) (hh : p'.comp h = p) (f : MooreOverMap θ₀ θ₁) :
    (mapOver θ₁ h hh).comp (f.replacementPullbackMap p) =
      (f.replacementPullbackMap p').comp (mapOver θ₀ h hh) :=
  ContinuousMap.ext fun _ ↦ Pullback.ext (by simp) <| MooreReplacement.ext (by simp) (by simp)

/-- **Appending paths and then those of a map over `X`**: under appending the paths of the
pulled-back based path fibrations to the points of the fibre of `p`, the map of homotopy pullbacks
corresponds to the map of path fibrations. -/
theorem replacementPullbackMap_comp_appendFromMap (f : MooreOverMap θ₀ θ₁) (p : C(E, X)) (b : X) :
    (f.replacementPullbackMap p).comp (appendFromMap p θ₀ b) =
      (appendFromMap p θ₁ b).comp ((ContinuousMap.id _).prodMap (f.pathMap b)) :=
  ContinuousMap.ext fun z ↦ Pullback.ext (by simp) <| MooreReplacement.ext (by simp) <| by
    simp [MoorePath.trans_assoc]

/-- **Homotopy invariance**: homotopic maps over `X` induce homotopic maps of homotopy
pullbacks. -/
theorem Homotopic.replacementPullbackMap {f g : MooreOverMap θ₀ θ₁} (h : f.Homotopic g)
    (p : C(E, X)) :
    (f.replacementPullbackMap p).Homotopic (g.replacementPullbackMap p) := by
  obtain ⟨F, h₀, h₁⟩ := homotopic_iff.1 h
  -- The homotopy pullback over `[0, 1] × D` is the product of `[0, 1]` with the one over `D`.
  let j : C(unitInterval × MooreReplacementPullback p θ₀,
      MooreReplacementPullback p (θ₀.comp .snd : C(unitInterval × D, X))) :=
    ⟨fun z ↦ ⟨((z.1, z.2.fst), z.2.snd), z.2.property⟩,
      ((continuous_fst.prodMk (Pullback.continuous_fst.comp continuous_snd)).prodMk
        (Pullback.continuous_snd.comp continuous_snd)).subtype_mk _⟩
  have hj₁ (z) : (j z).fst = (z.1, z.2.fst) := rfl
  have hj₂ (z) : (j z).snd = z.2.snd := rfl
  exact ⟨⟨(F.replacementPullbackMap p).comp j,
    fun y ↦ Pullback.ext (by simp [hj₁, h₀])
      (MooreReplacement.ext (by simp [hj₂]) (by simp [hj₁, hj₂, h₀])),
    fun y ↦ Pullback.ext (by simp [hj₁, h₁])
      (MooreReplacement.ext (by simp [hj₂]) (by simp [hj₁, hj₂, h₁]))⟩⟩

/-- **A homotopy which only moves the map of parameter spaces**: if `H` is the composite of `θ₁`
with a homotopy `K` from `φ₀` to `φ`, the map `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ H_d))` of homotopy
pullbacks is homotopic to the base change `(d, x) ↦ (φ₀ d, x)` of `φ₀`. For `K` constant this says
that the tracks of a constant homotopy can be left out. -/
theorem homotopic_replacementPullbackMap_ofHomotopy {φ₀ φ : C(D, D')} (K : φ₀.Homotopy φ)
    (H : θ₀.Homotopy (θ₁.comp φ)) (hH : ∀ x, H x = θ₁ (K x)) (p : C(E, X)) :
    ((ofHomotopy φ H).replacementPullbackMap p).Homotopic (ContinuousMap.mapPullbackFst φ₀
      (by funext d; simpa using (hH (0, d)).symm) (endpoint p)) := by
  obtain rfl : θ₀ = θ₁.comp φ₀ := ContinuousMap.ext fun d ↦ by simpa using hH (0, d)
  obtain rfl : H = (ContinuousMap.Homotopy.refl θ₁).comp K :=
    ContinuousMap.Homotopy.ext fun x ↦ by simp [hH]
  rw [← ofComp_comp_ofTrack, ← replacementPullbackMap_ofComp]
  exact (homotopic_ofComp_comp_ofTrack K θ₁).replacementPullbackMap p

/-- **Homotopy equivalences over `X` induce homotopy equivalences of homotopy pullbacks**: if `f`
and `g` are inverse to each other up to homotopy over `X`, so are the induced maps. -/
def replacementPullbackHomotopyEquiv (f : MooreOverMap θ₀ θ₁) (g : MooreOverMap θ₁ θ₀)
    (hgf : (g.comp f).Homotopic (.id θ₀)) (hfg : (f.comp g).Homotopic (.id θ₁)) (p : C(E, X)) :
    ContinuousMap.HomotopyEquiv (MooreReplacementPullback p θ₀)
      (MooreReplacementPullback p θ₁) where
  toFun := f.replacementPullbackMap p
  invFun := g.replacementPullbackMap p
  left_inv := by simpa [replacementPullbackMap_comp] using hgf.replacementPullbackMap p
  right_inv := by simpa [replacementPullbackMap_comp] using hfg.replacementPullbackMap p

@[simp]
theorem replacementPullbackHomotopyEquiv_toFun (f : MooreOverMap θ₀ θ₁) (g : MooreOverMap θ₁ θ₀)
    (hgf : (g.comp f).Homotopic (.id θ₀)) (hfg : (f.comp g).Homotopic (.id θ₁)) (p : C(E, X)) :
    (f.replacementPullbackHomotopyEquiv g hgf hfg p).toFun = f.replacementPullbackMap p :=
  (rfl)

@[simp]
theorem replacementPullbackHomotopyEquiv_invFun (f : MooreOverMap θ₀ θ₁) (g : MooreOverMap θ₁ θ₀)
    (hgf : (g.comp f).Homotopic (.id θ₀)) (hfg : (f.comp g).Homotopic (.id θ₁)) (p : C(E, X)) :
    (f.replacementPullbackHomotopyEquiv g hgf hfg p).invFun = g.replacementPullbackMap p :=
  (rfl)

end TauCeti.MooreOverMap
