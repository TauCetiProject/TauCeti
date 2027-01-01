/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Topology.PathSpace.Moore.Between.Basic
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
public import TauCeti.Topology.PathSpace.Moore.Truncate
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.PathSpace.Moore.Comparison.Trans

/-!
# Switching between homotopic maps along a Moore path

Let `H` be a homotopy from `θ₀ : B → X` to `θ₁ : B → X`. The **track** of `H` at a point `b`
(`ContinuousMap.Homotopy.mooreTrack`) is the path `t ↦ H (t, b)` from `θ₀ b` to `θ₁ b`, as a
Moore path of length one; it depends continuously on `b`. The reversed homotopy has the reversed
tracks (`ContinuousMap.Homotopy.mooreTrack_symm`), and the tracks of two homotopies, one after the
other, are the track of their concatenation, reparametrized from length one to length two
(`ContinuousMap.Homotopy.mooreTrack_trans_mooreTrack`).

A Moore path `γ` in `B` and a time `τ` give the Moore path in `X`

`θ₀ ∘ γ|[0, τ]`, then the track of `H` at `γ τ`, then `θ₁ ∘ γ|[τ, ∞)`

(`TauCeti.MoorePath.mapSplit`): the image of `γ` under `θ₀` up to time `τ` and under `θ₁` from
then on, joined by the track of the homotopy. It runs from `θ₀ (γ 0)` to `θ₁ γ.target` and depends
continuously on the path and the time (`Continuous.moorePath_mapSplit`). At time `0` it is the
track at the source followed by `θ₁ ∘ γ`, and at time `γ.length` it is `θ₀ ∘ γ` followed by the
track at the target.

Since Moore concatenation is strictly associative, splitting a concatenation `α · β` inside one of
its two pieces splits that piece and maps the other one whole:

* `mapSplit (α · β) (α.length + u) = (θ₀ ∘ α) · mapSplit β u`
  (`TauCeti.MoorePath.mapSplit_trans_length_add`);
* `mapSplit (α · β) τ = mapSplit α τ · (θ₁ ∘ β)` for `τ ≤ α.length`
  (`TauCeti.MoorePath.mapSplit_trans_of_le`).

These are the multiplicativity laws that make the paths of trajectories with a marked time,
mapped by `θ₀` before the mark and by `θ₁` after it, compatible with breaking, as in the
continuation cocycles comparing the twisting cocycles built from homotopic collapse maps.

Two maps `θ₀ : B → X` and `θ : B' → X` on different spaces are compared along a map `φ : B → B'`,
by a homotopy `H` from `θ₀` to `θ ∘ φ`. A Moore path `γ` in `B` and a Moore path `δ` in `B'`
starting at `φ γ.target` give the Moore path `(θ₀ ∘ γ) · (track of H at γ.target) · (θ ∘ δ)`
(`TauCeti.MoorePath.mapTrack`). It is multiplicative in `γ` on the left and in `δ` on the right
(`TauCeti.MoorePath.mapTrack_trans_left`, `TauCeti.MoorePath.mapTrack_trans_right`), and depends
continuously on the paths and on `φ` and `H` (`Continuous.moorePath_mapTrack`). Splitting `γ`
at `τ` is the case of the two pieces `γ|[0, τ]` and `γ|[τ, ∞)`, with `φ` the identity.

Tracks, joining and splitting are natural in the target: if the homotopy `H'` is `H` followed by a
map `g`, the track of `H'` is the track of `H` mapped by `g`
(`ContinuousMap.Homotopy.map_mooreTrack`), and so are the join of two paths by a track of `H'`
(`TauCeti.MoorePath.map_mapTrack`) and the splitting along `H'` (`TauCeti.MoorePath.map_mapSplit`).

## Main definitions

* `ContinuousMap.Homotopy.mooreTrack`: the track `t ↦ H (t, b)` of a homotopy at a point.
* `ContinuousMap.Homotopy.mooreTrackLoop`: the track at a point which both maps send to `x`, as a
  Moore loop at `x`.
* `ContinuousMap.Homotopy.mooreTrackPath`: the track at a point which the two maps send to `x₀`
  and to `x₁`, as a Moore path from `x₀` to `x₁`.
* `TauCeti.MoorePath.mapSplit`: a Moore path mapped by `θ₀` before a time and by `θ₁` after it.
* `TauCeti.MoorePath.mapTrack`: a Moore path mapped by `θ₀` and a Moore path mapped by `θ`, joined
  by the track of a homotopy from `θ₀` to `θ ∘ φ`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
-/

public section

noncomputable section

open scoped NNReal
open Set

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {θ₀ θ₁ : C(B, X)}

namespace ContinuousMap.Homotopy

/-- The **track** of a homotopy `H` from `θ₀` to `θ₁` at a point `b`: the path `t ↦ H (t, b)`
from `θ₀ b` to `θ₁ b`, as a Moore path of length one. It depends continuously on `b`. -/
def mooreTrack (H : θ₀.Homotopy θ₁) : C(B, TauCeti.MoorePath X) where
  toFun b := (H.evalAt b).toMoorePath
  continuous_toFun := by
    simp only [Path.toMoorePath_eq_ofUnitPath]
    refine TauCeti.MoorePath.continuous_ofUnitPath.comp <|
      ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [Function.uncurry_def, Path.coe_toContinuousMap, evalAt_apply]
    fun_prop

variable (H : θ₀.Homotopy θ₁) (b : B)

/-- The track of a homotopy at a point is the path `ContinuousMap.Homotopy.evalAt` it traces,
as a Moore path. -/
theorem mooreTrack_eq_toMoorePath : H.mooreTrack b = (H.evalAt b).toMoorePath :=
  (rfl)

@[simp]
theorem mooreTrack_apply (t : ℝ≥0) : H.mooreTrack b t = H (projIcc 0 1 zero_le_one t, b) := by
  rw [mooreTrack_eq_toMoorePath, Path.toMoorePath_eq_ofUnitPath, TauCeti.MoorePath.ofUnitPath_apply,
    Path.coe_toContinuousMap, evalAt_apply]

@[simp]
theorem length_mooreTrack : (H.mooreTrack b).length = 1 := by
  rw [mooreTrack_eq_toMoorePath, Path.length_toMoorePath]

@[simp]
theorem source_mooreTrack : (H.mooreTrack b).source = θ₀ b := by
  rw [mooreTrack_eq_toMoorePath, Path.source_toMoorePath]

@[simp]
theorem target_mooreTrack : (H.mooreTrack b).target = θ₁ b := by
  rw [mooreTrack_eq_toMoorePath, Path.target_toMoorePath]

/-- Replacing the ends of a homotopy by equal maps does not change its tracks. -/
@[simp]
theorem mooreTrack_cast {θ₀' θ₁' : C(B, X)} (h₀ : θ₀ = θ₀') (h₁ : θ₁ = θ₁') :
    (H.cast h₀ h₁).mooreTrack b = H.mooreTrack b :=
  TauCeti.MoorePath.ext (by simp) fun t ↦ by simp

/-- The track of the reversed homotopy is the reversed track. -/
@[simp]
theorem mooreTrack_symm : H.symm.mooreTrack b = (H.mooreTrack b).symm := by
  refine TauCeti.MoorePath.ext (by simp) fun t ↦ ?_
  rw [mooreTrack_apply, symm_apply, TauCeti.MoorePath.symm_apply, mooreTrack_apply,
    length_mooreTrack]
  congr 2
  refine Subtype.ext ?_
  rw [unitInterval.coe_symm_eq, coe_projIcc, coe_projIcc]
  rcases le_total t 1 with ht | ht
  · have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    simp [NNReal.coe_sub ht, ht']
  · have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    simp [tsub_eq_zero_of_le ht, ht']

/-- The tracks of two homotopies, one after the other, are the track of their concatenation,
reparametrized from length one to length two. -/
theorem mooreTrack_trans_mooreTrack {θ₂ : C(B, X)} (K : θ₁.Homotopy θ₂) :
    (H.mooreTrack b).trans (K.mooreTrack b) (by simp) = ((H.trans K).mooreTrack b).rescale 2 := by
  simp only [mooreTrack_eq_toMoorePath, evalAt_trans, Path.transMoorePath_eq_rescale]

/-- The tracks of a homotopy precomposed with a map `j` are the tracks at the images under `j`. -/
@[simp]
theorem mooreTrack_compContinuousMap {A : Type*} [TopologicalSpace A] (j : C(A, B)) (a : A) :
    (H.compContinuousMap j).mooreTrack a = H.mooreTrack (j a) :=
  TauCeti.MoorePath.ext (by simp) fun t ↦ by simp

/-- The **track loop** of a homotopy `H` from `θ₀` to `θ₁` at a point `b` which both maps send to
`x`: the track `t ↦ H (t, b)`, as a Moore loop at `x` of length one. -/
def mooreTrackLoop {b : B} {x : X} (h₀ : θ₀ b = x) (h₁ : θ₁ b = x) : TauCeti.MooreLoopSpace X x :=
  ⟨H.mooreTrack b, by simp [h₀], by simp [h₁]⟩

@[simp]
theorem toMoorePath_mooreTrackLoop {b : B} {x : X} (h₀ : θ₀ b = x) (h₁ : θ₁ b = x) :
    (H.mooreTrackLoop h₀ h₁).toMoorePath = H.mooreTrack b :=
  (rfl)

/-- The **track path** of a homotopy `H` from `θ₀` to `θ₁` at a point `b` which `θ₀` sends to `x₀`
and `θ₁` to `x₁`: the track `t ↦ H (t, b)`, as a Moore path from `x₀` to `x₁` of length one. -/
def mooreTrackPath {b : B} {x₀ x₁ : X} (h₀ : θ₀ b = x₀) (h₁ : θ₁ b = x₁) :
    TauCeti.MoorePathBetween X x₀ x₁ :=
  ⟨H.mooreTrack b, by simp [h₀], by simp [h₁]⟩

@[simp]
theorem toMoorePath_mooreTrackPath {b : B} {x₀ x₁ : X} (h₀ : θ₀ b = x₀) (h₁ : θ₁ b = x₁) :
    (H.mooreTrackPath h₀ h₁).toMoorePath = H.mooreTrack b :=
  TauCeti.MoorePathBetween.toMoorePath_mk _ _

/-- **The track of a homotopy is natural in the target**: if the homotopy `H'` is `H` followed by
`g`, its track at `b` is the track of `H` at `b` mapped by `g`. -/
theorem map_mooreTrack {X' : Type*} [TopologicalSpace X'] (g : C(X, X')) {θ₀' θ₁' : C(B, X')}
    {H' : θ₀'.Homotopy θ₁'} (hH : ∀ p, H' p = g (H p)) :
    (H.mooreTrack b).map g = H'.mooreTrack b :=
  TauCeti.MoorePath.ext (by simp) fun t ↦ by simp [TauCeti.MoorePath.map_apply, hH]

/-- **The track loop of a homotopy is natural in the target**: if the homotopy `H'` is `H` followed
by `g`, its track loop at `b` is the image under `Ωg` of the track loop of `H` at `b`. -/
theorem map_mooreTrackLoop {X' : Type*} [TopologicalSpace X'] (g : C(X, X')) {θ₀' θ₁' : C(B, X')}
    {H' : θ₀'.Homotopy θ₁'} (hH : ∀ p, H' p = g (H p)) {b : B} {x : X} {x' : X'} (hg : g x = x')
    (h₀ : θ₀ b = x) (h₁ : θ₁ b = x) (h₀' : θ₀' b = x') (h₁' : θ₁' b = x') :
    TauCeti.MooreLoopSpace.map g hg (H.mooreTrackLoop h₀ h₁) = H'.mooreTrackLoop h₀' h₁' :=
  TauCeti.MooreLoopSpace.ext <| by
    rw [TauCeti.MooreLoopSpace.toMoorePath_map, toMoorePath_mooreTrackLoop,
      toMoorePath_mooreTrackLoop, H.map_mooreTrack b g hH]

end ContinuousMap.Homotopy

namespace TauCeti

namespace MoorePath

/-! ### Joining two Moore paths by a track -/

section MapTrack

variable {B' : Type*} [TopologicalSpace B'] {φ : C(B, B')} {θ : C(B', X)}

/-- **Two Moore paths joined by the track of a homotopy.** Let `φ : B → B'`, and let `H` be a
homotopy from `θ₀ : B → X` to `θ ∘ φ`, for `θ : B' → X`. A Moore path `γ` in `B` and a Moore path
`δ` in `B'` starting at the image under `φ` of the end of `γ` give the Moore path
`θ₀ ∘ γ`, then `t ↦ H (t, γ.target)`, then `θ ∘ δ` in `X`. -/
def mapTrack (H : θ₀.Homotopy (θ.comp φ)) (γ : MoorePath B) (δ : MoorePath B')
    (h : φ γ.target = δ.source) : MoorePath X :=
  ((γ.map θ₀).trans (H.mooreTrack γ.target) (by simp)).trans (δ.map θ) (by simp [h])

variable (H : θ₀.Homotopy (θ.comp φ))

theorem mapTrack_def (γ : MoorePath B) (δ : MoorePath B') (h : φ γ.target = δ.source) :
    γ.mapTrack H δ h =
      ((γ.map θ₀).trans (H.mooreTrack γ.target) (by simp)).trans (δ.map θ) (by simp [h]) :=
  (rfl)

@[simp]
theorem source_mapTrack (γ : MoorePath B) (δ : MoorePath B') (h : φ γ.target = δ.source) :
    (γ.mapTrack H δ h).source = θ₀ γ.source := by
  simp [mapTrack]

@[simp]
theorem target_mapTrack (γ : MoorePath B) (δ : MoorePath B') (h : φ γ.target = δ.source) :
    (γ.mapTrack H δ h).target = θ δ.target := by
  simp [mapTrack]

/-- Joining two Moore paths by a track adds the length one of the track to their lengths. -/
@[simp]
theorem length_mapTrack (γ : MoorePath B) (δ : MoorePath B') (h : φ γ.target = δ.source) :
    (γ.mapTrack H δ h).length = γ.length + 1 + δ.length := by
  simp [mapTrack]

/-- A piece put in front of the first path is mapped by `θ₀`. -/
theorem mapTrack_trans_left (α γ : MoorePath B) (hα : α.target = γ.source) (δ : MoorePath B')
    (h : φ (α.trans γ hα).target = δ.source) :
    (α.trans γ hα).mapTrack H δ h =
      (α.map θ₀).trans (γ.mapTrack H δ (by simpa using h)) (by simp [hα]) := by
  simp only [mapTrack, map_trans, target_trans]
  refine Eq.trans ?_ (trans_assoc _ _ _ (by simp [hα]) _)
  congr 1
  exact trans_assoc _ _ _ _ _

/-- A piece put behind the second path is mapped by `θ`. -/
theorem mapTrack_trans_right (γ : MoorePath B) (δ ε : MoorePath B') (hδ : δ.target = ε.source)
    (h : φ γ.target = (δ.trans ε hδ).source) :
    γ.mapTrack H (δ.trans ε hδ) h =
      (γ.mapTrack H δ (by simpa using h)).trans (ε.map θ) (by simp [hδ]) := by
  simp only [mapTrack, map_trans]
  exact (trans_assoc _ _ _ _ (by simp [hδ])).symm

/-- **Joining by a track is natural in the target**: if the homotopy `H'` is `H` followed by `g`,
joining along `H'` is joining along `H` and then mapping by `g`. -/
theorem map_mapTrack {X' : Type*} [TopologicalSpace X'] (g : C(X, X')) {θ₀' : C(B, X')}
    {H' : θ₀'.Homotopy ((g.comp θ).comp φ)} (hH : ∀ p, H' p = g (H p)) (γ : MoorePath B)
    (δ : MoorePath B') (h : φ γ.target = δ.source) :
    (γ.mapTrack H δ h).map g = γ.mapTrack H' δ h := by
  obtain rfl : g.comp θ₀ = θ₀' := ContinuousMap.ext fun b ↦ by simpa using (hH (0, b)).symm
  simp only [mapTrack_def, map_trans, map_map, H.map_mooreTrack _ g hH]

/-- **Joining by a track is continuous**, in the two paths and in a parameter on which the map `φ`
and the homotopy depend continuously. -/
theorem _root_.Continuous.moorePath_mapTrack {Y Λ : Type*} [TopologicalSpace Y]
    [TopologicalSpace Λ] {φ : Λ → C(B, B')} {H : ∀ l, θ₀.Homotopy (θ.comp (φ l))}
    (hH : Continuous fun p : Λ × (unitInterval × B) ↦ H p.1 p.2) {l : Y → Λ}
    {f : Y → MoorePath B} {g : Y → MoorePath B'} (hl : Continuous l) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ y, φ (l y) (f y).target = (g y).source) :
    Continuous fun y ↦ (f y).mapTrack (H (l y)) (g y) (h y) := by
  have htrack : Continuous fun y ↦ (H (l y)).mooreTrack (f y).target := by
    simp only [ContinuousMap.Homotopy.mooreTrack_eq_toMoorePath, Path.toMoorePath_eq_ofUnitPath]
    refine continuous_ofUnitPath.comp (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    simp only [Function.uncurry_def, Path.coe_toContinuousMap, ContinuousMap.Homotopy.evalAt_apply]
    exact hH.comp ((hl.comp continuous_fst).prodMk
      (continuous_snd.prodMk ((continuous_target.comp hf).comp continuous_fst)))
  simp only [mapTrack]
  exact (((continuous_map θ₀).comp hf).moorePath_trans htrack _).moorePath_trans
    ((continuous_map θ).comp hg) _

end MapTrack

/-! ### Switching maps at a time -/

/-- A Moore path `γ` mapped by `θ₀` up to the time `τ` and by `θ₁` from then on, joined at `γ τ`
by the track of a homotopy `H` from `θ₀` to `θ₁`:
`θ₀ ∘ γ|[0, τ]`, then `t ↦ H (t, γ τ)`, then `θ₁ ∘ γ|[τ, ∞)`. It is `TauCeti.MoorePath.mapTrack`
for the two pieces of `γ` and the identity of `B`. -/
def mapSplit (H : θ₀.Homotopy θ₁) (γ : MoorePath B) (τ : ℝ≥0) : MoorePath X :=
  (γ.truncate τ).mapTrack (φ := .id B) (H.cast rfl (ContinuousMap.comp_id θ₁).symm) (γ.drop τ)
    (by simp)

variable (H : θ₀.Homotopy θ₁)

theorem mapSplit_def (γ : MoorePath B) (τ : ℝ≥0) :
    γ.mapSplit H τ = (γ.truncate τ).mapTrack (φ := .id B)
      (H.cast rfl (ContinuousMap.comp_id θ₁).symm) (γ.drop τ) (by simp) :=
  (rfl)

@[simp]
theorem source_mapSplit (γ : MoorePath B) (τ : ℝ≥0) : (γ.mapSplit H τ).source = θ₀ γ.source := by
  simp [mapSplit]

@[simp]
theorem target_mapSplit (γ : MoorePath B) (τ : ℝ≥0) : (γ.mapSplit H τ).target = θ₁ γ.target := by
  simp [mapSplit]

/-- Splitting a Moore path adds the length one of the track to its length. -/
@[simp]
theorem length_mapSplit (γ : MoorePath B) (τ : ℝ≥0) : (γ.mapSplit H τ).length = γ.length + 1 := by
  rw [mapSplit, length_mapTrack, length_truncate, length_drop, add_right_comm, min_comm,
    add_comm (min _ _), tsub_add_min]

/-- Split at time `0`, a Moore path is the track at its source followed by its image under `θ₁`. -/
@[simp]
theorem mapSplit_zero (γ : MoorePath B) :
    γ.mapSplit H 0 = (H.mooreTrack γ.source).trans (γ.map θ₁) (by simp) := by
  simp [mapSplit, mapTrack, source_def]

/-- Split at its length, a Moore path is its image under `θ₀` followed by the track at its
target. -/
@[simp]
theorem mapSplit_length (γ : MoorePath B) :
    γ.mapSplit H γ.length = (γ.map θ₀).trans (H.mooreTrack γ.target) (by simp) := by
  simp [mapSplit, mapTrack, target_def]

/-- Splitting a concatenation inside its second piece maps the first piece by `θ₀`. -/
@[simp]
theorem mapSplit_trans_length_add (α β : MoorePath B) (h : α.target = β.source) (u : ℝ≥0) :
    (α.trans β h).mapSplit H (α.length + u) =
      (α.map θ₀).trans (β.mapSplit H u) (by simp [h]) := by
  simp only [mapSplit, truncate_trans_length_add, drop_trans_length_add]
  exact mapTrack_trans_left ..

/-- Splitting a concatenation inside its first piece maps the second piece by `θ₁`. -/
theorem mapSplit_trans_of_le (α β : MoorePath B) (h : α.target = β.source) {τ : ℝ≥0}
    (hτ : τ ≤ α.length) :
    (α.trans β h).mapSplit H τ = (α.mapSplit H τ).trans (β.map θ₁) (by simp [h]) := by
  simp only [mapSplit, truncate_trans_of_le _ _ _ hτ, drop_trans_of_le _ _ _ hτ]
  exact mapTrack_trans_right ..

/-- **Splitting is natural in the target**: if the homotopy `H'` is `H` followed by `g`, splitting
along `H'` is splitting along `H` and then mapping by `g`. -/
theorem map_mapSplit {X' : Type*} [TopologicalSpace X'] (g : C(X, X')) {θ₀' θ₁' : C(B, X')}
    {H' : θ₀'.Homotopy θ₁'} (hH : ∀ p, H' p = g (H p)) (γ : MoorePath B) (τ : ℝ≥0) :
    (γ.mapSplit H τ).map g = γ.mapSplit H' τ := by
  obtain rfl : g.comp θ₀ = θ₀' := ContinuousMap.ext fun b ↦ by simpa using (hH (0, b)).symm
  obtain rfl : g.comp θ₁ = θ₁' := ContinuousMap.ext fun b ↦ by simpa using (hH (1, b)).symm
  exact map_mapTrack _ g (by simpa using hH) _ _ _

/-- Splitting is continuous in the path and the time. -/
@[fun_prop]
theorem _root_.Continuous.moorePath_mapSplit {Y : Type*} [TopologicalSpace Y]
    {f : Y → MoorePath B} {g : Y → ℝ≥0} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y ↦ (f y).mapSplit H (g y) :=
  Continuous.moorePath_mapTrack (l := fun _ ↦ ()) (φ := fun _ ↦ .id B)
    (H := fun _ ↦ H.cast rfl (ContinuousMap.comp_id θ₁).symm)
    ((map_continuous (H.cast rfl (ContinuousMap.comp_id θ₁).symm)).comp continuous_snd)
    continuous_const (hf.moorePath_truncate hg) (hf.moorePath_drop hg) _

end MoorePath

end TauCeti
