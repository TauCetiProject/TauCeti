/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Track.Pullback
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.PathSpace.Moore.Comparison.Trans
import TauCeti.Topology.PathSpace.Moore.Truncate

/-!
# Homotopies between maps of homotopy pullbacks

Let `p : E → B` be a map, and `E' = {(e, γ) | γ starts at p e}` the total space of its Moore-path
replacement. A map `φ : D → D'` and a homotopy `H` from `θ₀ : D → B` to `θ ∘ φ`, for `θ : D' → B`,
induce the map of homotopy pullbacks `D ×_B E' → D' ×_B E'`, `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ H_d))`,
where `H_d` is the track of `H` at `d` (`TauCeti.MooreReplacementPullback.mapTrack`). This file
shows how it depends on `φ` and `H` up to homotopy.

* If `H` is the composite of `θ` with a homotopy from `φ₀` to `φ`, the map is homotopic to the base
  change `(d, x) ↦ (φ₀ d, x)` of `φ₀`
  (`TauCeti.MooreReplacementPullback.homotopic_mapTrack_mapPullbackFst`). For instance the map of a
  constant homotopy is homotopic to the base change of `φ`.
* The map of a concatenation of homotopies is homotopic to the composite of the maps
  (`TauCeti.MooreReplacementPullback.homotopic_mapTrack_trans`).
* A homotopy between two maps `θ₀, θ₁ : D → B` induces a homotopy equivalence of their homotopy
  pullbacks with `p` (`TauCeti.MooreReplacementPullback.homotopyEquivOfHomotopy`), whose homotopy
  inverse appends the reversed tracks.

So the homotopy pullbacks of `p` along homotopic maps are identified by the homotopy, compatibly
with concatenation. This is what allows one to replace an evaluation map on an approximation of `B`
by a homotopic one.

The proofs use the tracks of reversed homotopies, of homotopies composed with a map of parameters,
and of concatenations, which are computed first.

## Main definitions

* `TauCeti.MooreReplacementPullback.homotopyEquivOfHomotopy`: the homotopy equivalence of homotopy
  pullbacks induced by a homotopy.

## Main results

* `TauCeti.MooreReplacementPullback.homotopic_mapTrack_mapPullbackFst`: the map of a homotopy which
  moves only the parameter map.
* `TauCeti.MooreReplacementPullback.homotopic_mapTrack_trans`: the map of a concatenation.
* `TauCeti.MooreReplacementPullback.mapPullbackFst_comp_homotopyEquivOfHomotopy`: the map of a
  homotopy is the homotopy equivalence of the homotopy, followed by a base change.
* `TauCeti.MooreReplacementPullback.homotopic_mapTrack_trans_compContinuousMap`: changing the target
  map along a homotopy.
* `ContinuousMap.Homotopy.mooreTrack_symm`, `ContinuousMap.Homotopy.mooreTrack_compContinuousMap`,
  `ContinuousMap.Homotopy.mooreTrack_trans_mooreTrack`: the tracks of reversed, composed and
  concatenated homotopies.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7.
-/

public noncomputable section

open Function unitInterval
open scoped NNReal

/-! ### Tracks of reversed and of concatenated homotopies -/

namespace ContinuousMap.Homotopy

variable {D B : Type*} [TopologicalSpace D] [TopologicalSpace B] {θ₀ θ₁ θ₂ : C(D, B)}

/-- The track of the reversed homotopy is the reversed track. -/
@[simp]
theorem mooreTrack_symm (H : θ₀.Homotopy θ₁) (d : D) :
    H.symm.mooreTrack d = (H.mooreTrack d).symm := by
  refine TauCeti.MoorePath.ext (by simp) fun t ↦ ?_
  simp only [mooreTrack_apply, symm_apply, TauCeti.MoorePath.symm_apply, length_mooreTrack]
  congr 2
  rcases le_total t 1 with ht | ht
  · have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.coe_nonneg, ht⟩
    rw [Set.projIcc_of_mem _ ht', Set.projIcc_of_mem _ (by simp [NNReal.coe_sub ht, ht])]
    ext
    simp [NNReal.coe_sub ht]
  · rw [Set.projIcc_of_right_le _ (by exact_mod_cast ht), tsub_eq_zero_of_le ht]
    simp

/-- The track at `d` of a homotopy composed with a map `φ` of parameters is its track at `φ d`. -/
@[simp]
theorem mooreTrack_compContinuousMap {D' : Type*} [TopologicalSpace D'] {θ θ' : C(D', B)}
    (H : θ.Homotopy θ') (φ : C(D, D')) (d : D) :
    (H.compContinuousMap φ).mooreTrack d = H.mooreTrack (φ d) :=
  TauCeti.MoorePath.ext (by simp) fun t ↦ by simp

/-- The tracks of two homotopies, one after the other, are the track of their concatenation,
reparametrized from length one to length two. -/
theorem mooreTrack_trans_mooreTrack (H : θ₀.Homotopy θ₁) (K : θ₁.Homotopy θ₂) (d : D) :
    (H.mooreTrack d).trans (K.mooreTrack d) (by simp) = ((H.trans K).mooreTrack d).rescale 2 := by
  simp only [mooreTrack_eq_toMoorePath, evalAt_trans, Path.transMoorePath_eq_rescale]

end ContinuousMap.Homotopy

/-! ### Homotopies of maps of homotopy pullbacks -/

namespace TauCeti.MooreReplacementPullback

open MooreReplacement

variable {D D' B E : Type*} [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace B]
  [TopologicalSpace E] {θ₀ : C(D, B)} {θ : C(D', B)} {φ₀ φ : C(D, D')} (p : C(E, B))

/-- **Maps to a homotopy pullback which append a family of paths are homotopic if the paths are**:
let `a s d` be points of `D'` and `τ s d` Moore paths from `θ₀ d` to `θ (a s d)`, continuous in
`s ∈ [0, 1]` and `d ∈ D`. Then two maps `(d, (e, γ)) ↦ (a s d, (e, γ ⋆ τ s d))`, for `s = 0` and
`s = 1`, are homotopic. -/
private theorem homotopic_of_forall_path_eq_trans {f g : C(MooreReplacementPullback p θ₀,
      MooreReplacementPullback p θ)} (a : C(I × D, D')) (τ : C(I × D, MoorePath B))
    (h₀ : ∀ x, (τ x).source = θ₀ x.2) (h₁ : ∀ x, (τ x).target = θ (a x))
    (hf : ∀ y, (f y).fst = a (0, y.fst) ∧ (f y).snd.point = y.snd.point ∧
      (f y).snd.path = y.snd.path.trans (τ (0, y.fst)) (by simp [h₀]))
    (hg : ∀ y, (g y).fst = a (1, y.fst) ∧ (g y).snd.point = y.snd.point ∧
      (g y).snd.path = y.snd.path.trans (τ (1, y.fst)) (by simp [h₀])) :
    f.Homotopic g := by
  have hs (z : I × MooreReplacementPullback p θ₀) : (z.2.snd.path.trans (τ (z.1, z.2.fst))
      (by simp [h₀])).source = p z.2.snd.point := by simp
  have ht (z : I × MooreReplacementPullback p θ₀) : θ (a (z.1, z.2.fst)) = endpoint p
      (mk z.2.snd.point (z.2.snd.path.trans (τ (z.1, z.2.fst)) (by simp [h₀])) (hs z)) := by
    simp [h₁]
  have hfst : Continuous fun z : I × MooreReplacementPullback p θ₀ ↦ (z.1, z.2.fst) :=
    continuous_fst.prodMk (Pullback.continuous_fst.comp continuous_snd)
  have hsnd : Continuous fun z : I × MooreReplacementPullback p θ₀ ↦ z.2.snd :=
    Pullback.continuous_snd.comp continuous_snd
  refine ⟨⟨⟨fun z ↦ ⟨(a (z.1, z.2.fst), mk z.2.snd.point (z.2.snd.path.trans (τ (z.1, z.2.fst))
    (by simp [h₀])) (hs z)), ht z⟩, ?_⟩, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · exact ((a.continuous.comp hfst).prodMk (continuous_mk
      (MooreReplacement.continuous_point.comp hsnd)
      ((continuous_path.comp hsnd).moorePath_trans (τ.continuous.comp hfst) _) _)).subtype_mk ht
  · exact Pullback.ext (hf y).1.symm <| MooreReplacement.ext
      ((point_mk _ _ _).trans (hf y).2.1.symm) ((path_mk _ _ _).trans (hf y).2.2.symm)
  · exact Pullback.ext (hg y).1.symm <| MooreReplacement.ext
      ((point_mk _ _ _).trans (hg y).2.1.symm) ((path_mk _ _ _).trans (hg y).2.2.symm)

/-- **A homotopy which only moves the parameter map**: if `H` is the composite of `θ` with a
homotopy `K` from `φ₀` to `φ`, the map `(d, (e, γ)) ↦ (φ d, (e, γ ⋆ H_d))` of homotopy pullbacks is
homotopic to the base change `(d, x) ↦ (φ₀ d, x)` of `φ₀`. For `K` constant this says that the track
of a constant homotopy can be left out. -/
theorem homotopic_mapTrack_mapPullbackFst (K : φ₀.Homotopy φ) (H : θ₀.Homotopy (θ.comp φ))
    (hH : ∀ x, H x = θ (K x)) (h₀ : ⇑θ ∘ φ₀ = θ₀) :
    (mapTrack p H).Homotopic (ContinuousMap.mapPullbackFst φ₀ h₀ (endpoint p)) := by
  -- Let `K` run up to the time `s`, and follow the track of `H` up to the same time.
  refine (homotopic_of_forall_path_eq_trans p K.toContinuousMap
    ⟨fun x ↦ (H.mooreTrack x.2).truncate (toNNReal x.1), by fun_prop⟩ (by simp) (fun x ↦ ?_)
    (fun y ↦ ⟨by simp, by simp, ?_⟩) (fun y ↦ ⟨by simp, by simp, ?_⟩)).symm
  · simp [hH]
  · simp
  · simp [MoorePath.truncate_of_length_le]

/-! ### The homotopy equivalence of a homotopy -/

/-- Appending the paths of a continuous family and then their reversals is homotopic to the identity
of the homotopy pullback. -/
private theorem homotopic_id_of_forall_path_eq_trans_symm
    {f : C(MooreReplacementPullback p θ₀, MooreReplacementPullback p θ₀)} (τ : C(D, MoorePath B))
    (h₀ : ∀ d, (τ d).source = θ₀ d)
    (hf : ∀ y, (f y).fst = y.fst ∧ (f y).snd.point = y.snd.point ∧
      (f y).snd.path = (y.snd.path.trans (τ y.fst) (by simp [h₀])).trans (τ y.fst).symm (by simp)) :
    f.Homotopic (ContinuousMap.id _) := by
  -- Retrace the paths, turning back earlier and earlier.
  have hc : Continuous fun x : I × D ↦ ((τ x.2).truncate (toNNReal x.1 * (τ x.2).length)).trans
      ((τ x.2).truncate (toNNReal x.1 * (τ x.2).length)).symm (by simp) := by
    have := MoorePath.continuous_length (X := B)
    fun_prop
  refine (homotopic_of_forall_path_eq_trans p (θ := θ₀) (f := .id _) (g := f) ContinuousMap.snd
    ⟨_, hc⟩ (by simp [h₀]) (by simp [h₀]) (fun y ↦ ⟨by simp, by simp, ?_⟩)
    fun y ↦ ⟨by simp [hf], by simp [hf], ?_⟩).symm
  · simp
  · simp [hf, MoorePath.trans_assoc, MoorePath.truncate_length]

/-- **The homotopy equivalence of homotopy pullbacks induced by a homotopy** `H` from `θ₀` to `θ₁`,
for a map `p : E → B`: `(d, (e, γ)) ↦ (d, (e, γ ⋆ H_d))`, where `H_d` is the track of `H` at `d`.
Its homotopy inverse is the map of the reversed homotopy. -/
def homotopyEquivOfHomotopy {θ₁ : C(D, B)} (H : θ₀.Homotopy θ₁) :
    ContinuousMap.HomotopyEquiv (MooreReplacementPullback p θ₀)
      (MooreReplacementPullback p θ₁) where
  toFun := mapTrack p (H.cast rfl θ₁.comp_id.symm)
  invFun := mapTrack p (H.symm.cast rfl θ₀.comp_id.symm)
  left_inv := homotopic_id_of_forall_path_eq_trans_symm p H.mooreTrack (by simp) fun y ↦
    ⟨by simp, by simp, by simp⟩
  right_inv := homotopic_id_of_forall_path_eq_trans_symm p H.symm.mooreTrack (by simp) fun y ↦
    ⟨by simp, by simp, by simp⟩

variable {θ₁ : C(D, B)}

/-- The homotopy equivalence of a homotopy is the map of homotopy pullbacks along it. -/
theorem homotopyEquivOfHomotopy_toFun (H : θ₀.Homotopy θ₁) :
    (homotopyEquivOfHomotopy p H).toFun = mapTrack p (H.cast rfl θ₁.comp_id.symm) :=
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
  fst_mapTrack p _ y

@[simp]
theorem snd_homotopyEquivOfHomotopy_apply (H : θ₀.Homotopy θ₁) (y : MooreReplacementPullback p θ₀) :
    (homotopyEquivOfHomotopy p H y).snd =
      mk y.snd.point (y.snd.path.trans (H.mooreTrack y.fst) (by simp)) (by simp) :=
  (snd_mapTrack p _ y).trans (by simp)

/-- **The map of a concatenation of homotopies** from `θ₀` to `θ₁` and from `θ₁` to `θ ∘ φ` is
homotopic to the homotopy equivalence of the first, followed by the map of the second. -/
theorem homotopic_mapTrack_trans (H : θ₀.Homotopy θ₁) (K : θ₁.Homotopy (θ.comp φ)) :
    (mapTrack p (H.trans K)).Homotopic
      ((mapTrack p K).comp (homotopyEquivOfHomotopy p H).toFun) := by
  -- Reparametrize the track of the concatenation from length one to length two.
  have hc : Continuous fun x : I × D ↦
      ((H.trans K).mooreTrack x.2).rescale (1 + toNNReal x.1) :=
    ((map_continuous _).comp continuous_snd).moorePath_rescale (by fun_prop) (by simp)
  refine homotopic_of_forall_path_eq_trans p (φ.comp ContinuousMap.snd) ⟨_, hc⟩
    (by simp) (fun x ↦ ?_) (fun y ↦ ⟨by simp, by simp, ?_⟩)
    (fun y ↦ ⟨by simp, by simp, ?_⟩)
  · simp [MoorePath.target_rescale]
  · have h := MoorePath.rescale_length ((H.trans K).mooreTrack y.fst)
    rw [ContinuousMap.Homotopy.length_mooreTrack] at h
    simp [h]
  · simp [MoorePath.trans_assoc, ContinuousMap.Homotopy.mooreTrack_trans_mooreTrack,
      one_add_one_eq_two]

/-- The map of homotopy pullbacks along a homotopy `H` from `θ₀` to `θ ∘ φ` is the homotopy
equivalence of `H`, followed by the base change of `φ`. -/
theorem mapPullbackFst_comp_homotopyEquivOfHomotopy (H : θ₀.Homotopy (θ.comp φ)) :
    (ContinuousMap.mapPullbackFst φ (θ.coe_comp φ).symm (endpoint p)).comp
      (homotopyEquivOfHomotopy p H).toFun = mapTrack p H :=
  ContinuousMap.ext fun y ↦ Pullback.ext (by simp) (MooreReplacement.ext (by simp) (by simp))

/-- **Moving the target map along a homotopy**: let `H` be a homotopy from `θ₀` to `θ ∘ φ` and `G`
one from `θ` to `θ'`. The map of homotopy pullbacks of `H` followed by `G ∘ φ` is homotopic to the
map of `H` followed by the homotopy equivalence of `G`. -/
theorem homotopic_mapTrack_trans_compContinuousMap {θ' : C(D', B)} (H : θ₀.Homotopy (θ.comp φ))
    (G : θ.Homotopy θ') :
    (mapTrack p (θ := θ') (φ := φ) (H.trans (G.compContinuousMap φ))).Homotopic
      ((homotopyEquivOfHomotopy p G).toFun.comp (mapTrack p H)) := by
  have h : (homotopyEquivOfHomotopy p G).toFun.comp (mapTrack p H) =
      (mapTrack p (θ := θ') (φ := φ) (G.compContinuousMap φ)).comp
        (homotopyEquivOfHomotopy p H).toFun :=
    ContinuousMap.ext fun y ↦ Pullback.ext (by simp) (MooreReplacement.ext (by simp) (by simp))
  exact h ▸ homotopic_mapTrack_trans p H (G.compContinuousMap φ)

end TauCeti.MooreReplacementPullback
