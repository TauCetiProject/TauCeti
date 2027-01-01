/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Pullback
public import TauCeti.Topology.PathSpace.Moore.Track
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.PathSpace.Moore.Comparison.Trans

/-!
# Maps over a space up to Moore paths

Let `θ₀ : D → X` and `θ₁ : D' → X` be maps to the same space. A **map over `X` up to Moore paths**
(`TauCeti.MooreOverMap θ₀ θ₁`) is a map `φ : D → D'` together with a continuous family of Moore
paths `τ d` in `X` from `θ₀ d` to `θ₁ (φ d)`. A homotopy from `θ₀` to `θ₁ ∘ φ` gives one, through
its tracks (`TauCeti.MooreOverMap.ofHomotopy`).

Such maps compose by concatenating the paths, `(ψ, σ) ∘ (φ, τ) = (ψ ∘ φ, d ↦ τ d ⋆ σ (φ d))`.
Since Moore concatenation is strictly associative and unital, so is this composition; this is the
reason for working with families of Moore paths instead of homotopies.

A map over `X` up to Moore paths acts on the pullbacks of the based path fibration `P_b X → X`, by
`(d, δ) ↦ (φ d, δ ⋆ τ d)` (`TauCeti.MooreOverMap.pathMap`). The action is strictly functorial
(`TauCeti.MooreOverMap.pathMap_id`, `TauCeti.MooreOverMap.pathMap_comp`) and commutes with the Moore
loops at `b`, which are put in front of `δ` (`TauCeti.MooreOverMap.pathMap_smul`).

Homotopies of maps over `X` move the map and the paths at the same time
(`TauCeti.MooreOverMap.Homotopic`). They are compatible with composition, and induce homotopies
through maps commuting with the Moore loops
(`TauCeti.MooreOverMap.Homotopic.exists_homotopy_pathMap`). A homotopy between two maps
`θ₀ θ₁ : D → X` makes them isomorphic up to homotopy over `X`: following its tracks
(`TauCeti.MooreOverMap.ofTrack`) and the tracks of the reversed homotopy are inverse to each other
up to homotopy, since a path followed by its reversal can be retracted
(`TauCeti.MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack`). Concatenating homotopies corresponds
to composing the maps over `X` which they give, up to homotopy
(`TauCeti.MooreOverMap.homotopic_ofTrack_trans`).

## Main definitions

* `TauCeti.MooreOverMap`: a map over `X` up to a continuous family of Moore paths.
* `TauCeti.MooreOverMap.id`, `TauCeti.MooreOverMap.comp`: identities and composition.
* `TauCeti.MooreOverMap.ofHomotopy`: the map over `X` given by the tracks of a homotopy.
* `TauCeti.MooreOverMap.ofTrack`: the identity of `D`, as a map over `X` between two homotopic maps.
* `TauCeti.MooreOverMap.ofComp`: a map `φ` of parameter spaces, as a map over `X` from `θ₁ ∘ φ` to
  `θ₁`.
* `TauCeti.MooreOverMap.ofCompEq`: a map `φ` of parameter spaces with `θ₁ ∘ φ = θ₀`, as a map over
  `X` from `θ₀` to `θ₁`.
* `TauCeti.MooreOverMap.Homotopic`: homotopic maps over `X`.
* `TauCeti.MooreOverMap.pathMap`: the induced map of pulled-back based path fibrations.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7.
-/

public section

noncomputable section

namespace TauCeti

variable {D D' D'' D''' X : Type*} [TopologicalSpace D] [TopologicalSpace D']
  [TopologicalSpace D''] [TopologicalSpace D'''] [TopologicalSpace X]

/-! ### Maps over a space up to Moore paths -/

/-- A **map over `X` up to Moore paths** from `θ₀ : D → X` to `θ₁ : D' → X`: a map `D → D'` and a
continuous family of Moore paths in `X` from `θ₀ d` to the image under `θ₁` of the image of `d`. -/
@[ext]
structure MooreOverMap (θ₀ : C(D, X)) (θ₁ : C(D', X)) where
  /-- The underlying map of parameter spaces. -/
  toMap : C(D, D')
  /-- The path from `θ₀ d` to `θ₁ (toMap d)`. -/
  path : C(D, MoorePath X)
  /-- The paths start at the values of `θ₀`. -/
  source_path (d : D) : (path d).source = θ₀ d
  /-- The paths end at the values of `θ₁ ∘ toMap`. -/
  target_path (d : D) : (path d).target = θ₁ (toMap d)

namespace MooreOverMap

attribute [simp] source_path target_path

variable {θ₀ : C(D, X)} {θ₁ : C(D', X)} {θ₂ : C(D'', X)} {θ₃ : C(D''', X)}

/-- The identity map over `X`, with constant paths. -/
protected def id (θ₀ : C(D, X)) : MooreOverMap θ₀ θ₀ where
  toMap := .id D
  path := ⟨fun d ↦ MoorePath.refl (θ₀ d), by fun_prop⟩
  source_path := by simp
  target_path := by simp

@[simp]
theorem toMap_id : (MooreOverMap.id θ₀).toMap = .id D := (rfl)

@[simp]
theorem path_id (d : D) : (MooreOverMap.id θ₀).path d = MoorePath.refl (θ₀ d) := (rfl)

/-- Composition of maps over `X` up to Moore paths, by concatenation of the paths. -/
def comp (g : MooreOverMap θ₁ θ₂) (f : MooreOverMap θ₀ θ₁) : MooreOverMap θ₀ θ₂ where
  toMap := g.toMap.comp f.toMap
  path := ⟨fun d ↦ (f.path d).trans (g.path (f.toMap d)) (by simp),
    f.path.continuous.moorePath_trans (g.path.continuous.comp f.toMap.continuous)
      fun d ↦ (f.target_path d).trans (g.source_path (f.toMap d)).symm⟩
  source_path := by simp
  target_path := by simp

@[simp]
theorem toMap_comp (g : MooreOverMap θ₁ θ₂) (f : MooreOverMap θ₀ θ₁) :
    (g.comp f).toMap = g.toMap.comp f.toMap := (rfl)

@[simp]
theorem path_comp (g : MooreOverMap θ₁ θ₂) (f : MooreOverMap θ₀ θ₁) (d : D) :
    (g.comp f).path d = (f.path d).trans (g.path (f.toMap d)) (by simp) := (rfl)

/-- The identity is a right identity for the composition. -/
@[simp]
theorem comp_id (f : MooreOverMap θ₀ θ₁) : f.comp (.id θ₀) = f := by
  ext1
  · simp
  · ext1 d
    simp

/-- The identity is a left identity for the composition. -/
@[simp]
theorem id_comp (f : MooreOverMap θ₀ θ₁) : (MooreOverMap.id θ₁).comp f = f := by
  ext1
  · simp
  · ext1 d
    simp

/-- The composition is associative. -/
theorem comp_assoc (h : MooreOverMap θ₂ θ₃) (g : MooreOverMap θ₁ θ₂) (f : MooreOverMap θ₀ θ₁) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext1
  · simp [ContinuousMap.comp_assoc]
  · ext1 d
    simp [MoorePath.trans_assoc]

/-- The map over `X` given by a map `φ` of parameter spaces and the tracks of a homotopy from `θ₀`
to `θ₁ ∘ φ`. -/
def ofHomotopy (φ : C(D, D')) (H : θ₀.Homotopy (θ₁.comp φ)) : MooreOverMap θ₀ θ₁ where
  toMap := φ
  path := H.mooreTrack
  source_path := by simp
  target_path := by simp

@[simp]
theorem toMap_ofHomotopy (φ : C(D, D')) (H : θ₀.Homotopy (θ₁.comp φ)) :
    (ofHomotopy φ H).toMap = φ := (rfl)

@[simp]
theorem path_ofHomotopy (φ : C(D, D')) (H : θ₀.Homotopy (θ₁.comp φ)) :
    (ofHomotopy φ H).path = H.mooreTrack := (rfl)

/-- The map over `X` from `θ₀` to `θ₁ : D → X` given by the identity of `D` and the tracks of a
homotopy from `θ₀` to `θ₁`. -/
def ofTrack {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) : MooreOverMap θ₀ θ₁ :=
  ofHomotopy (.id D) (H.cast rfl θ₁.comp_id.symm)

@[simp]
theorem toMap_ofTrack {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) : (ofTrack H).toMap = .id D := (rfl)

@[simp]
theorem path_ofTrack {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) : (ofTrack H).path = H.mooreTrack := by
  ext1 d
  simp [ofTrack]

/-- A map `φ` of parameter spaces with `θ₁ ∘ φ = θ₀` as a map over `X` from `θ₀` to `θ₁`, with
constant paths. -/
def ofCompEq (φ : C(D, D')) (h : θ₁.comp φ = θ₀) : MooreOverMap θ₀ θ₁ where
  toMap := φ
  path := ⟨fun d ↦ MoorePath.refl (θ₀ d), by fun_prop⟩
  source_path := by simp
  target_path d := by simpa using (DFunLike.congr_fun h d).symm

@[simp]
theorem toMap_ofCompEq (φ : C(D, D')) (h : θ₁.comp φ = θ₀) : (ofCompEq φ h).toMap = φ := (rfl)

@[simp]
theorem path_ofCompEq (φ : C(D, D')) (h : θ₁.comp φ = θ₀) (d : D) :
    (ofCompEq φ h).path d = MoorePath.refl (θ₀ d) := (rfl)

/-- The map over `X` given by the identity of the parameter space is the identity. -/
@[simp]
theorem ofCompEq_id : ofCompEq (.id D) θ₀.comp_id = .id θ₀ := by
  ext1
  · simp
  · ext1 d
    simp

/-- A map `φ` of parameter spaces as a map over `X` from `θ₁ ∘ φ` to `θ₁`, with constant paths. -/
def ofComp (φ : C(D, D')) (θ₁ : C(D', X)) : MooreOverMap (θ₁.comp φ) θ₁ :=
  ofCompEq φ rfl

/-- `ofComp` is the case of `ofCompEq` in which the map to `X` is the composite by definition. -/
theorem ofComp_eq_ofCompEq (φ : C(D, D')) (θ₁ : C(D', X)) : ofComp φ θ₁ = ofCompEq φ rfl := (rfl)

@[simp]
theorem toMap_ofComp (φ : C(D, D')) (θ₁ : C(D', X)) : (ofComp φ θ₁).toMap = φ := (rfl)

@[simp]
theorem path_ofComp (φ : C(D, D')) (θ₁ : C(D', X)) (d : D) :
    (ofComp φ θ₁).path d = MoorePath.refl (θ₁ (φ d)) := (rfl)

/-- The identity of the parameter space is the identity map over `X`. -/
@[simp]
theorem ofComp_id (θ₀ : C(D, X)) : ofComp (.id D) θ₀ = .id θ₀ :=
  ofCompEq_id

/-- Maps over `X` with constant paths compose to the map given by the composite of the maps of
parameter spaces. -/
theorem ofCompEq_comp_ofCompEq {φ : C(D, D')} {ψ : C(D', D'')} (h : θ₁.comp φ = θ₀)
    (h' : θ₂.comp ψ = θ₁) :
    (ofCompEq ψ h').comp (ofCompEq φ h) =
      ofCompEq (ψ.comp φ) (by rw [← ContinuousMap.comp_assoc, h', h]) := by
  ext1
  · simp
  · ext1 d
    simp [← DFunLike.congr_fun h d]

/-- A composite of maps of parameter spaces is the composite of the maps over `X`. -/
theorem ofComp_comp (φ : C(D, D')) (ψ : C(D', D'')) (θ₂ : C(D'', X)) :
    (ofComp ψ θ₂).comp (ofComp φ (θ₂.comp ψ)) = ofComp (ψ.comp φ) θ₂ :=
  ofCompEq_comp_ofCompEq _ _

/-- Following the tracks of a homotopy `H` to `θ₁ ∘ φ` and then applying a map `ψ` with
`θ₂ ∘ ψ = θ₁` is following the tracks of `H` and applying `ψ ∘ φ`. -/
theorem ofCompEq_comp_ofHomotopy {φ : C(D, D')} {ψ : C(D', D'')} (h : θ₂.comp ψ = θ₁)
    (H : θ₀.Homotopy (θ₁.comp φ)) :
    (ofCompEq ψ h).comp (ofHomotopy φ H) =
      ofHomotopy (ψ.comp φ) (H.cast rfl (by rw [← ContinuousMap.comp_assoc, h])) := by
  ext1
  · simp
  · ext1 d
    simp

/-- Applying a map `φ` with `θ₁ ∘ φ = θ₀`, and then a map `ψ` along the tracks of a homotopy `H`, is
applying `ψ ∘ φ` along the tracks of `H ∘ φ`. -/
theorem ofHomotopy_comp_ofCompEq {φ : C(D, D')} {ψ : C(D', D'')} (h : θ₁.comp φ = θ₀)
    (H : θ₁.Homotopy (θ₂.comp ψ)) :
    (ofHomotopy ψ H).comp (ofCompEq φ h) =
      ofHomotopy (ψ.comp φ) ((H.compContinuousMap φ).cast h (ContinuousMap.comp_assoc ..)) := by
  ext1
  · simp
  · ext1 d
    simp [← DFunLike.congr_fun h d]

/-- The map over `X` given by `φ` and a homotopy `H` from `θ₀` to `θ₁ ∘ φ` follows the tracks of `H`
and then applies `φ`. -/
theorem ofComp_comp_ofTrack (φ : C(D, D')) (H : θ₀.Homotopy (θ₁.comp φ)) :
    (ofComp φ θ₁).comp (ofTrack H) = ofHomotopy φ H := by
  ext1
  · simp
  · ext1 d
    simp

/-- Applying `φ` and then following the tracks of a homotopy `H` is following the tracks of `H ∘ φ`
and then applying `φ`. -/
theorem ofComp_comp_ofTrack_compContinuousMap (φ : C(D, D')) {θ θ' : C(D', X)}
    (H : θ.Homotopy θ') :
    (ofComp φ θ').comp (ofTrack (H.compContinuousMap φ)) = (ofTrack H).comp (ofComp φ θ) := by
  ext1
  · simp
  · ext1 d
    simp

/-! ### The action on pulled-back based path fibrations -/

section PathMap

variable {b : X}

/-- **The map of pulled-back based path fibrations** induced by a map over `X` up to Moore paths:
`(d, δ) ↦ (φ d, δ ⋆ τ d)`. -/
def pathMap (f : MooreOverMap θ₀ θ₁) (b : X) :
    C(MoorePathPullback θ₀ b, MoorePathPullback θ₁ b) where
  toFun x := ⟨(f.toMap x.point, ⟨x.path.trans (f.path x.point) (by simp), by simp⟩), by simp⟩
  continuous_toFun := by
    refine ((f.toMap.continuous.comp MoorePathPullback.continuous_point).prodMk
      (Continuous.subtype_mk ?_ _)).subtype_mk _
    exact MoorePathPullback.continuous_path.moorePath_trans
      (f.path.continuous.comp MoorePathPullback.continuous_point) _

@[simp]
theorem point_pathMap (f : MooreOverMap θ₀ θ₁) (x : MoorePathPullback θ₀ b) :
    (f.pathMap b x).point = f.toMap x.point :=
  MoorePathPullback.point_mk _ _ _

@[simp]
theorem path_pathMap (f : MooreOverMap θ₀ θ₁) (x : MoorePathPullback θ₀ b) :
    (f.pathMap b x).path = x.path.trans (f.path x.point) (by simp) :=
  (MoorePathPullback.path_mk _ _ _).trans (MoorePathFrom.toMoorePath_mk _ _)

/-- The identity over `X` induces the identity. -/
@[simp]
theorem pathMap_id : (MooreOverMap.id θ₀).pathMap b = .id _ := by
  ext1 x
  ext1 <;> simp

/-- A composite over `X` induces the composite. -/
theorem pathMap_comp (g : MooreOverMap θ₁ θ₂) (f : MooreOverMap θ₀ θ₁) :
    (g.comp f).pathMap b = (g.pathMap b).comp (f.pathMap b) := by
  ext1 x
  ext1 <;> simp [MoorePath.trans_assoc]

/-- The induced map commutes with the Moore loops at the base point, which are put in front. -/
theorem pathMap_smul (f : MooreOverMap θ₀ θ₁) (ω : MooreLoopSpace X b)
    (x : MoorePathPullback θ₀ b) : f.pathMap b (ω • x) = ω • f.pathMap b x := by
  ext1 <;> simp [MoorePath.trans_assoc]

end PathMap

/-! ### Homotopies -/

section Homotopic

open unitInterval

/-- Two maps over `X` up to Moore paths are **homotopic** if they are the ends of a family of such
maps, given as a map over `X` from `(t, d) ↦ θ₀ d` on `[0, 1] × D`. -/
def Homotopic (f g : MooreOverMap θ₀ θ₁) : Prop :=
  ∃ F : MooreOverMap (θ₀.comp .snd : C(I × D, X)) θ₁,
    (∀ d, F.toMap (0, d) = f.toMap d ∧ F.path (0, d) = f.path d) ∧
      ∀ d, F.toMap (1, d) = g.toMap d ∧ F.path (1, d) = g.path d

/-- Homotopic maps are the ends of a map over `X` from `(t, d) ↦ θ₀ d`. -/
theorem homotopic_iff {f g : MooreOverMap θ₀ θ₁} :
    f.Homotopic g ↔ ∃ F : MooreOverMap (θ₀.comp .snd : C(I × D, X)) θ₁,
      (∀ d, F.toMap (0, d) = f.toMap d ∧ F.path (0, d) = f.path d) ∧
        ∀ d, F.toMap (1, d) = g.toMap d ∧ F.path (1, d) = g.path d :=
  Iff.rfl

/-- Every map over `X` is homotopic to itself. -/
@[refl]
theorem Homotopic.refl (f : MooreOverMap θ₀ θ₁) : f.Homotopic f :=
  ⟨⟨f.toMap.comp .snd, f.path.comp .snd, by simp, by simp⟩, by simp, by simp⟩

/-- Homotopies of maps over `X` can be reversed. -/
@[symm]
theorem Homotopic.symm {f g : MooreOverMap θ₀ θ₁} (h : f.Homotopic g) : g.Homotopic f := by
  obtain ⟨F, h₀, h₁⟩ := h
  let s : C(I × D, I × D) := ⟨fun z ↦ (σ z.1, z.2), by fun_prop⟩
  exact ⟨⟨F.toMap.comp s, F.path.comp s, by simp [s], by simp [s]⟩, by simpa [s] using h₁,
    by simpa [s] using h₀⟩

/-- A homotopy of maps over `X` is a homotopy of pairs of a map of parameter spaces and a family of
paths, through families of paths with the required ends. -/
private theorem homotopic_iff_homotopicWith {f g : MooreOverMap θ₀ θ₁} :
    f.Homotopic g ↔ (f.toMap.prodMk f.path).HomotopicWith (g.toMap.prodMk g.path)
      fun h ↦ ∀ d, (h d).2.source = θ₀ d ∧ (h d).2.target = θ₁ (h d).1 := by
  refine ⟨fun ⟨F, h₀, h₁⟩ ↦ ⟨⟨⟨F.toMap.prodMk F.path, fun d ↦ ?_, fun d ↦ ?_⟩, fun t d ↦ ?_⟩⟩,
    fun ⟨F⟩ ↦ ⟨⟨ContinuousMap.fst.comp F.toContinuousMap, ContinuousMap.snd.comp F.toContinuousMap,
      fun z ↦ (F.prop z.1 z.2).1, fun z ↦ (F.prop z.1 z.2).2⟩, fun d ↦ ?_, fun d ↦ ?_⟩⟩
  · exact Prod.ext (h₀ d).1 (h₀ d).2
  · exact Prod.ext (h₁ d).1 (h₁ d).2
  · exact ⟨F.source_path (t, d), F.target_path (t, d)⟩
  · exact Prod.ext_iff.1 (F.apply_zero d)
  · exact Prod.ext_iff.1 (F.apply_one d)

/-- Homotopies of maps over `X` can be concatenated. -/
@[trans]
theorem Homotopic.trans {f g h : MooreOverMap θ₀ θ₁} (hfg : f.Homotopic g) (hgh : g.Homotopic h) :
    f.Homotopic h :=
  homotopic_iff_homotopicWith.2 <|
    (homotopic_iff_homotopicWith.1 hfg).trans (homotopic_iff_homotopicWith.1 hgh)

/-- Composition of maps over `X` up to Moore paths respects homotopies of the second map. -/
theorem Homotopic.comp_left {f g : MooreOverMap θ₁ θ₂} (h : f.Homotopic g)
    (e : MooreOverMap θ₀ θ₁) : (f.comp e).Homotopic (g.comp e) := by
  obtain ⟨F, h₀, h₁⟩ := h
  -- The map `e` at every time.
  let e' : MooreOverMap (θ₀.comp .snd : C(I × D, X)) (θ₁.comp .snd : C(I × D', X)) :=
    ⟨(ContinuousMap.id I).prodMap e.toMap, e.path.comp .snd, by simp, by simp⟩
  exact ⟨F.comp e', by simp [e', h₀], by simp [e', h₁]⟩

/-- Composition of maps over `X` up to Moore paths respects homotopies of the first map. -/
theorem Homotopic.comp_right {f g : MooreOverMap θ₀ θ₁} (h : f.Homotopic g)
    (e : MooreOverMap θ₁ θ₂) : (e.comp f).Homotopic (e.comp g) := by
  obtain ⟨F, h₀, h₁⟩ := h
  exact ⟨e.comp F, by simp [h₀], by simp [h₁]⟩

/-- Composition of maps over `X` up to Moore paths respects homotopies of both maps. -/
theorem Homotopic.comp {g g' : MooreOverMap θ₁ θ₂} {f f' : MooreOverMap θ₀ θ₁}
    (hg : g.Homotopic g') (hf : f.Homotopic f') : (g.comp f).Homotopic (g'.comp f') :=
  (hg.comp_left f).trans (hf.comp_right g')

/-- Following the tracks of a homotopy and then the reversed tracks is homotopic to the identity:
the paths turn around earlier and earlier. For the other composite, apply this to `H.symm`. -/
theorem homotopic_ofTrack_symm_comp_ofTrack {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) :
    ((ofTrack H.symm).comp (ofTrack H)).Homotopic (.id θ₀) := by
  let l (z : I × D) : NNReal := unitInterval.toNNReal (σ z.1)
  have hl : Continuous l := by fun_prop
  have h₁ (d) : (H.mooreTrack d).truncate 1 = H.mooreTrack d :=
    MoorePath.truncate_of_length_le _ (by simp)
  exact ⟨⟨.snd, ⟨fun z ↦ ((H.mooreTrack z.2).truncate (l z)).trans
      ((H.mooreTrack z.2).truncate (l z)).symm (by simp),
    (H.mooreTrack.continuous.comp continuous_snd).moorePath_retrace hl⟩, by simp, by simp⟩,
    fun d ↦ ⟨by simp, by simp [l, h₁]⟩, fun d ↦ ⟨by simp, by simp [l]⟩⟩

/-- **The tracks of a concatenated homotopy** are homotopic to the tracks of the first homotopy
followed by those of the second: the two differ by a change of speed. -/
theorem homotopic_ofTrack_trans {θ θ' : C(D, X)} (H : θ₀.Homotopy θ) (K : θ.Homotopy θ') :
    (ofTrack (H.trans K)).Homotopic ((ofTrack K).comp (ofTrack H)) := by
  have hl (z : I × D) : 1 + unitInterval.toNNReal z.1 ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos zero_le).ne'
  refine ⟨⟨.snd, ⟨fun z ↦ ((H.trans K).mooreTrack z.2).rescale (1 + unitInterval.toNNReal z.1),
    ((H.trans K).mooreTrack.continuous.comp continuous_snd).moorePath_rescale (by fun_prop) hl⟩,
      by simp, fun z ↦ by simp [MoorePath.target_rescale _ (hl z)]⟩,
    fun d ↦ ⟨by simp, ?_⟩, fun d ↦ ⟨by simp, ?_⟩⟩
  · simpa using ((H.trans K).mooreTrack d).rescale_length
  · simp [ContinuousMap.Homotopy.mooreTrack_eq_toMoorePath, one_add_one_eq_two,
      Path.transMoorePath_eq_rescale]

/-- **Homotopic maps of parameter spaces**: for a homotopy `G` from `φ` to `φ'`, following the
images under `θ₁` of the tracks of `G` and then applying `φ'` is homotopic to applying `φ`. -/
theorem homotopic_ofComp_comp_ofTrack {φ φ' : C(D, D')} (G : φ.Homotopy φ') (θ₁ : C(D', X)) :
    ((ofComp φ' θ₁).comp (ofTrack ((ContinuousMap.Homotopy.refl θ₁).comp G))).Homotopic
      (ofComp φ θ₁) := by
  set K := (ContinuousMap.Homotopy.refl θ₁).comp G
  -- At time `t`, follow the paths up to time `1 - t` and apply `G` at that time.
  refine ⟨⟨G.toContinuousMap.comp ⟨fun z ↦ (σ z.1, z.2), by fun_prop⟩,
    ⟨fun z ↦ (K.mooreTrack z.2).truncate (unitInterval.toNNReal (σ z.1)), by fun_prop⟩,
      by simp, fun z ↦ ?_⟩, fun d ↦ ⟨by simp, ?_⟩, fun d ↦ ⟨by simp, by simp⟩⟩
  · simp [K, -unitInterval.coe_symm_eq, Set.projIcc_val]
  · simpa using (K.mooreTrack d).truncate_length

/-- **Homotopies over `X` from a homotopy of maps of parameter spaces**: let `G` be a homotopy from
`φ` to `φ'`, and suppose that `θ₁ ∘ φ = θ₀`. Then applying `φ'` along the images under `θ₁` of the
tracks of `G` is homotopic to applying `φ` with constant paths. The images of the tracks are given
as the tracks of any homotopy `H` with values `θ₁ ∘ G`. -/
theorem homotopic_ofHomotopy_ofCompEq {φ φ' : C(D, D')} (G : φ.Homotopy φ') (h : θ₁.comp φ = θ₀)
    (H : θ₀.Homotopy (θ₁.comp φ')) (hH : ∀ x, H x = θ₁ (G x)) :
    (ofHomotopy φ' H).Homotopic (ofCompEq φ h) := by
  subst h
  obtain rfl : H = (ContinuousMap.Homotopy.refl θ₁).comp G := by
    ext x
    simpa using hH x
  rw [← ofComp_comp_ofTrack, ← ofComp_eq_ofCompEq]
  exact homotopic_ofComp_comp_ofTrack G θ₁

/-- Homotopic maps over `X` up to Moore paths induce maps of pulled-back based path fibrations which
are homotopic through maps commuting with the Moore loops at the base point. -/
theorem Homotopic.exists_homotopy_pathMap {f g : MooreOverMap θ₀ θ₁} (h : f.Homotopic g) (b : X) :
    ∃ H : (f.pathMap b).Homotopy (g.pathMap b),
      ∀ (t : I) (ω : MooreLoopSpace X b) (x : MoorePathPullback θ₀ b),
        H (t, ω • x) = ω • H (t, x) := by
  obtain ⟨F, h₀, h₁⟩ := h
  -- The pullback over `[0, 1] × D` is the product of `[0, 1]` with the pullback over `D`.
  let j (z : I × MoorePathPullback θ₀ b) :
      MoorePathPullback (θ₀.comp .snd : C(I × D, X)) b :=
    ⟨((z.1, z.2.point), z.2.toMoorePathFrom), by simp⟩
  have hj : Continuous j := by fun_prop
  have hj₁ (z) : (j z).point = (z.1, z.2.point) := MoorePathPullback.point_mk _ _ _
  have hj₂ (z) : (j z).path = z.2.path :=
    (MoorePathPullback.path_mk _ _ _).trans z.2.toMoorePathFrom_toMoorePath
  refine ⟨⟨⟨fun z ↦ F.pathMap b (j z), by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_⟩, fun t ω x ↦ ?_⟩
  · exact MoorePathPullback.ext (by simp [hj₁, h₀]) (by simp [hj₁, hj₂, h₀])
  · exact MoorePathPullback.ext (by simp [hj₁, h₁]) (by simp [hj₁, hj₂, h₁])
  · have hω : j (t, ω • x) = ω • j (t, x) :=
      MoorePathPullback.ext (by simp [hj₁]) (by simp [hj₂])
    exact (congrArg (F.pathMap b) hω).trans (F.pathMap_smul ω _)

end Homotopic

end MooreOverMap

end TauCeti
