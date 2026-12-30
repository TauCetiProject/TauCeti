/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Track.Pullback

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
`(d, δ) ↦ (φ d, δ ⋆ τ d)` (`TauCeti.MooreOverMap.pathMap`). For the tracks of a homotopy this is
`TauCeti.MoorePathPullback.mapTrack` (`TauCeti.MooreOverMap.pathMap_ofHomotopy`). The action is
strictly functorial (`TauCeti.MooreOverMap.pathMap_id`, `TauCeti.MooreOverMap.pathMap_comp`) and
commutes with the Moore loops at `b`, which are put in front of `δ`
(`TauCeti.MooreOverMap.pathMap_smul`).

Homotopies of maps over `X` move the map and the paths at the same time
(`TauCeti.MooreOverMap.Homotopic`). They are compatible with composition, and induce homotopies
through maps commuting with the Moore loops
(`TauCeti.MooreOverMap.Homotopic.exists_homotopy_pathMap`). A homotopy between two maps
`θ₀ θ₁ : D → X` makes them isomorphic up to homotopy over `X`: following its tracks
(`TauCeti.MooreOverMap.ofTrack`) and the reversed tracks (`TauCeti.MooreOverMap.ofTrackSymm`) are
inverse to each other up to homotopy, since a path followed by its reversal can be retracted.

## Main definitions

* `TauCeti.MooreOverMap`: a map over `X` up to a continuous family of Moore paths.
* `TauCeti.MooreOverMap.id`, `TauCeti.MooreOverMap.comp`: identities and composition.
* `TauCeti.MooreOverMap.ofHomotopy`: the map over `X` given by the tracks of a homotopy.
* `TauCeti.MooreOverMap.ofTrack`, `TauCeti.MooreOverMap.ofTrackSymm`: the identity of `D`, as a map
  over `X` between two homotopic maps, in both directions.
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
def ofTrack {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) : MooreOverMap θ₀ θ₁ where
  toMap := .id D
  path := H.mooreTrack
  source_path := by simp
  target_path := by simp

@[simp]
theorem toMap_ofTrack {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) : (ofTrack H).toMap = .id D := (rfl)

@[simp]
theorem path_ofTrack {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) : (ofTrack H).path = H.mooreTrack := (rfl)

/-- The map over `X` from `θ₁` to `θ₀ : D → X` given by the identity of `D` and the reversed tracks
of a homotopy from `θ₀` to `θ₁`. -/
def ofTrackSymm {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) : MooreOverMap θ₁ θ₀ where
  toMap := .id D
  path := ⟨fun d ↦ (H.mooreTrack d).symm, by fun_prop⟩
  source_path := by simp
  target_path := by simp

@[simp]
theorem toMap_ofTrackSymm {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) :
    (ofTrackSymm H).toMap = .id D := (rfl)

@[simp]
theorem path_ofTrackSymm {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) (d : D) :
    (ofTrackSymm H).path d = (H.mooreTrack d).symm := (rfl)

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

/-- For the map over `X` given by a homotopy `H`, the induced map is the map along `H`. -/
@[simp]
theorem pathMap_ofHomotopy (φ : C(D, D')) (H : θ₀.Homotopy (θ₁.comp φ)) :
    (ofHomotopy φ H).pathMap b = MoorePathPullback.mapTrack H := by
  ext1 x
  ext1 <;> simp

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

/-- Following a family of paths and then the reversed paths is homotopic to the identity: the paths
turn around earlier and earlier. -/
private theorem homotopic_id_of_path_eq {f : MooreOverMap θ₀ θ₀} (hf : f.toMap = .id D)
    (τ : C(D, MoorePath X)) (hτ : ∀ d, f.path d = (τ d).trans (τ d).symm (by simp)) :
    f.Homotopic (.id θ₀) := by
  have hs (d) : (τ d).source = θ₀ d := by simpa [hτ] using f.source_path d
  let l : I × D → NNReal := fun z ↦ unitInterval.toNNReal (σ z.1) * (τ z.2).length
  have hl : Continuous l := by fun_prop
  refine ⟨⟨.snd, ⟨fun z ↦ ((τ z.2).truncate (l z)).trans ((τ z.2).truncate (l z)).symm (by simp),
    (τ.continuous.comp continuous_snd).moorePath_retrace hl⟩, by simp [hs], by simp [hs]⟩,
    fun d ↦ ⟨by simp [hf], ?_⟩, fun d ↦ ⟨by simp, ?_⟩⟩
  · simp [hτ, l]
  · simp [l, hs]

/-- Following the tracks of a homotopy and then the reversed tracks is homotopic to the
identity. -/
theorem homotopic_ofTrackSymm_comp_ofTrack {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) :
    ((ofTrackSymm H).comp (ofTrack H)).Homotopic (.id θ₀) :=
  homotopic_id_of_path_eq (by simp) H.mooreTrack (by simp)

/-- Following the reversed tracks of a homotopy and then the tracks is homotopic to the
identity. -/
theorem homotopic_ofTrack_comp_ofTrackSymm {θ₁ : C(D, X)} (H : θ₀.Homotopy θ₁) :
    ((ofTrack H).comp (ofTrackSymm H)).Homotopic (.id θ₁) :=
  homotopic_id_of_path_eq (by simp) (ofTrackSymm H).path (by simp)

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
