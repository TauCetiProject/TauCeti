/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Moore paths and the Moore loop space

A **Moore path** in `X` is a path of variable duration: a length `L ≥ 0` together with a
continuous map `γ : [0, ∞) → X` that is stopped at time `L`, so `γ t = γ L` for `t ≥ L`.
Concatenation adds the lengths and runs the second path after the first, with no
reparametrization.  It is therefore *strictly* associative, and the paths of length zero are
strict units.  This is what makes the Moore loops at a point `x` a monoid on the nose, rather than
a monoid up to homotopy as for loops parametrized by the unit interval.

Moore paths carry the topology of a subspace of `[0, ∞) × C([0, ∞), X)`, with the compact-open
topology on the second factor.  Since `[0, ∞)` is locally compact, a family of Moore paths is
continuous exactly when its lengths and its uncurried paths are (`MoorePath.continuous_iff`).
Concatenation is continuous in this topology (`Continuous.moorePath_trans`), so the Moore loops
at `x` form a topological monoid `MooreLoopSpace X x`, functorial in based maps.

A path does not determine its length: the constant path of any length has the same underlying
map.  So a Moore path is not a bundled function, and equality of Moore paths is checked on the
length and on the path (`MoorePath.ext`).

The Moore loop space need not be homeomorphic to Mathlib's loop space `Path x x` of loops
parametrized by the unit interval: when `X` is a point, the Moore loops at it form a copy of
`[0, ∞)` (`MooreLoopSpace.lengthHomeomorph`).

## Main definitions

* `TauCeti.MoorePath X`: Moore paths in `X`, with `length`, `source` and `target`.
* `TauCeti.MoorePath.refl x`: the constant path at `x` of length zero, and
  `TauCeti.MoorePath.constOfLength x L`: the constant path at `x` of length `L`.
* `ContinuousMap.toMoorePath`: a continuous trajectory stopped at a prescribed length.
* `TauCeti.MoorePath.trans`: concatenation of two Moore paths with matching endpoints.
* `TauCeti.MoorePath.symm`: the reversal of a Moore path.
* `TauCeti.MoorePath.rescale γ ℓ`: the Moore path `γ` reparametrized to the length `ℓ`.
* `TauCeti.MoorePath.map`: the image of a Moore path under a continuous map.
* `TauCeti.MoorePath.extend`: a Moore path as a function on `ℝ`, constant before time `0`.
* `TauCeti.MoorePath.pathsBetween A B`: the Moore paths from `A` to `B`, the path space
  `P_{A→B} X`.
* `TauCeti.MoorePath.pathsBetweenSymm A B`: reversal of paths `P_{A→B} X → P_{B→A} X`.
* `TauCeti.MoorePath.sourceFrom A`: the source map on the paths `P_{A→X} X` starting in `A`.
* `TauCeti.MooreLoopSpace X x`: the Moore loops at `x`, a monoid under concatenation with unit
  the constant loop of length zero.
* `TauCeti.MooreLoopSpace.map`: the continuous monoid homomorphism induced by a based map.
* `TauCeti.MooreLoopSpace.symm`: the reversal of a Moore loop, which reverses products.
* `TauCeti.MooreLoopSpace.symmHom`: the reversal of Moore loops as a continuous anti-homomorphism
  `MooreLoopSpace X x →ₜ* (MooreLoopSpace X x)ᵐᵒᵖ`.
* `TauCeti.MooreLoopSpace.lengthHom`: the length, a continuous monoid homomorphism to `[0, ∞)`,
  with the constant loops `TauCeti.MooreLoopSpace.constOfLengthHom` as a section.

## Main results

* `TauCeti.MoorePath.trans_assoc`, `TauCeti.MoorePath.refl_trans`,
  `TauCeti.MoorePath.trans_refl`: concatenation is strictly associative and strictly unital.
* `TauCeti.MoorePath.symm_symm`, `TauCeti.MoorePath.symm_trans`: reversal is an involution that
  reverses concatenations.
* `TauCeti.MoorePath.continuous_iff`: the characterization of continuous families of Moore paths.
* `TauCeti.MoorePath.joinedIn_source_apply`: the points of a Moore path in a set `F` are joined to
  its source in `F`.
* `Continuous.moorePath_trans`: concatenation is continuous.
* `TauCeti.MoorePath.isClosed_pathsBetween`: the paths between closed subsets form a closed
  subspace.
* `TauCeti.MooreLoopSpace.instContinuousMul`: the Moore loop space is a topological monoid; it
  is left cancellative, and Hausdorff when `X` is.
* `TauCeti.MooreLoopSpace.lengthHomeomorph`: the Moore loop space of a point is `[0, ∞)`.

## References

* J. C. Moore, *Le théorème de Freudenthal, la suite exacte de James et l'invariant de Hopf
  généralisé*, Séminaire Henri Cartan 7 (1954–1955), exposé 22.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter III.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public noncomputable section

open scoped NNReal

namespace TauCeti

/-- A **Moore path** in `X`: a continuous map `[0, ∞) → X` together with a length `L ≥ 0`, such
that the path is stopped from time `L` on. -/
structure MoorePath (X : Type*) [TopologicalSpace X] extends C(ℝ≥0, X) where
  /-- The length, or duration, of the Moore path. -/
  length : ℝ≥0
  /-- The path is stopped from time `length` on. -/
  apply_of_length_le' : ∀ t, length ≤ t → toFun t = toFun length

namespace MoorePath

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

instance : CoeFun (MoorePath X) fun _ ↦ ℝ≥0 → X :=
  ⟨fun γ ↦ γ.toContinuousMap⟩

@[ext]
theorem ext {γ₁ γ₂ : MoorePath X} (hL : γ₁.length = γ₂.length) (h : ∀ t, γ₁ t = γ₂ t) :
    γ₁ = γ₂ := by
  obtain ⟨f₁, L₁, h₁⟩ := γ₁
  obtain ⟨f₂, L₂, h₂⟩ := γ₂
  obtain rfl : f₁ = f₂ := ContinuousMap.ext h
  obtain rfl : L₁ = L₂ := hL
  rfl

@[fun_prop]
protected theorem continuous (γ : MoorePath X) : Continuous γ :=
  γ.toContinuousMap.continuous

/-- The starting point of a Moore path. -/
def source (γ : MoorePath X) : X :=
  γ 0

/-- The end point of a Moore path: its value at time `length`. -/
def target (γ : MoorePath X) : X :=
  γ γ.length

theorem source_def (γ : MoorePath X) : γ.source = γ 0 :=
  (rfl)

theorem target_def (γ : MoorePath X) : γ.target = γ γ.length :=
  (rfl)

/-- A Moore path is stopped at its target from time `length` on. -/
theorem apply_of_length_le (γ : MoorePath X) {t : ℝ≥0} (ht : γ.length ≤ t) : γ t = γ.target :=
  γ.apply_of_length_le' t ht

/-- A Moore path only depends on times up to its length. -/
theorem apply_min_length (γ : MoorePath X) (t : ℝ≥0) : γ (min t γ.length) = γ t := by
  rcases le_total t γ.length with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, γ.apply_of_length_le ht, target_def]

/-! ### The topology of Moore paths -/

/-- Moore paths carry the topology induced by the length and the path, as a subspace of
`[0, ∞) × C([0, ∞), X)` with the compact-open topology on the second factor. -/
instance : TopologicalSpace (MoorePath X) :=
  TopologicalSpace.induced (fun γ ↦ (γ.length, γ.toContinuousMap)) inferInstance

theorem isEmbedding_length_toContinuousMap :
    Topology.IsEmbedding fun γ : MoorePath X ↦ (γ.length, γ.toContinuousMap) where
  eq_induced := rfl
  injective _ _ h := ext (Prod.ext_iff.1 h).1 fun t ↦ congr($((Prod.ext_iff.1 h).2) t)

/-- The Moore paths in a Hausdorff space form a Hausdorff space. -/
instance [T2Space X] : T2Space (MoorePath X) :=
  isEmbedding_length_toContinuousMap.t2Space

@[fun_prop]
theorem continuous_length : Continuous (length : MoorePath X → ℝ≥0) :=
  continuous_fst.comp isEmbedding_length_toContinuousMap.continuous

@[fun_prop]
theorem continuous_toContinuousMap :
    Continuous (toContinuousMap : MoorePath X → C(ℝ≥0, X)) :=
  continuous_snd.comp isEmbedding_length_toContinuousMap.continuous

/-- Evaluation of Moore paths is jointly continuous in the path and the time. -/
theorem continuous_eval : Continuous fun p : MoorePath X × ℝ≥0 ↦ p.1 p.2 :=
  ContinuousEval.continuous_eval.comp (continuous_toContinuousMap.prodMap continuous_id)

/-- Evaluation of a continuous family of Moore paths at continuously varying times is
continuous. -/
@[fun_prop]
protected theorem _root_.Continuous.moorePath_eval {f : Y → MoorePath X} {g : Y → ℝ≥0}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y ↦ f y (g y) :=
  continuous_eval.comp (hf.prodMk hg)

/-- A family of Moore paths is continuous exactly when its lengths and its uncurried paths are
continuous. -/
theorem continuous_iff {f : Y → MoorePath X} :
    Continuous f ↔ Continuous (fun y ↦ (f y).length) ∧ Continuous fun p : Y × ℝ≥0 ↦ f p.1 p.2 := by
  refine ⟨fun hf ↦ ⟨continuous_length.comp hf, continuous_eval.comp (hf.prodMap continuous_id)⟩,
    fun ⟨hL, hf⟩ ↦ ?_⟩
  rw [isEmbedding_length_toContinuousMap.continuous_iff]
  exact hL.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ hf)

@[fun_prop]
theorem continuous_source : Continuous (source : MoorePath X → X) :=
  continuous_eval.comp (continuous_id.prodMk continuous_const)

@[fun_prop]
theorem continuous_target : Continuous (target : MoorePath X → X) :=
  continuous_eval.comp (continuous_id.prodMk continuous_length)

/-! ### Stopping continuous trajectories -/

/-- Stop a continuous trajectory at time `L`, retaining `L` as its length even if the
trajectory has already become constant. -/
def _root_.ContinuousMap.toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) : MoorePath X where
  toFun t := f (min t L)
  continuous_toFun := by fun_prop
  length := L
  apply_of_length_le' t ht := by simp [min_eq_right ht]

@[simp]
theorem _root_.ContinuousMap.toMoorePath_apply (f : C(ℝ≥0, X)) (L t : ℝ≥0) :
    f.toMoorePath L t = f (min t L) := (rfl)

@[simp]
theorem _root_.ContinuousMap.length_toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) :
    (f.toMoorePath L).length = L := (rfl)

@[simp]
theorem _root_.ContinuousMap.source_toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) :
    (f.toMoorePath L).source = f 0 := by
  simp [MoorePath.source_def]

@[simp]
theorem _root_.ContinuousMap.target_toMoorePath (f : C(ℝ≥0, X)) (L : ℝ≥0) :
    (f.toMoorePath L).target = f L := by
  simp [MoorePath.target_def]

/-- Stopping is jointly continuous in the trajectory and the stopping time. -/
@[fun_prop]
theorem _root_.Continuous.continuousMap_toMoorePath
    {f : Y → C(ℝ≥0, X)} {L : Y → ℝ≥0} (hf : Continuous f) (hL : Continuous L) :
    Continuous fun y ↦ (f y).toMoorePath (L y) := by
  rw [MoorePath.continuous_iff]
  simp only [ContinuousMap.length_toMoorePath, ContinuousMap.toMoorePath_apply]
  exact ⟨hL, by fun_prop⟩

@[simp]
theorem toMoorePath_toContinuousMap (γ : MoorePath X) :
    γ.toContinuousMap.toMoorePath γ.length = γ :=
  ext (by simp) fun t ↦ (ContinuousMap.toMoorePath_apply ..).trans (γ.apply_min_length t)

/-- For a Hausdorff target, the length and the constantly extended path give a closed
embedding into the product with the compact-open function space. -/
theorem isClosedEmbedding_length_toContinuousMap [T2Space X] :
    Topology.IsClosedEmbedding fun γ : MoorePath X ↦ (γ.length, γ.toContinuousMap) :=
  Function.LeftInverse.isClosedEmbedding
    (f := fun p : ℝ≥0 × C(ℝ≥0, X) ↦ p.2.toMoorePath p.1)
    toMoorePath_toContinuousMap (by fun_prop) isEmbedding_length_toContinuousMap.continuous

/-- A stopped path has compact range even though its domain is unbounded. -/
theorem isCompact_range (γ : MoorePath X) : IsCompact (Set.range γ) := by
  have h : Set.range γ = γ '' Set.Icc 0 γ.length := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨zero_le, min_le_right t γ.length⟩, γ.apply_min_length t⟩
  rw [h]
  exact isCompact_Icc.image γ.continuous

/-! ### Points joined along a Moore path -/

/-- If a Moore path stays in `F`, its points are joined to its source in `F`. -/
theorem joinedIn_source_apply {F : Set X} (γ : MoorePath X) (h : ∀ t, γ t ∈ F) (t : ℝ≥0) :
    JoinedIn F γ.source (γ t) := by
  refine ⟨{ toFun := fun s ↦ γ (unitInterval.toNNReal s * t)
            continuous_toFun := γ.continuous.comp
              (unitInterval.toNNReal_continuous.mul continuous_const)
            source' := by simp [source_def]
            target' := by simp }, fun s ↦ h _⟩

/-! ### Moore paths on `ℝ` -/

/-- A Moore path as a function on `ℝ`: `t ↦ γ t` for `t ≥ 0`, constant at the source for `t ≤ 0`.
-/
def extend (γ : MoorePath X) : C(ℝ, X) :=
  γ.toContinuousMap.comp ContinuousMap.realToNNReal

@[simp]
theorem extend_apply (γ : MoorePath X) (t : ℝ) : γ.extend t = γ t.toNNReal :=
  (rfl)

theorem extend_coe (γ : MoorePath X) (t : ℝ≥0) : γ.extend t = γ t := by
  rw [extend_apply, Real.toNNReal_coe]

/-- A Moore path read on `ℝ` is at its source at non-positive times. -/
theorem extend_of_nonpos (γ : MoorePath X) {t : ℝ} (ht : t ≤ 0) : γ.extend t = γ.source := by
  rw [extend_apply, Real.toNNReal_of_nonpos ht, source_def]

/-- A Moore path read on `ℝ` is at its target from time `length` on. -/
theorem extend_of_length_le (γ : MoorePath X) {t : ℝ} (ht : (γ.length : ℝ) ≤ t) :
    γ.extend t = γ.target := by
  rw [extend_apply, γ.apply_of_length_le (by simpa using Real.toNNReal_le_toNNReal ht)]

/-! ### Constant paths -/

/-- The constant Moore path at `x`, of length zero. -/
def refl (x : X) : MoorePath X where
  toContinuousMap := .const ℝ≥0 x
  length := 0
  apply_of_length_le' _ _ := rfl

@[simp]
theorem refl_apply (x : X) (t : ℝ≥0) : refl x t = x :=
  (rfl)

@[simp]
theorem length_refl (x : X) : (refl x).length = 0 :=
  (rfl)

@[simp]
theorem source_refl (x : X) : (refl x).source = x :=
  (rfl)

@[simp]
theorem target_refl (x : X) : (refl x).target = x :=
  (rfl)

/-- A Moore path of length zero is the constant path at its source. -/
theorem eq_refl_of_length_eq_zero {γ : MoorePath X} (h : γ.length = 0) : γ = refl γ.source := by
  refine ext h fun t ↦ ?_
  rw [γ.apply_of_length_le (h.trans_le zero_le), target_def, h, refl_apply, source_def]

@[fun_prop]
theorem continuous_refl : Continuous (refl : X → MoorePath X) :=
  continuous_iff.2 ⟨continuous_const, continuous_fst⟩

/-- The constant Moore path at `x` of length `L`. -/
def constOfLength (x : X) (L : ℝ≥0) : MoorePath X where
  toContinuousMap := .const ℝ≥0 x
  length := L
  apply_of_length_le' _ _ := rfl

@[simp]
theorem constOfLength_apply (x : X) (L t : ℝ≥0) : constOfLength x L t = x :=
  (rfl)

@[simp]
theorem length_constOfLength (x : X) (L : ℝ≥0) : (constOfLength x L).length = L :=
  (rfl)

@[simp]
theorem source_constOfLength (x : X) (L : ℝ≥0) : (constOfLength x L).source = x :=
  (rfl)

@[simp]
theorem target_constOfLength (x : X) (L : ℝ≥0) : (constOfLength x L).target = x :=
  (rfl)

@[simp]
theorem constOfLength_zero (x : X) : constOfLength x 0 = refl x :=
  (rfl)

/-- The constant paths form a continuous family in the point and the length. -/
@[fun_prop]
protected theorem _root_.Continuous.moorePath_constOfLength {f : Y → X} {g : Y → ℝ≥0}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y ↦ constOfLength (f y) (g y) :=
  continuous_iff.2 ⟨hg, hf.comp continuous_fst⟩

/-! ### Concatenation -/

/-- The path underlying a concatenation: `γ` up to time `γ.length`, then `δ` shifted by
`γ.length`. -/
private def transFun (γ δ : MoorePath X) (t : ℝ≥0) : X :=
  if t ≤ γ.length then γ t else δ (t - γ.length)

/-- Two Moore paths with `γ.target = δ.source` agree where a concatenation joins them. -/
private theorem apply_length_eq_apply_tsub_self {γ δ : MoorePath X} (h : γ.target = δ.source) :
    γ γ.length = δ (γ.length - γ.length) := by
  rw [tsub_self, ← target_def, h, source_def]

private theorem transFun_of_length_le {γ δ : MoorePath X} (h : γ.target = δ.source) {t : ℝ≥0}
    (ht : γ.length ≤ t) : transFun γ δ t = δ (t - γ.length) := by
  rw [transFun]
  split_ifs with ht'
  · rw [le_antisymm ht' ht]
    exact apply_length_eq_apply_tsub_self h
  · rfl

/-- The **concatenation** of two Moore paths with `γ.target = δ.source`: the lengths add, and the
path runs through `γ` and then through `δ`, with no reparametrization. -/
def trans (γ δ : MoorePath X) (h : γ.target = δ.source) : MoorePath X where
  toFun := transFun γ δ
  continuous_toFun := by
    refine Continuous.if_le γ.continuous (δ.continuous.comp (continuous_id.sub continuous_const))
      continuous_id continuous_const fun t ht ↦ ?_
    rw [ht]
    exact apply_length_eq_apply_tsub_self h
  length := γ.length + δ.length
  apply_of_length_le' t ht := by
    have hγ : γ.length ≤ γ.length + δ.length := le_self_add
    rw [transFun_of_length_le h (hγ.trans ht), transFun_of_length_le h hγ, add_tsub_cancel_left,
      δ.apply_of_length_le (le_tsub_of_add_le_left ht), target_def]

theorem trans_apply (γ δ : MoorePath X) (h : γ.target = δ.source) (t : ℝ≥0) :
    γ.trans δ h t = if t ≤ γ.length then γ t else δ (t - γ.length) :=
  (rfl)

@[simp]
theorem length_trans (γ δ : MoorePath X) (h : γ.target = δ.source) :
    (γ.trans δ h).length = γ.length + δ.length :=
  (rfl)

theorem trans_apply_of_le (γ δ : MoorePath X) (h : γ.target = δ.source) {t : ℝ≥0}
    (ht : t ≤ γ.length) : γ.trans δ h t = γ t := by
  rw [trans_apply, ite_eq_left ht]

theorem trans_apply_of_length_le (γ δ : MoorePath X) (h : γ.target = δ.source) {t : ℝ≥0}
    (ht : γ.length ≤ t) : γ.trans δ h t = δ (t - γ.length) :=
  transFun_of_length_le h ht

@[simp]
theorem trans_apply_length_add (γ δ : MoorePath X) (h : γ.target = δ.source) (t : ℝ≥0) :
    γ.trans δ h (γ.length + t) = δ t := by
  rw [trans_apply_of_length_le _ _ _ le_self_add, add_tsub_cancel_left]

@[simp]
theorem source_trans (γ δ : MoorePath X) (h : γ.target = δ.source) :
    (γ.trans δ h).source = γ.source := by
  rw [source_def, trans_apply_of_le _ _ _ zero_le, source_def]

@[simp]
theorem target_trans (γ δ : MoorePath X) (h : γ.target = δ.source) :
    (γ.trans δ h).target = δ.target := by
  rw [target_def, length_trans, trans_apply_length_add, target_def]

/-- Concatenation of Moore paths is strictly associative. -/
theorem trans_assoc (γ δ ε : MoorePath X) (h₁ : γ.target = δ.source) (h₂ : δ.target = ε.source) :
    (γ.trans δ h₁).trans ε (by rwa [target_trans]) =
      γ.trans (δ.trans ε h₂) (by rwa [source_trans]) := by
  refine ext (add_assoc _ _ _) fun t ↦ ?_
  rcases le_total t γ.length with ht | ht
  · rw [trans_apply_of_le _ _ _ (ht.trans le_self_add), trans_apply_of_le _ _ _ ht,
      trans_apply_of_le _ _ _ ht]
  obtain ⟨s, rfl⟩ := exists_add_of_le ht
  rw [trans_apply_length_add]
  rcases le_total s δ.length with hs | hs
  · rw [trans_apply_of_le _ _ _ (by simpa using hs), trans_apply_length_add,
      trans_apply_of_le _ _ _ hs]
  · obtain ⟨u, rfl⟩ := exists_add_of_le hs
    rw [← add_assoc, ← length_trans γ δ h₁, trans_apply_length_add, trans_apply_length_add]

/-- The constant path of length zero is a strict left unit for concatenation. -/
@[simp]
theorem refl_trans {x : X} (γ : MoorePath X) (h : (refl x).target = γ.source) :
    (refl x).trans γ h = γ := by
  refine ext (zero_add _) fun t ↦ ?_
  simpa using trans_apply_length_add (refl x) γ h t

/-- The constant path of length zero is a strict right unit for concatenation. -/
@[simp]
theorem trans_refl {y : X} (γ : MoorePath X) (h : γ.target = (refl y).source) :
    γ.trans (refl y) h = γ := by
  refine ext (add_zero _) fun t ↦ ?_
  rcases le_total t γ.length with ht | ht
  · exact trans_apply_of_le _ _ _ ht
  · rw [trans_apply_of_length_le _ _ _ ht, refl_apply, γ.apply_of_length_le ht, h, source_refl]

/-- Constant paths at a point concatenate by adding their lengths. -/
@[simp]
theorem constOfLength_trans_constOfLength (x : X) (L L' : ℝ≥0) :
    (constOfLength x L).trans (constOfLength x L') (by simp) = constOfLength x (L + L') := by
  refine ext rfl fun t ↦ ?_
  rw [trans_apply]
  split_ifs <;> rfl

/-- Appending a constant path at the target changes only the length. -/
theorem trans_constOfLength_target_apply (γ : MoorePath X) (s t : ℝ≥0) :
    γ.trans (constOfLength γ.target s) (source_constOfLength _ _).symm t = γ t := by
  rcases le_total t γ.length with ht | ht
  · exact trans_apply_of_le _ _ _ ht
  · rw [trans_apply_of_length_le _ _ _ ht, constOfLength_apply, γ.apply_of_length_le ht]

/-! ### Reversal -/

/-- The **reversal** of a Moore path: the same length, run backwards, `t ↦ γ (γ.length - t)`. -/
def symm (γ : MoorePath X) : MoorePath X where
  toFun t := γ (γ.length - t)
  continuous_toFun := γ.continuous.comp (continuous_const.sub continuous_id)
  length := γ.length
  apply_of_length_le' t ht := by rw [tsub_eq_zero_of_le ht, tsub_self]

@[simp]
theorem symm_apply (γ : MoorePath X) (t : ℝ≥0) : γ.symm t = γ (γ.length - t) :=
  (rfl)

@[simp]
theorem length_symm (γ : MoorePath X) : γ.symm.length = γ.length :=
  (rfl)

@[simp]
theorem source_symm (γ : MoorePath X) : γ.symm.source = γ.target := by
  rw [source_def, symm_apply, tsub_zero, target_def]

@[simp]
theorem target_symm (γ : MoorePath X) : γ.symm.target = γ.source := by
  rw [target_def, length_symm, symm_apply, tsub_self, source_def]

@[simp]
theorem symm_symm (γ : MoorePath X) : γ.symm.symm = γ :=
  ext rfl fun t ↦ by
    rw [symm_apply, symm_apply, length_symm, tsub_tsub_eq_min, min_comm, apply_min_length]

@[simp]
theorem symm_refl (x : X) : (refl x).symm = refl x :=
  ext rfl fun _ ↦ rfl

@[simp]
theorem symm_constOfLength (x : X) (L : ℝ≥0) : (constOfLength x L).symm = constOfLength x L :=
  ext rfl fun _ ↦ rfl

/-- Reversal exchanges the order of a concatenation. -/
@[simp]
theorem symm_trans (γ δ : MoorePath X) (h : γ.target = δ.source) :
    (γ.trans δ h).symm = δ.symm.trans γ.symm (by rw [target_symm, source_symm, h]) := by
  refine ext (add_comm _ _) fun t ↦ ?_
  rw [symm_apply, length_trans]
  rcases le_total t δ.length with ht | ht
  · have ht' : t ≤ δ.symm.length := by rwa [length_symm]
    rw [trans_apply_of_le _ _ _ ht', symm_apply, add_tsub_assoc_of_le ht, trans_apply_length_add]
  · obtain ⟨s, rfl⟩ := exists_add_of_le ht
    have ht' : δ.symm.length ≤ δ.length + s := by rwa [length_symm]
    rw [trans_apply_of_length_le _ _ _ ht', symm_apply, length_symm, add_tsub_cancel_left,
      add_comm γ.length, add_tsub_add_eq_tsub_left]
    exact trans_apply_of_le _ _ _ tsub_le_self

/-- Reversing a continuous family of Moore paths is continuous. -/
@[fun_prop]
theorem _root_.Continuous.moorePath_symm {f : Y → MoorePath X} (hf : Continuous f) :
    Continuous fun y ↦ (f y).symm := by
  refine continuous_iff.2 ⟨by simp only [length_symm]; fun_prop, ?_⟩
  simp only [symm_apply]
  fun_prop

/-! ### Reparametrization to a given length -/

/-- The Moore path `γ` reparametrized to the length `ℓ`: the path `t ↦ γ (γ.length * t / ℓ)`.
For `ℓ = 0` it is the constant path of length zero at the source. -/
def rescale (γ : MoorePath X) (ℓ : ℝ≥0) : MoorePath X where
  toFun t := γ (γ.length * t / ℓ)
  continuous_toFun := γ.continuous.comp ((continuous_const.mul continuous_id).div_const _)
  length := ℓ
  apply_of_length_le' t ht := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · rw [div_zero, div_zero]
    · rw [mul_div_cancel_right₀ _ hℓ, γ.apply_of_length_le ((le_div_iff₀ (pos_iff_ne_zero.2 hℓ)).2
        (mul_le_mul le_rfl ht zero_le zero_le)), target_def]

@[simp]
theorem rescale_apply (γ : MoorePath X) (ℓ t : ℝ≥0) : γ.rescale ℓ t = γ (γ.length * t / ℓ) :=
  (rfl)

@[simp]
theorem length_rescale (γ : MoorePath X) (ℓ : ℝ≥0) : (γ.rescale ℓ).length = ℓ :=
  (rfl)

@[simp]
theorem source_rescale (γ : MoorePath X) (ℓ : ℝ≥0) : (γ.rescale ℓ).source = γ.source := by
  rw [source_def, rescale_apply, mul_zero, zero_div, source_def]

@[simp]
theorem target_rescale (γ : MoorePath X) {ℓ : ℝ≥0} (hℓ : ℓ ≠ 0) :
    (γ.rescale ℓ).target = γ.target := by
  rw [target_def, length_rescale, rescale_apply, mul_div_cancel_right₀ _ hℓ, target_def]

/-- Reparametrizing a Moore path to its own length changes nothing. -/
@[simp]
theorem rescale_length (γ : MoorePath X) : γ.rescale γ.length = γ := by
  refine ext rfl fun t ↦ ?_
  rw [rescale_apply]
  rcases eq_or_ne γ.length 0 with h | h
  · rw [h, zero_mul, zero_div, γ.apply_of_length_le h.le,
      γ.apply_of_length_le (h.trans_le (zero_le : (0 : ℝ≥0) ≤ t))]
  · rw [mul_div_cancel_left₀ _ h]

/-- Rescaling twice is rescaling once to the final length, if the intermediate length is
nonzero. -/
@[simp]
theorem rescale_rescale (γ : MoorePath X) {ℓ : ℝ≥0} (hℓ : ℓ ≠ 0) (ℓ' : ℝ≥0) :
    (γ.rescale ℓ).rescale ℓ' = γ.rescale ℓ' :=
  ext rfl fun t ↦ by
    simp only [rescale_apply, length_rescale]
    congr 1
    field_simp

@[simp]
theorem rescale_zero (γ : MoorePath X) : γ.rescale 0 = refl γ.source :=
  ext (by rw [length_rescale, length_refl]) fun t ↦ by
    rw [rescale_apply, div_zero, refl_apply, source_def]

/-- Rescaling is continuous in the path and in the length, also where the length vanishes,
provided the paths rescaled to length zero are constant. -/
theorem _root_.Continuous.moorePath_rescale_of_forall_eq_source {f : Y → MoorePath X}
    {g : Y → ℝ≥0} (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ y, g y = 0 → ∀ t, f y t = (f y).source) :
    Continuous fun y ↦ (f y).rescale (g y) := by
  refine continuous_iff.2 ⟨hg, continuous_iff_continuousAt.2 fun p ↦ ?_⟩
  simp only [rescale_apply]
  rcases eq_or_ne (g p.1) 0 with hp | hp
  · -- Near a constant path, the nearby paths stay close to the constant on a compact time
    -- interval longer than all their lengths, so all their values are close to it.
    refine (nhds_basis_opens _).tendsto_right_iff.2 fun V ⟨hxV, hV⟩ ↦ ?_
    have hx : (f p.1).source ∈ V := h0 p.1 hp _ ▸ hxV
    have hlen : ∀ᶠ y in nhds p.1, (f y).length < (f p.1).length + 1 :=
      (continuous_length.comp hf).continuousAt.eventually_lt continuousAt_const (lt_add_one _)
    have hmaps : ∀ᶠ y in nhds p.1, Set.MapsTo (f y).toContinuousMap
        (Set.Icc 0 ((f p.1).length + 1)) V :=
      (continuous_toContinuousMap.comp hf).continuousAt.eventually
        (ContinuousMap.eventually_mapsTo isCompact_Icc hV fun t _ ↦ (h0 p.1 hp t).symm ▸ hx)
    filter_upwards [continuous_fst.continuousAt.eventually (hlen.and hmaps)] with q ⟨hq, hqV⟩
    rw [← apply_min_length]
    exact hqV ⟨zero_le, (min_le_right _ _).trans hq.le⟩
  · exact continuous_eval.continuousAt.comp (f := fun q : Y × ℝ≥0 ↦
      (f q.1, (f q.1).length * q.2 / g q.1))
      ((hf.comp continuous_fst).continuousAt.prodMk
        (((continuous_length.comp (hf.comp continuous_fst)).mul continuous_snd).continuousAt.div
          (hg.comp continuous_fst).continuousAt hp))

/-- Rescaling is continuous in the path and in the length, for nonzero lengths. -/
@[fun_prop]
theorem _root_.Continuous.moorePath_rescale {f : Y → MoorePath X} {g : Y → ℝ≥0}
    (hf : Continuous f) (hg : Continuous g) (h0 : ∀ y, g y ≠ 0) :
    Continuous fun y ↦ (f y).rescale (g y) :=
  hf.moorePath_rescale_of_forall_eq_source hg fun y hy ↦ absurd hy (h0 y)

end MoorePath

/-- Concatenation of Moore paths is continuous. -/
@[fun_prop]
theorem _root_.Continuous.moorePath_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : Y → MoorePath X} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y, (f y).target = (g y).source) : Continuous fun y ↦ (f y).trans (g y) (h y) := by
  refine MoorePath.continuous_iff.2 ⟨by simp only [MoorePath.length_trans]; fun_prop, ?_⟩
  simp only [MoorePath.trans_apply]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_snd (by fun_prop) fun p hp ↦ ?_
  rw [hp]
  exact MoorePath.apply_length_eq_apply_tsub_self (h p.1)

namespace MoorePath

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### Images under continuous maps -/

/-- The image of a Moore path under a continuous map, of the same length. -/
def map (f : C(X, Y)) (γ : MoorePath X) : MoorePath Y where
  toContinuousMap := f.comp γ.toContinuousMap
  length := γ.length
  apply_of_length_le' t ht := congr_arg f (γ.apply_of_length_le' t ht)

@[simp]
theorem map_apply (f : C(X, Y)) (γ : MoorePath X) (t : ℝ≥0) : γ.map f t = f (γ t) :=
  (rfl)

@[simp]
theorem length_map (f : C(X, Y)) (γ : MoorePath X) : (γ.map f).length = γ.length :=
  (rfl)

@[simp]
theorem source_map (f : C(X, Y)) (γ : MoorePath X) : (γ.map f).source = f γ.source :=
  (rfl)

@[simp]
theorem target_map (f : C(X, Y)) (γ : MoorePath X) : (γ.map f).target = f γ.target :=
  (rfl)

@[simp]
theorem map_refl (f : C(X, Y)) (x : X) : (refl x).map f = refl (f x) :=
  (rfl)

@[simp]
theorem map_trans (f : C(X, Y)) (γ δ : MoorePath X) (h : γ.target = δ.source) :
    (γ.trans δ h).map f = (γ.map f).trans (δ.map f) (by simp [h]) := by
  refine ext rfl fun t ↦ ?_
  simp only [map_apply, trans_apply, length_map]
  split_ifs <;> rfl

@[simp]
theorem map_id (γ : MoorePath X) : γ.map (.id X) = γ :=
  (rfl)

@[simp]
theorem map_map (g : C(Y, Z)) (f : C(X, Y)) (γ : MoorePath X) :
    (γ.map f).map g = γ.map (g.comp f) :=
  (rfl)

/-- The image of a Moore path under a constant map is the constant path of the same length. -/
@[simp]
theorem map_const (y : Y) (γ : MoorePath X) :
    γ.map (.const X y) = constOfLength y γ.length :=
  (rfl)

/-- The image of a reversed path is the reversed image. -/
@[simp]
theorem map_symm (f : C(X, Y)) (γ : MoorePath X) : γ.symm.map f = (γ.map f).symm :=
  (rfl)

/-- The image of a rescaled path is the rescaled image. -/
@[simp]
theorem map_rescale (f : C(X, Y)) (γ : MoorePath X) (ℓ : ℝ≥0) :
    (γ.rescale ℓ).map f = (γ.map f).rescale ℓ :=
  (rfl)

@[fun_prop]
theorem continuous_map (f : C(X, Y)) : Continuous (map f : MoorePath X → MoorePath Y) :=
  continuous_iff.2 ⟨continuous_length, f.continuous.comp continuous_eval⟩

/-- **Images of Moore paths under a continuous family of maps** depend continuously on the
parameter and the path: if `(t, x) ↦ φ t x` is continuous, so is `(t, γ) ↦ φ t ∘ γ`. -/
theorem continuous_map_of_continuous_uncurry {T : Type*} [TopologicalSpace T]
    {φ : T → C(X, Y)} (hφ : Continuous fun p : T × X ↦ φ p.1 p.2) :
    Continuous fun p : T × MoorePath X ↦ p.2.map (φ p.1) :=
  continuous_iff.2
    ⟨(continuous_length.comp continuous_snd).congr fun p ↦ by simp,
      (hφ.comp <| (continuous_fst.comp continuous_fst).prodMk <|
        (continuous_snd.comp continuous_fst).moorePath_eval continuous_snd).congr fun p ↦ by simp⟩

/-! ### Paths between subsets -/

/-- The Moore paths starting in `A` and ending in `B`: the path space `P_{A→B} X`. -/
def pathsBetween (A B : Set X) : Set (MoorePath X) :=
  {γ | γ.source ∈ A ∧ γ.target ∈ B}

@[simp]
theorem mem_pathsBetween {A B : Set X} {γ : MoorePath X} :
    γ ∈ pathsBetween A B ↔ γ.source ∈ A ∧ γ.target ∈ B :=
  Iff.rfl

/-- Endpoint evaluation on the Moore path space, taking values in `A × B`. -/
def endpointsBetween (A B : Set X) : C(pathsBetween A B, A × B) where
  toFun γ := (⟨γ.val.source, (mem_pathsBetween.mp γ.property).1⟩,
    ⟨γ.val.target, (mem_pathsBetween.mp γ.property).2⟩)
  continuous_toFun := by fun_prop

-- Keep endpoint evaluation bundled under `simp` so endpoint-preserving comparison lemmas fire.
theorem endpointsBetween_apply (A B : Set X) (γ : pathsBetween A B) :
    endpointsBetween A B γ =
      (⟨γ.val.source, (mem_pathsBetween.mp γ.property).1⟩,
        ⟨γ.val.target, (mem_pathsBetween.mp γ.property).2⟩) :=
  (rfl)

/-- The paths between two closed subsets form a closed subspace of the Moore paths. -/
theorem isClosed_pathsBetween {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (pathsBetween A B) :=
  (hA.preimage continuous_source).inter (hB.preimage continuous_target)

theorem refl_mem_pathsBetween {A B : Set X} {x : X} (hA : x ∈ A) (hB : x ∈ B) :
    refl x ∈ pathsBetween A B :=
  ⟨hA, hB⟩

/-- The constant Moore paths of duration zero, parametrized by `A ∩ B`. -/
def constantBetween (A B : Set X) : C(↥(A ∩ B), pathsBetween A B) where
  toFun x := ⟨refl x.val, refl_mem_pathsBetween x.property.1 x.property.2⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_constantBetween (A B : Set X) (x : ↥(A ∩ B)) :
    (constantBetween A B x : MoorePath X) = refl x.val :=
  (rfl)

/-- The source of a Moore path starting in `A`, as a point of `A ∩ univ`. -/
def sourceFrom (A : Set X) : C(pathsBetween A Set.univ, ↥(A ∩ Set.univ)) where
  toFun γ := ⟨γ.val.source, (mem_pathsBetween.1 γ.property).1, trivial⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_sourceFrom (A : Set X) (γ : pathsBetween A Set.univ) :
    (sourceFrom A γ : X) = γ.val.source :=
  (rfl)

theorem trans_mem_pathsBetween {A B : Set X} {γ δ : MoorePath X} (hγ : γ.source ∈ A)
    (hδ : δ.target ∈ B) (h : γ.target = δ.source) : γ.trans δ h ∈ pathsBetween A B :=
  ⟨by rwa [source_trans], by rwa [target_trans]⟩

theorem symm_mem_pathsBetween {A B : Set X} {γ : MoorePath X} :
    γ.symm ∈ pathsBetween B A ↔ γ ∈ pathsBetween A B := by
  rw [mem_pathsBetween, mem_pathsBetween, source_symm, target_symm, and_comm]

/-- Reversal of Moore paths, as a map `P_{A→B} X → P_{B→A} X`. -/
def pathsBetweenSymm (A B : Set X) : C(pathsBetween A B, pathsBetween B A) where
  toFun γ := ⟨γ.val.symm, symm_mem_pathsBetween.2 γ.property⟩
  continuous_toFun := continuous_subtypeVal.moorePath_symm.subtype_mk _

@[simp]
theorem coe_pathsBetweenSymm (A B : Set X) (γ : pathsBetween A B) :
    (pathsBetweenSymm A B γ : MoorePath X) = γ.val.symm :=
  (rfl)

/-- Reversing a path twice gives back the path. -/
@[simp]
theorem pathsBetweenSymm_comp_pathsBetweenSymm (A B : Set X) :
    (pathsBetweenSymm B A).comp (pathsBetweenSymm A B) = ContinuousMap.id _ :=
  ContinuousMap.ext fun γ ↦ Subtype.ext (symm_symm γ.val)

theorem map_mem_pathsBetween {A B : Set X} {γ : MoorePath X} (f : C(X, Y))
    (hγ : γ ∈ pathsBetween A B) : γ.map f ∈ pathsBetween (f '' A) (f '' B) :=
  ⟨⟨_, hγ.1, rfl⟩, ⟨_, hγ.2, rfl⟩⟩

end MoorePath

/-! ### The Moore loop space -/

/-- The **Moore loop space** of `X` at `x`: the Moore paths from `x` to `x`.  Under concatenation it
is a monoid with unit the constant loop of length zero, and a topological monoid for the subspace
topology. -/
structure MooreLoopSpace (X : Type*) [TopologicalSpace X] (x : X) where
  /-- The underlying Moore path. -/
  toMoorePath : MoorePath X
  /-- The loop starts at `x`. -/
  source_eq : toMoorePath.source = x
  /-- The loop ends at `x`. -/
  target_eq : toMoorePath.target = x

namespace MooreLoopSpace

attribute [simp] source_eq target_eq

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

theorem toMoorePath_injective :
    Function.Injective (toMoorePath : MooreLoopSpace X x → MoorePath X) := by
  rintro ⟨γ, _, _⟩ ⟨δ, _, _⟩ rfl
  rfl

@[ext]
theorem ext {γ δ : MooreLoopSpace X x} (h : γ.toMoorePath = δ.toMoorePath) : γ = δ :=
  toMoorePath_injective h

/-- Moore loops carry the subspace topology of the Moore paths. -/
instance : TopologicalSpace (MooreLoopSpace X x) :=
  TopologicalSpace.induced toMoorePath inferInstance

theorem isEmbedding_toMoorePath :
    Topology.IsEmbedding (toMoorePath : MooreLoopSpace X x → MoorePath X) :=
  ⟨⟨rfl⟩, toMoorePath_injective⟩

@[fun_prop]
theorem continuous_toMoorePath : Continuous (toMoorePath : MooreLoopSpace X x → MoorePath X) :=
  isEmbedding_toMoorePath.continuous

/-- The Moore loop space of a Hausdorff space is Hausdorff. -/
instance [T2Space X] : T2Space (MooreLoopSpace X x) :=
  isEmbedding_toMoorePath.t2Space

instance : One (MooreLoopSpace X x) :=
  ⟨⟨MoorePath.refl x, MoorePath.source_refl x, MoorePath.target_refl x⟩⟩

instance : Mul (MooreLoopSpace X x) :=
  ⟨fun γ δ ↦ ⟨γ.toMoorePath.trans δ.toMoorePath (by simp), by simp, by simp⟩⟩

@[simp]
theorem toMoorePath_one : (1 : MooreLoopSpace X x).toMoorePath = MoorePath.refl x :=
  (rfl)

@[simp]
theorem toMoorePath_mul (γ δ : MooreLoopSpace X x) :
    (γ * δ).toMoorePath = γ.toMoorePath.trans δ.toMoorePath (by simp) :=
  (rfl)

/-- The Moore loops at `x` form a monoid under concatenation: strict associativity and strict
units of Moore paths. -/
instance : Monoid (MooreLoopSpace X x) where
  mul_assoc γ δ ε := ext (MoorePath.trans_assoc _ _ _ _ _)
  one_mul γ := ext (MoorePath.refl_trans _ _)
  mul_one γ := ext (MoorePath.trans_refl _ _)

/-- Moore loops can be cancelled on the left: the loop `δ` is read off `γ * δ` after time
`γ.length`. -/
instance : IsLeftCancelMul (MooreLoopSpace X x) where
  mul_left_cancel γ δ δ' h := by
    have h' : γ.toMoorePath.trans δ.toMoorePath (by simp) =
        γ.toMoorePath.trans δ'.toMoorePath (by simp) := by
      simpa only [toMoorePath_mul] using congrArg toMoorePath h
    have hL := congrArg MoorePath.length h'
    rw [MoorePath.length_trans, MoorePath.length_trans] at hL
    refine ext (MoorePath.ext (add_left_cancel hL) fun t ↦ ?_)
    rw [← MoorePath.trans_apply_length_add γ.toMoorePath δ.toMoorePath (by simp), h',
      MoorePath.trans_apply_length_add]

/-- The Moore loop space is a topological monoid. -/
instance instContinuousMul : ContinuousMul (MooreLoopSpace X x) where
  continuous_mul := isEmbedding_toMoorePath.continuous_iff.2 <|
    (continuous_toMoorePath.comp continuous_fst).moorePath_trans
      (continuous_toMoorePath.comp continuous_snd) fun p ↦ by simp

/-! ### The length of Moore loops -/

/-- The length of a Moore loop. -/
def length (γ : MooreLoopSpace X x) : ℝ≥0 :=
  γ.toMoorePath.length

@[simp]
theorem length_toMoorePath (γ : MooreLoopSpace X x) : γ.toMoorePath.length = γ.length :=
  (rfl)

/-- A Moore loop starts at its base point. -/
@[simp]
theorem toMoorePath_apply_zero (γ : MooreLoopSpace X x) : γ.toMoorePath 0 = x :=
  γ.source_eq

/-- A Moore loop is back at its base point at its length. -/
@[simp]
theorem toMoorePath_apply_length (γ : MooreLoopSpace X x) : γ.toMoorePath γ.length = x :=
  γ.target_eq

/-- Up to the length of `γ`, the loop `γ * δ` runs through `γ`. -/
theorem toMoorePath_mul_apply_of_le (γ δ : MooreLoopSpace X x) {t : ℝ≥0} (ht : t ≤ γ.length) :
    (γ * δ).toMoorePath t = γ.toMoorePath t := by
  rw [toMoorePath_mul]
  exact MoorePath.trans_apply_of_le _ _ (by simp) ht

@[simp]
theorem length_one : (1 : MooreLoopSpace X x).length = 0 :=
  (rfl)

/-- A Moore loop of length zero is the unit. -/
theorem eq_one_of_length_eq_zero {γ : MooreLoopSpace X x} (h : γ.length = 0) : γ = 1 :=
  ext <| (MoorePath.eq_refl_of_length_eq_zero h).trans <| by rw [source_eq, toMoorePath_one]

@[simp]
theorem length_eq_zero_iff {γ : MooreLoopSpace X x} : γ.length = 0 ↔ γ = 1 :=
  ⟨eq_one_of_length_eq_zero, fun h ↦ h ▸ length_one⟩

@[simp]
theorem length_mul (γ δ : MooreLoopSpace X x) : (γ * δ).length = γ.length + δ.length :=
  (rfl)

/-- The length of a product of Moore loops is the sum of their lengths. -/
@[simp]
theorem length_list_prod (l : List (MooreLoopSpace X x)) : l.prod.length = (l.map length).sum := by
  induction l with
  | nil => simp
  | cons γ l ih => simp [ih]

@[fun_prop]
theorem continuous_length : Continuous (length : MooreLoopSpace X x → ℝ≥0) :=
  MoorePath.continuous_length.comp continuous_toMoorePath

variable (x)

/-- The length of Moore loops, as a continuous monoid homomorphism to `[0, ∞)` written
multiplicatively. -/
def lengthHom : MooreLoopSpace X x →ₜ* Multiplicative ℝ≥0 where
  toFun γ := Multiplicative.ofAdd γ.length
  map_one' := by rw [length_one, ofAdd_zero]
  map_mul' γ δ := by rw [length_mul, ofAdd_add]
  continuous_toFun := continuous_ofAdd.comp continuous_length

@[simp]
theorem lengthHom_apply (γ : MooreLoopSpace X x) : lengthHom x γ = Multiplicative.ofAdd γ.length :=
  (rfl)

/-- The constant loop at `x` of length `L`. -/
def constOfLength (L : ℝ≥0) : MooreLoopSpace X x :=
  ⟨MoorePath.constOfLength x L, MoorePath.source_constOfLength x L,
    MoorePath.target_constOfLength x L⟩

@[simp]
theorem toMoorePath_constOfLength (L : ℝ≥0) :
    (constOfLength x L).toMoorePath = MoorePath.constOfLength x L :=
  (rfl)

@[simp]
theorem length_constOfLength (L : ℝ≥0) : (constOfLength x L).length = L :=
  (rfl)

@[simp]
theorem constOfLength_zero : constOfLength x 0 = 1 :=
  (rfl)

/-- The constant loops at `x` multiply by adding their lengths. -/
theorem constOfLength_add (L L' : ℝ≥0) :
    constOfLength x (L + L') = constOfLength x L * constOfLength x L' :=
  ext (MoorePath.constOfLength_trans_constOfLength x L L').symm

@[fun_prop]
theorem continuous_constOfLength : Continuous (constOfLength x) :=
  isEmbedding_toMoorePath.continuous_iff.2 (continuous_const.moorePath_constOfLength continuous_id)

/-- The constant loops at `x`, as a continuous monoid homomorphism from `[0, ∞)` written
multiplicatively; it is a section of `lengthHom`. -/
def constOfLengthHom : Multiplicative ℝ≥0 →ₜ* MooreLoopSpace X x where
  toFun L := constOfLength x (Multiplicative.toAdd L)
  map_one' := by rw [toAdd_one, constOfLength_zero]
  map_mul' L L' := by rw [toAdd_mul, constOfLength_add]
  continuous_toFun := (continuous_constOfLength x).comp continuous_toAdd

@[simp]
theorem constOfLengthHom_apply (L : Multiplicative ℝ≥0) :
    constOfLengthHom x L = constOfLength x (Multiplicative.toAdd L) :=
  (rfl)

theorem lengthHom_comp_constOfLengthHom :
    (lengthHom x).comp (constOfLengthHom x) = ContinuousMonoidHom.id (Multiplicative ℝ≥0) :=
  ContinuousMonoidHom.ext fun _ ↦ by simp

/-- When `X` is a point, the length is a homeomorphism `MooreLoopSpace X x ≃ₜ [0, ∞)`: the Moore
loop space of a point is `[0, ∞)`, not a point. -/
def lengthHomeomorph [Subsingleton X] : MooreLoopSpace X x ≃ₜ ℝ≥0 where
  toFun := length
  invFun := constOfLength x
  left_inv _ := ext (MoorePath.ext rfl fun _ ↦ Subsingleton.elim _ _)
  right_inv _ := rfl
  continuous_toFun := continuous_length
  continuous_invFun := continuous_constOfLength x

@[simp]
theorem lengthHomeomorph_apply [Subsingleton X] (γ : MooreLoopSpace X x) :
    lengthHomeomorph x γ = γ.length :=
  (rfl)

@[simp]
theorem lengthHomeomorph_symm_apply [Subsingleton X] (L : ℝ≥0) :
    (lengthHomeomorph x).symm L = constOfLength x L :=
  (rfl)

/-- When `X` is a point, every Moore loop is the constant loop of its duration. -/
@[simp]
theorem constOfLength_length [Subsingleton X] (γ : MooreLoopSpace X x) :
    constOfLength x γ.length = γ :=
  (lengthHomeomorph x).symm_apply_apply γ

/-- When `X` is a point, the constant loops are a two-sided inverse of the length: every Moore
loop is the constant loop of its length. -/
theorem constOfLengthHom_comp_lengthHom [Subsingleton X] :
    (constOfLengthHom x).comp (lengthHom x) = ContinuousMonoidHom.id (MooreLoopSpace X x) :=
  ContinuousMonoidHom.ext fun γ ↦ by
    simp [lengthHom_apply, constOfLengthHom_apply]

variable {x}

/-- The continuous monoid homomorphism of Moore loop spaces induced by a based map. -/
def map (f : C(X, Y)) (hf : f x = y) : MooreLoopSpace X x →ₜ* MooreLoopSpace Y y where
  toFun γ := ⟨γ.toMoorePath.map f, by simp [hf], by simp [hf]⟩
  map_one' := ext <| by simp [hf]
  map_mul' γ δ := ext <| by simp
  continuous_toFun := isEmbedding_toMoorePath.continuous_iff.2 <|
    (MoorePath.continuous_map f).comp continuous_toMoorePath

@[simp]
theorem toMoorePath_map (f : C(X, Y)) (hf : f x = y) (γ : MooreLoopSpace X x) :
    (map f hf γ).toMoorePath = γ.toMoorePath.map f :=
  (rfl)

@[simp]
theorem length_map (f : C(X, Y)) (hf : f x = y) (γ : MooreLoopSpace X x) :
    (map f hf γ).length = γ.length :=
  (rfl)

/-- The Moore loop map of the constant map at the base point sends a loop to the constant loop of
the same length. -/
@[simp]
theorem map_const_apply (hy : ContinuousMap.const X y x = y) (γ : MooreLoopSpace X x) :
    map (.const X y) hy γ = constOfLength y γ.length :=
  (rfl)

@[simp]
theorem map_id :
    map (.id X) (ContinuousMap.id_apply x) = ContinuousMonoidHom.id (MooreLoopSpace X x) :=
  ContinuousMonoidHom.ext fun _ ↦ ext <| by simp

theorem map_comp {Z : Type*} [TopologicalSpace Z] {z : Z} (g : C(Y, Z)) (f : C(X, Y))
    (hg : g y = z) (hf : f x = y) :
    map (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) = (map g hg).comp (map f hf) :=
  ContinuousMonoidHom.ext fun _ ↦ ext <| by simp

/-- The Moore loop map sends only the unit to the unit, since it preserves lengths: the fibre of
the Moore loop map over the unit is a single point. -/
@[simp]
theorem map_eq_one_iff (f : C(X, Y)) (hf : f x = y) {γ : MooreLoopSpace X x} :
    map f hf γ = 1 ↔ γ = 1 := by
  rw [← length_eq_zero_iff, ← length_eq_zero_iff, length_map]

/-! ### Reversal of Moore loops -/

/-- The **reversal** of a Moore loop: the same loop run backwards, `t ↦ γ (γ.length - t)`. It is
an involution reversing products (`MooreLoopSpace.symm_mul`), but not an inverse for the strict
concatenation: `γ * γ.symm` has length `2 * γ.length`. -/
def symm (γ : MooreLoopSpace X x) : MooreLoopSpace X x :=
  ⟨γ.toMoorePath.symm, by simp, by simp⟩

@[simp]
theorem toMoorePath_symm (γ : MooreLoopSpace X x) : γ.symm.toMoorePath = γ.toMoorePath.symm :=
  (rfl)

@[simp]
theorem length_symm (γ : MooreLoopSpace X x) : γ.symm.length = γ.length :=
  (rfl)

@[simp]
theorem symm_symm (γ : MooreLoopSpace X x) : γ.symm.symm = γ :=
  ext (MoorePath.symm_symm _)

@[simp]
theorem symm_one : (1 : MooreLoopSpace X x).symm = 1 :=
  ext (MoorePath.symm_refl x)

/-- Reversal exchanges the order of a product of Moore loops. -/
@[simp]
theorem symm_mul (γ δ : MooreLoopSpace X x) : (γ * δ).symm = δ.symm * γ.symm :=
  ext (MoorePath.symm_trans _ _ (by simp))

@[fun_prop]
theorem continuous_symm : Continuous (symm : MooreLoopSpace X x → MooreLoopSpace X x) :=
  isEmbedding_toMoorePath.continuous_iff.2 continuous_toMoorePath.moorePath_symm

/-- The **reversal of Moore loops** as a continuous anti-homomorphism of the Moore loop space,
`γ ↦ γ.symm`. -/
def symmHom : MooreLoopSpace X x →ₜ* (MooreLoopSpace X x)ᵐᵒᵖ where
  toFun γ := MulOpposite.op γ.symm
  map_one' := by simp
  map_mul' γ δ := by simp
  continuous_toFun := MulOpposite.continuous_op.comp continuous_symm

@[simp]
theorem symmHom_apply (γ : MooreLoopSpace X x) : symmHom γ = MulOpposite.op γ.symm :=
  (rfl)

/-- The Moore loop map of a based map commutes with reversal. -/
@[simp]
theorem map_symm (f : C(X, Y)) (hf : f x = y) (γ : MooreLoopSpace X x) :
    map f hf γ.symm = (map f hf γ).symm :=
  (rfl)

end MooreLoopSpace

end TauCeti
