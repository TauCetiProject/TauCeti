/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousOn
public import TauCeti.Analysis.Convex.Between
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Piecewise-linear maps between real topological vector spaces

A map is *piecewise linear* — PL, and piecewise *affine* would be the more honest word — when it
is affine on each cell of a polyhedral decomposition of its domain. This file builds that
predicate in the shape the PL structure groupoid needs, and proves the closure properties which
make it a `Pregroupoid` property: restriction to a subset, locality, invariance under changing the
map off the set, and closure under composition.

## The shape of the definition

Two predicates are defined, one on top of the other.

* `TauCeti.IsPiecewiseAffineOn f V` says that `V` is covered by *finitely many* convex polyhedra
  (`TauCeti.IsConvexPolyhedron`) on each of which `f` agrees with a continuous affine map. This is
  the concrete, cell-by-cell notion.
* `TauCeti.IsPLOn f s` says that every point of `s` has a neighbourhood *in* `s` on which `f` is
  piecewise affine in the previous sense. This is the predicate the groupoid uses.

Both weakenings of the textbook notion of a polyhedral *subdivision* are deliberate, and are what
make the predicate usable as a `Pregroupoid` property on open subsets of a model space.

The cells are asked only to *cover* the set, not to be contained in it. A non-closed open subset of
a model space cannot be a locally finite union of the closed polyhedra used here, so a locally
finite subdivision *of* the set would not exist for the sets the groupoid quantifies over. The
covering form restricts to subsets for free (`TauCeti.IsPiecewiseAffineOn.mono`).

Finiteness is asked for only near each point. A piecewise-linear map may genuinely have infinitely
many pieces — a breakpoint at every integer, say — so a globally finite decomposition is not a
local condition, and `Pregroupoid.locality` demands one. Local finiteness is the textbook remedy,
and it implies the present predicate: a family that is locally finite along the set is, by
definition, finite on a small enough neighbourhood of each of the set's points.
`TauCeti.isPLOn_of_locallyFinite` records that implication, in this direction only — no converse
is proved, and none is claimed — and it is the bridge from a triangulation, which supplies exactly
such a family of affine pieces.

## Main definitions

* `TauCeti.IsPiecewiseAffineOn`: a finite polyhedral decomposition on whose cells the map is
  affine.
* `TauCeti.IsPLOn`: the localisation of the previous predicate, the piecewise-linear property.
* `TauCeti.IsPLWithinAt`: its germ at a point, the property lifted to charted spaces in
  `TauCeti.Geometry.Manifold.PLGroupoid.Map` to define PL maps between PL manifolds.

## Main results

* `TauCeti.isPiecewiseAffineOn_of_finite` and `TauCeti.isPLOn_of_locallyFinite`: the two
  constructors, from a cover indexed by an arbitrary finite type and from one that is locally
  finite along the set.
* `TauCeti.IsPLOn.continuousOn`: a piecewise-linear map is continuous. This is the "PL implies
  Top" content; the cells are closed and locally finite in number, so continuity is a pasting
  argument.
* `TauCeti.IsPLOn.mono`, `TauCeti.IsPLOn.congr`, `TauCeti.isPLOn_of_locally`,
  `TauCeti.IsPLOn.comp`: the four closure properties a `Pregroupoid` property must have.
* `TauCeti.isPiecewiseAffineOn_of_inter_of_inter`, `TauCeti.isPLOn_of_inter_of_inter`: a map
  piecewise affine, or piecewise linear, on the two parts of a set cut by two convex polyhedra
  covering it is so on the whole set.
* `TauCeti.isPLOn_iff_forall_isPLWithinAt`, `TauCeti.isPLWithinAt_inter`,
  `TauCeti.IsPLWithinAt.congr`, `TauCeti.IsPLWithinAt.comp`: the germ form and the closure
  properties which make it a local invariant property of charted spaces.
* `ContinuousAffineMap.isPLOn_affineGraph`: the graph of a continuous affine map is piecewise
  affine on every subset of its domain.
* `TauCeti.IsPLOn.exists_eqOn_Icc`: a piecewise-linear map of the line is affine on each side of
  every point of the interior of its domain.
* `TauCeti.IsPLOn.exists_image_Icc_eq_affineSegment`: near each point, an injective
  piecewise-linear curve is two segments from the image of the point, meeting only there.
* `TauCeti.isPLOn_abs` and `TauCeti.not_exists_continuousAffineMap_eq_abs`: the absolute value is
  piecewise linear and is not affine, so the predicate is strictly weaker than affineness.
* `TauCeti.IsPLOn.exists_eqOn_initial_interval` gives a continuous affine piece on an interval
  `[0, ε]` with `0 < ε ≤ r` for a piecewise-linear map on `[0, r]` with `0 < r`.

The piecewise-linear groupoid built from it lives in
`TauCeti/Geometry/Manifold/PLGroupoid/Basic.lean`.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  {f f' : E → F} {g : F → G} {s t V W : Set E}

/-- `IsPiecewiseAffineOn f V` says that the set `V` is covered by finitely many convex polyhedra
on each of which the map `f` agrees with a continuous affine map. -/
def IsPiecewiseAffineOn (f : E → F) (V : Set E) : Prop :=
  ∃ (n : ℕ) (C : Fin n → Set E) (A : Fin n → (E →ᴬ[ℝ] F)),
    (∀ i, IsConvexPolyhedron (C i)) ∧ V ⊆ ⋃ i, C i ∧ ∀ i, EqOn f (A i) (V ∩ C i)

/-- The finite polyhedral decomposition characterizing piecewise affineness. -/
theorem isPiecewiseAffineOn_iff :
    IsPiecewiseAffineOn f V ↔
      ∃ (n : ℕ) (C : Fin n → Set E) (A : Fin n → (E →ᴬ[ℝ] F)),
        (∀ i, IsConvexPolyhedron (C i)) ∧ V ⊆ ⋃ i, C i ∧
          ∀ i, EqOn f (A i) (V ∩ C i) := Iff.rfl

/-- The constructor of `TauCeti.IsPiecewiseAffineOn` for a cover indexed by an arbitrary finite
type, rather than by `Fin n`. -/
theorem isPiecewiseAffineOn_of_finite {ι : Type*} [Finite ι] {C : ι → Set E}
    {A : ι → (E →ᴬ[ℝ] F)} (hC : ∀ i, IsConvexPolyhedron (C i)) (hcov : V ⊆ ⋃ i, C i)
    (heq : ∀ i, EqOn f (A i) (V ∩ C i)) : IsPiecewiseAffineOn f V := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, fun k => C (e.symm k), fun k => A (e.symm k), fun k => hC _, ?_, fun k => heq _⟩
  rwa [e.symm.surjective.iUnion_comp fun i => C i]

/-- A continuous affine map is piecewise affine on every set, with the whole space as its single
cell. -/
theorem isPiecewiseAffineOn_continuousAffineMap (A : E →ᴬ[ℝ] F) (V : Set E) :
    IsPiecewiseAffineOn (⇑A) V :=
  ⟨1, fun _ => univ, fun _ => A, fun _ => isConvexPolyhedron_univ,
    fun y _ => mem_iUnion.2 ⟨0, mem_univ y⟩, fun _ _ _ => rfl⟩

/-- Piecewise affineness passes to subsets: the same cells and affine pieces work. -/
theorem IsPiecewiseAffineOn.mono (h : IsPiecewiseAffineOn f V) (hWV : W ⊆ V) :
    IsPiecewiseAffineOn f W := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := h
  exact ⟨n, C, A, hC, hWV.trans hcov, fun i => (heq i).mono (inter_subset_inter_left _ hWV)⟩

/-- **Gluing along a polyhedral split.** If the convex polyhedra `P` and `Q` cover `V` and `f` is
piecewise affine on the two parts `V ∩ P` and `V ∩ Q`, then it is piecewise affine on `V`: the
cells of the two decompositions, cut down by `P` and by `Q`, decompose `V`. -/
theorem isPiecewiseAffineOn_of_inter_of_inter {P Q : Set E} (hP : IsConvexPolyhedron P)
    (hQ : IsConvexPolyhedron Q) (hV : V ⊆ P ∪ Q) (hfP : IsPiecewiseAffineOn f (V ∩ P))
    (hfQ : IsPiecewiseAffineOn f (V ∩ Q)) : IsPiecewiseAffineOn f V := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := hfP
  obtain ⟨m, D, B, hD, hcov', heq'⟩ := hfQ
  refine isPiecewiseAffineOn_of_finite (C := Sum.elim (fun i => C i ∩ P) fun j => D j ∩ Q)
    (A := Sum.elim A B) (Sum.forall.2 ⟨fun i => (hC i).inter hP, fun j => (hD j).inter hQ⟩)
    (fun x hx => ?_) (Sum.forall.2 ⟨fun i x hx => heq i ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩,
      fun j x hx => heq' j ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩⟩)
  rw [iUnion_sum]
  rcases hV hx with hxP | hxQ
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨hx, hxP⟩)
    exact Or.inl (mem_iUnion.2 ⟨i, hi, hxP⟩)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov' ⟨hx, hxQ⟩)
    exact Or.inr (mem_iUnion.2 ⟨j, hj, hxQ⟩)

/-- Piecewise affineness only depends on the values of the map on the set. -/
theorem IsPiecewiseAffineOn.congr (h : IsPiecewiseAffineOn f V) (hf' : EqOn f' f V) :
    IsPiecewiseAffineOn f' V := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := h
  exact ⟨n, C, A, hC, hcov, fun i => (hf'.mono inter_subset_left).trans (heq i)⟩

/-- A piecewise affine map is continuous on the set carrying the decomposition.

The cells are closed and finite in number, so this is a pasting argument: the neighbourhood filter
of a point within the set is the supremum of its neighbourhood filters within the cells, the
filters attached to cells missing the point are trivial because the cells are closed, and on the
remaining cells the map agrees with a continuous affine map. -/
theorem IsPiecewiseAffineOn.continuousOn (h : IsPiecewiseAffineOn f V) : ContinuousOn f V := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := h
  intro x hx
  have hVeq : V = ⋃ i, V ∩ C i := by
    rw [← inter_iUnion]
    exact (inter_eq_self_of_subset_left hcov).symm
  have hfilter : 𝓝[V] x = ⨆ i, 𝓝[V ∩ C i] x := by
    conv_lhs => rw [hVeq]
    exact nhdsWithin_iUnion _ _
  rw [ContinuousWithinAt, hfilter, tendsto_iSup]
  intro i
  by_cases hxi : x ∈ C i
  · exact ((A i).continuous.continuousWithinAt).congr (heq i) (heq i ⟨hx, hxi⟩)
  · have hcl : x ∉ closure (V ∩ C i) := fun hmem =>
      hxi ((hC i).isClosed.closure_subset (closure_mono inter_subset_right hmem))
    rw [mem_closure_iff_nhdsWithin_neBot, not_neBot] at hcl
    rw [hcl]
    exact tendsto_bot

/-- Piecewise affine maps compose: refine the cells of the source decomposition by pulling the
cells of the target decomposition back along the affine pieces.

No continuity is needed here, because the refined cover is honest: the affine piece of `f` on a
source cell agrees with `f` there, so it lands in the same target cell that `f` does. -/
theorem IsPiecewiseAffineOn.comp {W : Set F} (hg : IsPiecewiseAffineOn g W)
    (hf : IsPiecewiseAffineOn f V) (hmap : MapsTo f V W) : IsPiecewiseAffineOn (g ∘ f) V := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := hf
  obtain ⟨m, D, B, hD, hDcov, hDeq⟩ := hg
  refine isPiecewiseAffineOn_of_finite (ι := Fin n × Fin m)
    (C := fun p => C p.1 ∩ (A p.1) ⁻¹' D p.2) (A := fun p => (B p.2).comp (A p.1))
    (fun p => (hC p.1).inter ((hD p.2).preimage (A p.1))) ?_ ?_
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hy)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hDcov (hmap hy))
    have hfy : f y = A i y := heq i ⟨hy, hi⟩
    exact mem_iUnion.2 ⟨(i, j), hi, by rwa [mem_preimage, ← hfy]⟩
  · rintro ⟨i, j⟩ y ⟨hy, hyC, hyD⟩
    have hfy : f y = A i y := heq i ⟨hy, hyC⟩
    have hmem : A i y ∈ W ∩ D j := ⟨hfy ▸ hmap hy, hyD⟩
    rw [Function.comp_apply, hfy, ContinuousAffineMap.comp_apply]
    exact hDeq j hmem

/-- `IsPLOn f s` says that the map `f` is *piecewise linear* on the set `s`: every point of `s`
has a neighbourhood in `s` covered by finitely many convex polyhedra on each of which `f` agrees
with a continuous affine map. -/
def IsPLOn (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ V ∈ 𝓝[s] x, IsPiecewiseAffineOn f V

/-- The local finite-decomposition characterization of piecewise linearity. -/
theorem isPLOn_iff :
    IsPLOn f s ↔ ∀ x ∈ s, ∃ V ∈ 𝓝[s] x, IsPiecewiseAffineOn f V := Iff.rfl

/-- **Gluing along a polyhedral split.** If the convex polyhedra `P` and `Q` cover `s` and `f` is
piecewise linear on the two parts `s ∩ P` and `s ∩ Q`, then it is piecewise linear on `s`. -/
theorem isPLOn_of_inter_of_inter {P Q : Set E} (hP : IsConvexPolyhedron P)
    (hQ : IsConvexPolyhedron Q) (hs : s ⊆ P ∪ Q) (hfP : IsPLOn f (s ∩ P))
    (hfQ : IsPLOn f (s ∩ Q)) : IsPLOn f s := by
  -- Near a point `x` of `s`, the part of `s` in a closed piece `C` lies in a piecewise affine
  -- domain of `f`: by hypothesis when `x ∈ C`, and because it is empty near `x` otherwise.
  have key {C : Set E} (hC : IsConvexPolyhedron C) (hfC : IsPLOn f (s ∩ C)) {x : E} (hx : x ∈ s) :
      ∃ U ∈ 𝓝 x, IsPiecewiseAffineOn f (s ∩ C ∩ U) := by
    by_cases hxC : x ∈ C
    · obtain ⟨V, hV, hpa⟩ := hfC x ⟨hx, hxC⟩
      obtain ⟨U, hU, hUV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
      exact ⟨U, hU, hpa.mono fun y hy => hUV ⟨hy.2, hy.1⟩⟩
    · refine ⟨Cᶜ, hC.isClosed.isOpen_compl.mem_nhds hxC, ?_⟩
      refine ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (f x))
        ∅).congr fun _ h => h.elim).mono fun y hy => hy.2 hy.1.2
  intro x hx
  obtain ⟨U, hU, hpaU⟩ := key hP hfP hx
  obtain ⟨W, hW, hpaW⟩ := key hQ hfQ hx
  refine ⟨s ∩ (U ∩ W), inter_mem_nhdsWithin s (inter_mem hU hW),
    isPiecewiseAffineOn_of_inter_of_inter hP hQ (fun y hy => hs hy.1) (hpaU.mono ?_)
      (hpaW.mono ?_)⟩
  · rintro y ⟨⟨hys, hyU, -⟩, hyP⟩
    exact ⟨⟨hys, hyP⟩, hyU⟩
  · rintro y ⟨⟨hys, -, hyW⟩, hyQ⟩
    exact ⟨⟨hys, hyQ⟩, hyW⟩

/-- A piecewise affine map is piecewise linear on the set carrying its decomposition. -/
theorem IsPiecewiseAffineOn.isPLOn (h : IsPiecewiseAffineOn f V) : IsPLOn f V :=
  fun _ _ => ⟨V, self_mem_nhdsWithin, h⟩

/-- A continuous affine map is piecewise linear on every set. -/
theorem isPLOn_continuousAffineMap (A : E →ᴬ[ℝ] F) (s : Set E) : IsPLOn (⇑A) s :=
  (isPiecewiseAffineOn_continuousAffineMap A s).isPLOn

/-- The graph of a continuous affine map is piecewise affine on every subset of its domain. -/
theorem _root_.ContinuousAffineMap.isPLOn_affineGraph
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (A : E →ᴬ[ℝ] F) (s : Set E) :
    IsPLOn (fun x : E => (x, A x)) s := by
  convert isPLOn_continuousAffineMap ((ContinuousAffineMap.id ℝ E).prod A) s using 1
  funext x
  rfl

/-- The identity is piecewise linear on every set. -/
theorem isPLOn_id (s : Set E) : IsPLOn (id : E → E) s :=
  isPLOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) s

/-- The piecewise-linear property passes to subsets. -/
theorem IsPLOn.mono (h : IsPLOn f s) (hts : t ⊆ s) : IsPLOn f t := fun x hx => by
  obtain ⟨V, hV, hPA⟩ := h x (hts hx)
  exact ⟨V, nhdsWithin_mono x hts hV, hPA⟩

/-- The piecewise-linear property only depends on the values of the map on the set. -/
theorem IsPLOn.congr (h : IsPLOn f s) (hf' : EqOn f' f s) : IsPLOn f' s := fun x hx => by
  obtain ⟨V, hV, hPA⟩ := h x hx
  exact ⟨V ∩ s, inter_mem hV self_mem_nhdsWithin,
    (hPA.mono inter_subset_left).congr (hf'.mono inter_subset_right)⟩

/-- A piecewise-linear map is continuous. -/
theorem IsPLOn.continuousOn (h : IsPLOn f s) : ContinuousOn f s := fun x hx => by
  obtain ⟨V, hV, hPA⟩ := h x hx
  rw [← continuousWithinAt_inter' hV]
  exact (hPA.continuousOn x (mem_of_mem_nhdsWithin hx hV)).mono inter_subset_right

/-- The piecewise-linear property is local: it suffices to have it on a neighbourhood in `s` of
each point of `s`. -/
theorem isPLOn_of_forall_mem_nhdsWithin (h : ∀ x ∈ s, ∃ V ∈ 𝓝[s] x, IsPLOn f (s ∩ V)) :
    IsPLOn f s := fun x hx => by
  obtain ⟨V, hV, hPL⟩ := h x hx
  obtain ⟨W, hW, hPA⟩ := hPL x ⟨hx, mem_of_mem_nhdsWithin hx hV⟩
  rw [nhdsWithin_inter_of_mem' hV] at hW
  exact ⟨W, hW, hPA⟩

/-- The piecewise-linear property is local, in the form the `Pregroupoid` locality axiom asks
for: it suffices to have it on the trace of an open neighbourhood of each point of `s`. -/
theorem isPLOn_of_locally (h : ∀ x ∈ s, ∃ V, IsOpen V ∧ x ∈ V ∧ IsPLOn f (s ∩ V)) : IsPLOn f s :=
  isPLOn_of_forall_mem_nhdsWithin fun x hx => by
    obtain ⟨V, hVo, hxV, hPL⟩ := h x hx
    exact ⟨V, nhdsWithin_le_nhds (hVo.mem_nhds hxV), hPL⟩

/-- Piecewise-linear maps compose.

Continuity of `f` (`TauCeti.IsPLOn.continuousOn`) enters here, and only here: it is what shrinks
the neighbourhood of `x` on which `f` is piecewise affine to one that `f` carries into the
neighbourhood of `f x` on which `g` is piecewise affine. -/
theorem IsPLOn.comp {t : Set F} (hg : IsPLOn g t) (hf : IsPLOn f s) (hst : s ⊆ f ⁻¹' t) :
    IsPLOn (g ∘ f) s := fun x hx => by
  obtain ⟨V, hV, hPAf⟩ := hf x hx
  obtain ⟨W, hW, hPAg⟩ := hg (f x) (hst hx)
  have hpre : f ⁻¹' W ∈ 𝓝[s] x := (hf.continuousOn x hx).tendsto_nhdsWithin hst hW
  exact ⟨V ∩ (s ∩ f ⁻¹' W), inter_mem hV (inter_mem self_mem_nhdsWithin hpre),
    hPAg.comp (hPAf.mono inter_subset_left) fun _ hy => hy.2.2⟩

/-! ### Piecewise linearity at a point

The germ form of `TauCeti.IsPLOn`, as `ContDiffWithinAt` is to `ContDiffOn`: `f` is piecewise
affine on a neighbourhood of `x` within `insert x s`. Asking for `insert x s` rather than `s` pins
down the value of `f` at `x` even when `x ∉ s`, which is what the lift of the property to charted
spaces needs (`TauCeti.PLWithinAtProp`). -/

/-- `IsPLWithinAt f s x` says that `f` is piecewise affine on a neighbourhood of `x` within
`insert x s`. -/
def IsPLWithinAt (f : E → F) (s : Set E) (x : E) : Prop :=
  ∃ V ∈ 𝓝[insert x s] x, IsPiecewiseAffineOn f V

/-- Piecewise linearity at a point, unfolded: a piecewise affine neighbourhood of `x` within `s`
which contains `x`. -/
theorem isPLWithinAt_iff {x : E} :
    IsPLWithinAt f s x ↔ ∃ V, x ∈ V ∧ V ∈ 𝓝[s] x ∧ IsPiecewiseAffineOn f V := by
  simp only [IsPLWithinAt, mem_nhdsWithin_insert]
  exact ⟨fun ⟨V, ⟨hx, hV⟩, h⟩ => ⟨V, hx, hV, h⟩, fun ⟨V, hx, hV, h⟩ => ⟨V, ⟨hx, hV⟩, h⟩⟩

/-- Piecewise linearity within the whole space at a point: a piecewise affine neighbourhood. -/
theorem isPLWithinAt_univ {x : E} :
    IsPLWithinAt f univ x ↔ ∃ V ∈ 𝓝 x, IsPiecewiseAffineOn f V := by
  rw [IsPLWithinAt, insert_eq_of_mem (mem_univ x), nhdsWithin_univ]

/-- A map piecewise linear on `s` is piecewise linear within `s` at each point of `s`. -/
theorem IsPLOn.isPLWithinAt {x : E} (h : IsPLOn f s) (hx : x ∈ s) : IsPLWithinAt f s x := by
  rw [IsPLWithinAt, insert_eq_of_mem hx]
  exact h x hx

/-- Piecewise linearity on a set is piecewise linearity within the set at each of its points. -/
theorem isPLOn_iff_forall_isPLWithinAt : IsPLOn f s ↔ ∀ x ∈ s, IsPLWithinAt f s x :=
  ⟨fun h _ hx => h.isPLWithinAt hx, fun h x hx => by
    simpa only [IsPLWithinAt, insert_eq_of_mem hx] using h x hx⟩

/-- A continuous affine map is piecewise linear within every set at every point. -/
theorem _root_.ContinuousAffineMap.isPLWithinAt (A : E →ᴬ[ℝ] F) (s : Set E) (x : E) :
    IsPLWithinAt (⇑A) s x :=
  ⟨univ, univ_mem, isPiecewiseAffineOn_continuousAffineMap A univ⟩

/-- A map piecewise linear within `s` at `x` is continuous within `insert x s` at `x`. -/
theorem IsPLWithinAt.continuousWithinAt_insert {x : E} (h : IsPLWithinAt f s x) :
    ContinuousWithinAt f (insert x s) x := by
  obtain ⟨V, hV, hPA⟩ := h
  exact (hPA.continuousOn x (mem_of_mem_nhdsWithin (mem_insert x s) hV)).mono_of_mem_nhdsWithin hV

/-- A map piecewise linear within `s` at `x` is continuous within `s` at `x`. -/
theorem IsPLWithinAt.continuousWithinAt {x : E} (h : IsPLWithinAt f s x) :
    ContinuousWithinAt f s x :=
  continuousWithinAt_insert_self.1 h.continuousWithinAt_insert

/-- Piecewise linearity within `s` at `x` passes to any set `t` of which `s` is a neighbourhood
within at `x`. -/
theorem IsPLWithinAt.mono_of_mem_nhdsWithin {x : E} (h : IsPLWithinAt f s x)
    (hst : s ∈ 𝓝[t] x) : IsPLWithinAt f t x := by
  obtain ⟨V, hV, hPA⟩ := h
  refine ⟨V, ?_, hPA⟩
  rw [nhdsWithin_insert] at hV ⊢
  exact (sup_le_sup_left (nhdsWithin_le_of_mem hst) _) hV

/-- Piecewise linearity within a set at a point passes to subsets. -/
theorem IsPLWithinAt.mono {x : E} (h : IsPLWithinAt f s x) (hts : t ⊆ s) : IsPLWithinAt f t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin hts)

/-- Piecewise linearity within `s` at `x` is unchanged by intersecting `s` with a neighbourhood
of `x`. -/
theorem isPLWithinAt_inter {x : E} {u : Set E} (hu : u ∈ 𝓝 x) :
    IsPLWithinAt f (s ∩ u) x ↔ IsPLWithinAt f s x :=
  ⟨fun h => h.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hu)),
    fun h => h.mono inter_subset_left⟩

/-- Piecewise linearity within `s` at `x` only depends on the values of the map on `s` and at
`x`. -/
theorem IsPLWithinAt.congr {x : E} (h : IsPLWithinAt f s x) (h₁ : EqOn f' f s) (hx : f' x = f x) :
    IsPLWithinAt f' s x := by
  obtain ⟨V, hV, hPA⟩ := h
  refine ⟨V ∩ insert x s, inter_mem hV self_mem_nhdsWithin,
    (hPA.mono inter_subset_left).congr fun y hy => ?_⟩
  rcases hy.2 with rfl | hy
  · exact hx
  · exact h₁ hy

/-- Maps piecewise linear at a point compose. -/
theorem IsPLWithinAt.comp {x : E} {t : Set F} (hg : IsPLWithinAt g t (f x))
    (hf : IsPLWithinAt f s x) (hst : MapsTo f s t) : IsPLWithinAt (g ∘ f) s x := by
  have hpre : ∀ W ∈ 𝓝[insert (f x) t] (f x), f ⁻¹' W ∈ 𝓝[insert x s] x := fun _ hW =>
    hf.continuousWithinAt_insert.tendsto_nhdsWithin (hst.insert x) hW
  obtain ⟨V, hV, hPAf⟩ := hf
  obtain ⟨W, hW, hPAg⟩ := hg
  exact ⟨V ∩ f ⁻¹' W, inter_mem hV (hpre W hW),
    hPAg.comp (hPAf.mono inter_subset_left) fun _ hy => hy.2⟩

section AffineTransport

variable {E' F' : Type*} [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
  [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']

/-- Continuous affine extension and restriction transport PL maps to the image of a set.
Only the domain restriction must undo its extension; the codomain map may be arbitrary. -/
theorem IsPLOn.affine_transport (hf : IsPLOn f s)
    (A : E →ᴬ[ℝ] E') (B : E' →ᴬ[ℝ] E) (C : F →ᴬ[ℝ] F')
    (hBA : ∀ x ∈ s, B (A x) = x) : IsPLOn (C ∘ f ∘ B) (A '' s) := by
  have hBs : A '' s ⊆ B ⁻¹' s := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [Set.mem_preimage, hBA x hx] using hx
  exact (isPLOn_continuousAffineMap C Set.univ).comp
    (hf.comp (isPLOn_continuousAffineMap B (A '' s)) hBs) (fun _ _ ↦ Set.mem_univ _)

/-- PL regularity is preserved and reflected by continuous affine extensions with left
inverses on the set and its image under the map under consideration. -/
theorem isPLOn_affine_transport_iff
    (A : E →ᴬ[ℝ] E') (B : E' →ᴬ[ℝ] E)
    (C : F →ᴬ[ℝ] F') (D : F' →ᴬ[ℝ] F)
    (hBA : ∀ x ∈ s, B (A x) = x) (hDC : ∀ x ∈ s, D (C (f x)) = f x) :
    IsPLOn (C ∘ f ∘ B) (A '' s) ↔ IsPLOn f s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.affine_transport A B C hBA⟩
  have hcomp := (isPLOn_continuousAffineMap D Set.univ).comp
    (h.comp (isPLOn_continuousAffineMap A s) (fun x hx ↦ Set.mem_image_of_mem A hx))
    (fun _ _ ↦ Set.mem_univ _)
  refine hcomp.congr ?_
  intro x hx
  simp only [Function.comp_apply, hBA x hx, hDC x hx]

end AffineTransport

/-- A polyhedral cover of `s` on whose cells `f` is affine and which is *locally finite along `s`*
— every point of `s` has a neighbourhood meeting only finitely many cells — makes `f` piecewise
linear on `s`. This is the bridge from a triangulation, which supplies exactly such a cover; the
implication runs in this direction only, and no converse is proved here. -/
theorem isPLOn_of_locallyFinite {ι : Type*} {C : ι → Set E} {A : ι → (E →ᴬ[ℝ] F)}
    (hlf : ∀ x ∈ s, ∃ U ∈ 𝓝 x, {i | (C i ∩ U).Nonempty}.Finite)
    (hC : ∀ i, IsConvexPolyhedron (C i)) (hcov : s ⊆ ⋃ i, C i)
    (heq : ∀ i, EqOn f (A i) (s ∩ C i)) : IsPLOn f s := fun x hx => by
  obtain ⟨U, hU, hfin⟩ := hlf x hx
  have : Finite {i // (C i ∩ U).Nonempty} := hfin.to_subtype
  refine ⟨s ∩ U, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hU),
    isPiecewiseAffineOn_of_finite (ι := {i // (C i ∩ U).Nonempty}) (C := fun i => C i.val)
      (A := fun i => A i.val) (fun i => hC _) ?_
      (fun i => (heq i.val).mono (inter_subset_inter_left _ inter_subset_left))⟩
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hy.1)
  exact mem_iUnion.2 ⟨⟨i, ⟨y, hi, hy.2⟩⟩, hi⟩

/-! ### Piecewise-linear maps of the line

The two-piece criterion on `ℝ`, its local converse, and the absolute value as a piecewise-linear
map that is not affine. The criterion is what the concrete examples of the PL groupoid are built
from; the converse, that a piecewise-linear map of the line has two affine pieces at each point, is
the local picture of a piecewise-linear curve, which for an injective curve is two segments meeting
only at the point; and the absolute value pins down that `TauCeti.IsPLOn` is strictly weaker than
affineness rather than a roundabout way of saying it. -/

/-- A map of `ℝ` that agrees with a continuous affine map on each of the two closed half-lines is
piecewise linear. -/
theorem isPLOn_of_eqOn_Iic_of_eqOn_Ici {h : ℝ → ℝ} {A B : ℝ →ᴬ[ℝ] ℝ} (hA : EqOn h A (Iic 0))
    (hB : EqOn h B (Ici 0)) (s : Set ℝ) : IsPLOn h s := by
  have hIic : IsConvexPolyhedron (Iic (0 : ℝ)) := by
    have hset : Iic (0 : ℝ) = {x : ℝ | (ContinuousAffineMap.id ℝ ℝ) x ≤ 0} := by
      ext x
      simp
    rw [hset]
    exact isConvexPolyhedron_setOf_le (ContinuousAffineMap.id ℝ ℝ)
  have hIci : IsConvexPolyhedron (Ici (0 : ℝ)) := by
    have hset : Ici (0 : ℝ) = {x : ℝ | (-(ContinuousAffineMap.id ℝ ℝ)) x ≤ 0} := by
      ext x
      simp
    rw [hset]
    exact isConvexPolyhedron_setOf_le (-(ContinuousAffineMap.id ℝ ℝ))
  refine (isPiecewiseAffineOn_of_finite (ι := Bool) (f := h) (V := univ)
    (C := fun b => cond b (Iic (0 : ℝ)) (Ici (0 : ℝ))) (A := fun b => cond b A B)
    ?_ ?_ ?_).isPLOn.mono (subset_univ s)
  · rintro (_ | _)
    · exact hIci
    · exact hIic
  · intro x _
    rcases le_total x 0 with hx | hx
    · exact mem_iUnion.2 ⟨true, hx⟩
    · exact mem_iUnion.2 ⟨false, hx⟩
  · rintro (_ | _) x ⟨-, hx⟩
    · exact hB hx
    · exact hA hx

/-- **A piecewise-linear map of the line is affine on each side of a point.** If `g` is piecewise
linear on a neighbourhood of `t`, then for some `ε > 0` it agrees with a continuous affine map on
`[t - ε, t]` and with another on `[t, t + ε]`. -/
theorem IsPLOn.exists_eqOn_Icc {g : ℝ → F} {s : Set ℝ} {t : ℝ} (hg : IsPLOn g s)
    (hs : s ∈ 𝓝 t) :
    ∃ ε > 0, ∃ A B : ℝ →ᴬ[ℝ] F, EqOn g A (Icc (t - ε) t) ∧ EqOn g B (Icc t (t + ε)) := by
  obtain ⟨V, hV, n, C, A, hC, hcov, heq⟩ := hg t (mem_of_mem_nhds hs)
  rw [nhdsWithin_eq_nhds.2 hs] at hV
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  rw [Real.ball_eq_Ioo] at hδV
  -- Along either one-sided neighbourhood filter of `t` some cell is met frequently; being closed,
  -- that cell contains `t`.
  have key (l : Filter ℝ) (hl : l ≤ 𝓝 t) (hlt : Ioo (t - δ) (t + δ) ∈ l) [l.NeBot] :
      ∃ i, t ∈ C i ∧ ∃ᶠ x in l, x ∈ Ioo (t - δ) (t + δ) ∩ C i := by
    have hev : ∀ᶠ x in l, ∃ i, x ∈ Ioo (t - δ) (t + δ) ∩ C i :=
      mem_of_superset hlt fun x hx => (mem_iUnion.1 (hcov (hδV hx))).imp fun _ hi => ⟨hx, hi⟩
    obtain ⟨i, hi⟩ := frequently_exists.1 hev.frequently
    exact ⟨i, (hC i).isClosed.mem_of_frequently_of_tendsto (hi.mono fun _ h => h.2) hl, hi⟩
  -- Being convex, a cell containing `t` and a nearby point `x` contains the interval between
  -- them, on which `g` is therefore affine.
  have hcell {i : Fin n} {x : ℝ} (ht : t ∈ C i) (hx : x ∈ Ioo (t - δ) (t + δ) ∩ C i) :
      EqOn g (A i) (uIcc t x) := fun y hy =>
    heq i ⟨hδV ((ordConnected_Ioo.uIcc_subset ⟨by linarith, by linarith⟩ hx.1) hy),
      (convex_iff_ordConnected.1 (hC i).convex).uIcc_subset ht hx.2 hy⟩
  have hIoo : Ioo (t - δ) (t + δ) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨i, hti, hi⟩ := key (𝓝[<] t) nhdsWithin_le_nhds (nhdsWithin_le_nhds hIoo)
  obtain ⟨j, htj, hj⟩ := key (𝓝[>] t) nhdsWithin_le_nhds (nhdsWithin_le_nhds hIoo)
  obtain ⟨a, ha, hat⟩ := (hi.and_eventually self_mem_nhdsWithin).exists
  obtain ⟨b, hb, htb⟩ := (hj.and_eventually self_mem_nhdsWithin).exists
  refine ⟨min (t - a) (b - t), lt_min (sub_pos.2 hat) (sub_pos.2 htb), A i, A j, ?_, ?_⟩
  · refine (hcell hti ha).mono fun y hy => ?_
    rw [uIcc_of_ge (le_of_lt hat)]
    exact ⟨by linarith [hy.1, min_le_left (t - a) (b - t)], hy.2⟩
  · refine (hcell htj hb).mono fun y hy => ?_
    rw [uIcc_of_le (le_of_lt htb)]
    exact ⟨hy.1, by linarith [hy.2, min_le_right (t - a) (b - t)]⟩

/-- **An injective piecewise-linear curve is two segments near each point.** If `g` is piecewise
linear and injective near `t`, then for some `ε > 0` it maps `[t - ε, t]` and `[t, t + ε]` onto
two nondegenerate segments from `g t` meeting only at `g t`. -/
theorem IsPLOn.exists_image_Icc_eq_affineSegment {g : ℝ → F} {s D : Set ℝ} {t : ℝ}
    (hg : IsPLOn g s) (hs : s ∈ 𝓝 t) (hD : D ∈ 𝓝 t) (hinj : InjOn g D) :
    ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ D ∧
      g '' Icc (t - ε) t = affineSegment ℝ (g t) (g (t - ε)) ∧
      g '' Icc t (t + ε) = affineSegment ℝ (g t) (g (t + ε)) ∧
      g (t - ε) ≠ g t ∧ g (t + ε) ≠ g t ∧
      affineSegment ℝ (g t) (g (t - ε)) ∩ affineSegment ℝ (g t) (g (t + ε)) = {g t} := by
  obtain ⟨ε₁, hε₁, A, B, hA, hB⟩ := hg.exists_eqOn_Icc hs
  obtain ⟨r, hr, hrD⟩ := Metric.mem_nhds_iff.1 hD
  set ε := min ε₁ (r / 2)
  have hε : 0 < ε := lt_min hε₁ (half_pos hr)
  have hεε₁ : ε ≤ ε₁ := min_le_left _ _
  have hεr : ε ≤ r / 2 := min_le_right _ _
  have hmem {u : ℝ} (h₁ : t - ε ≤ u) (h₂ : u ≤ t + ε) : u ∈ D :=
    hrD <| by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩
  have himA : g '' Icc (t - ε) t = affineSegment ℝ (g t) (g (t - ε)) := by
    rw [(hA.mono (Icc_subset_Icc (by linarith) le_rfl)).image_Icc_eq_segment (by linarith),
      affineSegment_eq_segment, segment_symm]
  have himB : g '' Icc t (t + ε) = affineSegment ℝ (g t) (g (t + ε)) := by
    rw [(hB.mono (Icc_subset_Icc le_rfl (by linarith))).image_Icc_eq_segment (by linarith),
      affineSegment_eq_segment]
  have hsub : Icc (t - ε) (t + ε) ⊆ D := fun u hu => hmem hu.1 hu.2
  refine ⟨ε, hε, hsub, himA, himB,
    hinj.ne (hmem le_rfl (by linarith)) (hmem (by linarith) (by linarith)) (by linarith),
    hinj.ne (hmem (by linarith) le_rfl) (hmem (by linarith) (by linarith)) (by linarith), ?_⟩
  rw [← himA, ← himB, ← hinj.image_inter
      ((Icc_subset_Icc le_rfl (by linarith)).trans hsub)
      ((Icc_subset_Icc (by linarith) le_rfl).trans hsub),
    Icc_inter_Icc_eq_singleton (by linarith) (by linarith), image_singleton]

/-- A map that fails to send a midpoint to the corresponding midpoint agrees with no continuous
affine map. This is the certificate used below to show that a piecewise-linear map need not be
affine. -/
theorem not_exists_continuousAffineMap_eq {h : E → F} {x y : E}
    (hne : h ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) ≠ (2⁻¹ : ℝ) • h x + (2⁻¹ : ℝ) • h y) :
    ¬∃ A : E →ᴬ[ℝ] F, ∀ z : E, h z = A z := by
  rintro ⟨A, hA⟩
  refine hne ?_
  rw [hA, hA, hA]
  exact Convex.combo_affine_apply (f := (A : E →ᵃ[ℝ] F)) (by norm_num)

/-- The absolute value on `ℝ` is piecewise linear: the two half-lines are its cells. -/
theorem isPLOn_abs (s : Set ℝ) : IsPLOn (fun x : ℝ => |x|) s := by
  exact isPLOn_of_eqOn_Iic_of_eqOn_Ici (A := -(ContinuousAffineMap.id ℝ ℝ))
    (B := ContinuousAffineMap.id ℝ ℝ)
    (fun x hx => by simp [abs_of_nonpos (mem_Iic.1 hx)])
    (fun x hx => by simp [abs_of_nonneg (mem_Ici.1 hx)]) s

/-- A piecewise-linear map on `[0, r]` with `0 < r` agrees with a continuous affine map
on `[0, ε]` for some `0 < ε ≤ r`. -/
theorem IsPLOn.exists_eqOn_initial_interval
    {g : ℝ → F} {r : ℝ} (hg : IsPLOn g (Icc 0 r)) (hr : 0 < r) :
    ∃ ε > 0, ε ≤ r ∧ ∃ B : ℝ →ᴬ[ℝ] F, EqOn g B (Icc 0 ε) := by
  have h_abs : MapsTo (fun x : ℝ => |x|) (Icc (-r) r) (Icc 0 r) :=
    fun x hx => ⟨abs_nonneg x, abs_le.mpr hx⟩
  obtain ⟨ε, hε, -, B, -, hB⟩ :=
    (hg.comp (isPLOn_abs _) h_abs.subset_preimage).exists_eqOn_Icc
      (Icc_mem_nhds (neg_lt_zero.mpr hr) hr)
  rw [zero_add] at hB
  refine ⟨min ε r, lt_min hε hr, min_le_right _ _, B, ?_⟩
  intro x hx
  simpa only [Function.comp_apply, abs_of_nonneg hx.1]
    using hB.mono (Icc_subset_Icc_right (min_le_left ε r)) hx

/-- The absolute value on `ℝ` is not affine, so the piecewise-linear maps are strictly more than
the affine ones. -/
theorem not_exists_continuousAffineMap_eq_abs : ¬∃ A : ℝ →ᴬ[ℝ] ℝ, ∀ x : ℝ, |x| = A x :=
  not_exists_continuousAffineMap_eq (x := 1) (y := -1) (by norm_num)

end TauCeti
