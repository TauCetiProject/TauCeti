/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.Topology.Arc.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Euclidean.Cospherical

/-!
# Arcs crossing a closed set finitely often

Let `G` be a subset of a space `X`, for instance a finite graph in a surface. We look for arcs that
meet `G` in finitely many points only. Even when `G` is a tame curve this is not automatic for a
given arc, such as a straight segment in a chart, since `G` may oscillate across it. But the
relation "`x` and `y` are equal, or joined by an arc in `U` that meets `G` finitely often" is an
equivalence relation (`TauCeti.FiniteCrossingJoined`). So on a connected set `U` the problem is
local: it suffices that every point of `U` has a neighbourhood whose points are joined to each
other.

`TauCeti.FiniteCrossingAt G p` is this local condition at `p`. It holds at every point for a round
circle in the plane, hence for the image of a round circle under an open embedding of the plane; and
if it holds for two closed sets, it holds for their union away from their common points. Since a
connected open subset of the plane remains connected when finitely many points are removed, finitely
many exceptional points do no harm. This gives the main results
`TauCeti.HasFiniteCrossings.finiteCrossingJoined` and
`TauCeti.HasFiniteCrossings.exists_isArcBetween`.

## Main definitions

* `TauCeti.FiniteCrossingJoined G U x y`: `x = y`, or some arc from `x` to `y` in `U` meets `G` in
  finitely many points.
* `TauCeti.FiniteCrossingAt G p`: near `p` any two points are joined in this way, inside any given
  neighbourhood of `p`.
* `TauCeti.HasFiniteCrossings G`: this holds at all but finitely many points.

## Main results

* `TauCeti.finiteCrossingAt_sphere`: a sphere in an inner product space, for instance a circle in
  the plane, has the local property at every point.
* `TauCeti.HasFiniteCrossings.union`: the union of two closed sets with finite intersection.
* `TauCeti.HasFiniteCrossings.finiteCrossingJoined`: in a connected open subset of the plane, any
  two points at which `G` has the local property are joined with finitely many crossings.
* `TauCeti.HasFiniteCrossings.exists_isArcBetween`: the version for two points on the boundary of
  the open subset.
-/

public section

open Function Metric Set Topology

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G G₁ G₂ H U V : Set X}
  {x y z p : X}

/-! ### Joining two points by an arc with finitely many crossings -/

/-- The points `x` and `y` are equal, or joined by an arc inside `U` that meets `G` in finitely many
points. -/
def FiniteCrossingJoined (G U : Set X) (x y : X) : Prop :=
  x = y ∨ ∃ σ ⊆ U, IsArcBetween x y σ ∧ (σ ∩ G).Finite

/-- The definition of `TauCeti.FiniteCrossingJoined`, as an equivalence. -/
theorem finiteCrossingJoined_iff :
    FiniteCrossingJoined G U x y ↔ x = y ∨ ∃ σ ⊆ U, IsArcBetween x y σ ∧ (σ ∩ G).Finite :=
  Iff.rfl

namespace FiniteCrossingJoined

/-- Two distinct points that are joined with finitely many crossings are joined by an arc. -/
theorem exists_isArcBetween (h : FiniteCrossingJoined G U x y) (hxy : x ≠ y) :
    ∃ σ ⊆ U, IsArcBetween x y σ ∧ (σ ∩ G).Finite :=
  h.resolve_left hxy

/-- Every point is joined to itself. -/
@[refl]
theorem refl (G U : Set X) (x : X) : FiniteCrossingJoined G U x x :=
  Or.inl rfl

/-- Being joined with finitely many crossings is symmetric. -/
@[symm]
theorem symm (h : FiniteCrossingJoined G U x y) : FiniteCrossingJoined G U y x :=
  h.imp Eq.symm fun ⟨σ, hσ, hxy, hG⟩ ↦ ⟨σ, hσ, hxy.symm, hG⟩

/-- Being joined with finitely many crossings is transitive. -/
@[trans]
theorem trans [T2Space X] (hxy : FiniteCrossingJoined G U x y)
    (hyz : FiniteCrossingJoined G U y z) : FiniteCrossingJoined G U x z := by
  rcases eq_or_ne x z with rfl | hxz
  · exact refl G U x
  rcases hxy with rfl | ⟨σ, hσU, hσ, hσG⟩
  · exact hyz
  rcases hyz with rfl | ⟨τ, hτU, hτ, hτG⟩
  · exact Or.inr ⟨σ, hσU, hσ, hσG⟩
  obtain ⟨ρ, hρ, h⟩ := hσ.exists_subset_union hτ hxz
  refine Or.inr ⟨ρ, hρ.trans (union_subset hσU hτU), h, (hσG.union hτG).subset ?_⟩
  exact union_inter_distrib_right σ τ G ▸ inter_subset_inter_left G hρ

/-- An arc with finitely many crossings of `G` in `U` is one for smaller `G` and larger `U`. -/
theorem mono (h : FiniteCrossingJoined G U x y) (hG : H ⊆ G) (hU : U ⊆ V) :
    FiniteCrossingJoined H V x y :=
  h.imp_right fun ⟨σ, hσ, hxy, hfin⟩ ↦
    ⟨σ, hσ.trans hU, hxy, hfin.subset (inter_subset_inter_right σ hG)⟩

end FiniteCrossingJoined

/-! ### The local property -/

/-- Any two points near `p` are joined by an arc that meets `G` in finitely many points, and that
arc may be chosen in any given neighbourhood of `p`. -/
def FiniteCrossingAt (G : Set X) (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ N ∈ 𝓝 p, ∀ x ∈ N, ∀ y ∈ N, FiniteCrossingJoined G U x y

/-- The definition of `TauCeti.FiniteCrossingAt`, as an equivalence. -/
theorem finiteCrossingAt_iff :
    FiniteCrossingAt G p ↔
      ∀ U ∈ 𝓝 p, ∃ N ∈ 𝓝 p, ∀ x ∈ N, ∀ y ∈ N, FiniteCrossingJoined G U x y :=
  Iff.rfl

namespace FiniteCrossingAt

/-- The local property passes to subsets. -/
theorem mono (h : FiniteCrossingAt G p) (hH : H ⊆ G) : FiniteCrossingAt H p := fun U hU ↦
  let ⟨N, hN, hj⟩ := h U hU
  ⟨N, hN, fun x hx y hy ↦ (hj x hx y hy).mono hH subset_rfl⟩

/-- The local property is not affected by a closed set that does not contain the point. -/
theorem union_of_notMem (h : FiniteCrossingAt G p) (hH : IsClosed H) (hp : p ∉ H) :
    FiniteCrossingAt (G ∪ H) p := by
  intro U hU
  obtain ⟨N, hN, hj⟩ := h (U ∩ Hᶜ) (Filter.inter_mem hU (hH.isOpen_compl.mem_nhds hp))
  refine ⟨N, hN, fun x hx y hy ↦ (hj x hx y hy).imp_right ?_⟩
  rintro ⟨σ, hσ, hxy, hfin⟩
  refine ⟨σ, hσ.trans inter_subset_left, hxy, hfin.subset ?_⟩
  rintro z ⟨hz, h | h⟩
  exacts [⟨hz, h⟩, absurd h (hσ hz).2]

/-- An open embedding carries the local property to the image. -/
theorem image {f : X → Y} (hf : IsOpenEmbedding f) (h : FiniteCrossingAt G p) :
    FiniteCrossingAt (f '' G) (f p) := by
  intro U hU
  obtain ⟨N, hN, hj⟩ := h (f ⁻¹' U) (hf.continuous.continuousAt.preimage_mem_nhds hU)
  refine ⟨f '' N, hf.isOpenMap.image_mem_nhds hN, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  refine (hj x hx y hy).imp (congrArg f) ?_
  rintro ⟨σ, hσ, hxy, hfin⟩
  exact ⟨f '' σ, image_subset_iff.2 hσ,
    hxy.image hf.continuous.continuousOn hf.injective.injOn,
    image_inter hf.injective ▸ hfin.image f⟩

/-- An open embedding pulls the local property back to the preimage. -/
theorem preimage {f : Y → X} (hf : IsOpenEmbedding f) {q : Y} (h : FiniteCrossingAt G (f q)) :
    FiniteCrossingAt (f ⁻¹' G) q := by
  intro U hU
  obtain ⟨N, hN, hj⟩ := h (f '' U) (hf.isOpenMap.image_mem_nhds hU)
  refine ⟨f ⁻¹' N, hf.continuous.continuousAt.preimage_mem_nhds hN, fun x hx y hy ↦ ?_⟩
  refine (hj (f x) hx (f y) hy).imp (fun h ↦ hf.injective h) ?_
  rintro ⟨σ, hσ, hxy, hfin⟩
  exact ⟨f ⁻¹' σ, fun z hz ↦ (hf.injective.mem_set_image).1 (hσ hz),
    hxy.preimage hf.isEmbedding (hσ.trans (image_subset_range f U)),
    hfin.preimage hf.injective.injOn⟩

end FiniteCrossingAt

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, a set that meets every segment in finitely many points has the local
property at every point: nearby points are joined by segments. -/
theorem finiteCrossingAt_of_finite_segment_inter {G : Set E}
    (h : ∀ a b : E, (segment ℝ a b ∩ G).Finite) (p : E) : FiniteCrossingAt G p := by
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ball p ε, ball_mem_nhds p hε, fun x hx y hy ↦ or_iff_not_imp_left.2 fun hxy ↦ ?_⟩
  refine ⟨segment ℝ x y, ((convex_ball p ε).segment_subset hx hy).trans hsub, ?_, h x y⟩
  exact Path.range_segment x y ▸ isArcBetween_range (Path.segment_injective_of_ne hxy)

/-- In a real normed space the empty set has the local property at every point. -/
theorem finiteCrossingAt_empty (p : E) : FiniteCrossingAt (∅ : Set E) p :=
  finiteCrossingAt_of_finite_segment_inter (fun _ _ ↦ by simp) p

/-- In a real normed space a closed set has the local property at every point outside it. -/
theorem finiteCrossingAt_of_notMem {G : Set E} (hG : IsClosed G) {p : E} (hp : p ∉ G) :
    FiniteCrossingAt G p :=
  empty_union G ▸ (finiteCrossingAt_empty p).union_of_notMem hG hp

end NormedSpace

/-- In a real inner product space, a sphere has the local property at every point. -/
theorem finiteCrossingAt_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (r : ℝ) (p : E) : FiniteCrossingAt (sphere c r) p :=
  finiteCrossingAt_of_finite_segment_inter (fun a b ↦ finite_segment_inter_sphere a b c r) p

/-! ### Sets with finitely many exceptional points -/

/-- The set `G` has the local property `TauCeti.FiniteCrossingAt` at all but finitely many points of
the space. -/
def HasFiniteCrossings (G : Set X) : Prop :=
  {p | ¬ FiniteCrossingAt G p}.Finite

/-- The definition of `TauCeti.HasFiniteCrossings`, as an equivalence. -/
theorem hasFiniteCrossings_iff :
    HasFiniteCrossings G ↔ {p | ¬ FiniteCrossingAt G p}.Finite :=
  Iff.rfl

/-- If the local property holds at every point, it holds at all but finitely many points. -/
theorem hasFiniteCrossings_of_forall (h : ∀ p, FiniteCrossingAt G p) : HasFiniteCrossings G := by
  simp [hasFiniteCrossings_iff, h]

namespace HasFiniteCrossings

/-- Subsets inherit the property of having finitely many exceptional points. -/
theorem mono (h : HasFiniteCrossings G) (hH : H ⊆ G) : HasFiniteCrossings H :=
  h.subset fun _ hp hG ↦ hp (hG.mono hH)

/-- The union of two closed sets with finitely many common points has only finitely many exceptional
points, if this holds for each of them. -/
theorem union (h₁ : HasFiniteCrossings G₁) (h₂ : HasFiniteCrossings G₂) (hc₁ : IsClosed G₁)
    (hc₂ : IsClosed G₂) (hfin : (G₁ ∩ G₂).Finite) : HasFiniteCrossings (G₁ ∪ G₂) := by
  refine ((Set.Finite.union h₁ h₂).union hfin).subset fun p hp ↦ ?_
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨⟨hp₁, hp₂⟩, hp₁₂⟩ := hcon
  by_cases h : p ∈ G₂
  · exact hp (union_comm G₂ G₁ ▸ hp₂.union_of_notMem hc₁ fun h' ↦ hp₁₂ ⟨h', h⟩)
  · exact hp (hp₁.union_of_notMem hc₂ h)

/-- The union of a finite family of closed sets with finite pairwise intersections has only finitely
many exceptional points, if this holds for each member and for the empty set. -/
theorem sUnion {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Finite) (h₀ : HasFiniteCrossings (∅ : Set X))
    (hcl : ∀ A ∈ 𝒜, IsClosed A) (hpw : 𝒜.Pairwise fun A B ↦ (A ∩ B).Finite)
    (h : ∀ A ∈ 𝒜, HasFiniteCrossings A) : HasFiniteCrossings (⋃₀ 𝒜) := by
  induction 𝒜, h𝒜 using Set.Finite.induction_on with
  | empty => rwa [sUnion_empty]
  | @insert A 𝒜 hA h𝒜 ih =>
    rw [sUnion_insert]
    refine (h A (mem_insert A 𝒜)).union
      (ih (fun B hB ↦ hcl B (mem_insert_of_mem A hB)) (hpw.mono (subset_insert A 𝒜))
        fun B hB ↦ h B (mem_insert_of_mem A hB)) (hcl A (mem_insert A 𝒜))
      (h𝒜.isClosed_sUnion fun B hB ↦ hcl B (mem_insert_of_mem A hB)) ?_
    rw [sUnion_eq_biUnion, inter_iUnion₂]
    exact h𝒜.biUnion fun B hB ↦ hpw (mem_insert A 𝒜) (mem_insert_of_mem A hB)
      fun hAB ↦ hA (hAB ▸ hB)

/-- An open embedding pulls the property of having finitely many exceptional points back to the
preimage. -/
theorem preimage {f : Y → X} (hf : IsOpenEmbedding f) (h : HasFiniteCrossings G) :
    HasFiniteCrossings (f ⁻¹' G) :=
  (Finite.preimage hf.injective.injOn h).subset fun _ hq h' ↦ hq (h'.preimage hf)

/-- In a T₁ space without isolated points, a set with finitely many exceptional points has empty
interior, since an arc in the interior would meet the set in infinitely many points. -/
theorem interior_eq_empty [T1Space X] [∀ x : X, (𝓝[≠] x).NeBot] (h : HasFiniteCrossings G) :
    interior G = ∅ := by
  by_contra hne
  obtain ⟨p₀, hp₀⟩ := ne_empty_iff_nonempty.1 hne
  obtain ⟨p, hp, hpG⟩ := ((infinite_of_mem_nhds p₀
    (isOpen_interior.mem_nhds hp₀)).sdiff h).nonempty
  obtain ⟨N, hN, hj⟩ := not_not.1 hpG (interior G) (isOpen_interior.mem_nhds hp)
  obtain ⟨y, hyN, hyp⟩ := (infinite_of_mem_nhds p hN).exists_notMem_finite (finite_singleton p)
  obtain ⟨σ, hσ, hpy, hfin⟩ := (hj p (mem_of_mem_nhds hN) y hyN).exists_isArcBetween (Ne.symm hyp)
  exact hpy.infinite (hfin.subset fun z hz ↦ ⟨hz, interior_subset (hσ hz)⟩)

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G W : Set E} {x y v w : E}

/-- **Arcs with finitely many crossings.** Let `W` be a connected open subset of a normed space of
dimension greater than one, for instance the plane, and let `G` have only finitely many exceptional
points. Then any two points of `W` that are not exceptional are equal or joined by an arc in `W`
that meets `G` in finitely many points. -/
theorem finiteCrossingJoined (hE : 1 < Module.rank ℝ E) (h : HasFiniteCrossings G) (hW : IsOpen W)
    (hWc : IsPreconnected W) (hx : x ∈ W) (hy : y ∈ W) (hxG : FiniteCrossingAt G x)
    (hyG : FiniteCrossingAt G y) : FiniteCrossingJoined G W x y := by
  set F : Set E := {p | ¬ FiniteCrossingAt G p}
  have hF : F.Finite := h
  have hF' : (Subtype.val ⁻¹' F : Set W).Finite := hF.preimage Subtype.val_injective.injOn
  have hc : IsPreconnected (W \ F) :=
    hWc.sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank hE hW hF'.isClosed hF'.isDiscrete
  refine hc.induction₂ (FiniteCrossingJoined G W) (fun p hp ↦ ?_)
    (fun _ _ _ _ _ _ ↦ FiniteCrossingJoined.trans) (fun _ _ _ _ ↦ FiniteCrossingJoined.symm)
    ⟨hx, not_not.2 hxG⟩ ⟨hy, not_not.2 hyG⟩
  obtain ⟨N, hN, hj⟩ := not_not.1 hp.2 W (hW.mem_nhds hp.1)
  exact nhdsWithin_le_nhds (Filter.mem_of_superset hN fun q hq ↦ hj p (mem_of_mem_nhds hN) q hq)

/-- If a ray from `x` starts out in `W` and off `G`, then `x` is joined to a point of `W` that is
not in `G`. -/
private theorem exists_joined_of_eventually (h : ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • v ∈ W \ G) :
    ∃ x' ∈ W \ G, FiniteCrossingJoined G (insert x W) x x' := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨x, by simpa using h, .refl G _ x⟩
  obtain ⟨t, ht, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  have ht0 : (0 : ℝ) < t := ht
  -- The whole segment lies in `W \ G`, apart from its first endpoint.
  have hseg : segment ℝ x (x + t • v) ⊆ insert x (W \ G) := by
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    rcases hθ.1.eq_or_lt with rfl | hθ0
    · simp
    · have := hsub ⟨mul_pos hθ0 ht0, mul_le_of_le_one_left ht0.le hθ.2⟩
      exact Or.inr (by simpa [mul_smul] using this)
  refine ⟨x + t • v, hsub ⟨ht0, le_rfl⟩, Or.inr ⟨segment ℝ x (x + t • v),
    hseg.trans (insert_subset_insert sdiff_subset), ?_, ?_⟩⟩
  · rw [← Path.range_segment]
    exact isArcBetween_range (Path.segment_injective_of_ne (by simpa using ⟨ht0.ne', hv⟩))
  · exact (finite_singleton x).subset fun z hz ↦ (hseg hz.1).resolve_right fun h ↦ h.2 hz.2

/-- **Arcs with finitely many crossings and endpoints on the boundary.** Let `W` be a connected open
subset of a normed space of dimension greater than one, and let `G` be a closed set with only
finitely many exceptional points. Let `x ≠ y` be points from which some rays start out in `W` and
off `G`; for example, `x` and `y` may lie on the frontier of `W`, and on `G`. The direction of a ray
may be zero, which means that the point itself is in `W` and not in `G`. Then `x` and `y` are joined
by an arc that meets `G` in finitely many points and lies in `W` apart from its endpoints. -/
theorem exists_isArcBetween (hE : 1 < Module.rank ℝ E) (h : HasFiniteCrossings G)
    (hG : IsClosed G) (hW : IsOpen W) (hWc : IsPreconnected W) (hxy : x ≠ y)
    (hx : ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • v ∈ W \ G)
    (hy : ∀ᶠ s : ℝ in 𝓝[>] 0, y + s • w ∈ W \ G) :
    ∃ σ, IsArcBetween x y σ ∧ σ ⊆ insert x (insert y W) ∧ (σ ∩ G).Finite := by
  obtain ⟨x', hx', hxx'⟩ := exists_joined_of_eventually hx
  obtain ⟨y', hy', hyy'⟩ := exists_joined_of_eventually hy
  have hj := h.finiteCrossingJoined hE hW hWc hx'.1 hy'.1 (finiteCrossingAt_of_notMem hG hx'.2)
    (finiteCrossingAt_of_notMem hG hy'.2)
  obtain ⟨σ, hσ, hσxy, hfin⟩ := FiniteCrossingJoined.exists_isArcBetween
    ((hxx'.mono subset_rfl (insert_subset_insert (subset_insert y W))).trans
      ((hj.mono subset_rfl ((subset_insert y W).trans (subset_insert x _))).trans
        (hyy'.symm.mono subset_rfl (subset_insert x _)))) hxy
  exact ⟨σ, hσxy, hσ, hfin⟩

end NormedSpace

end HasFiniteCrossings

end TauCeti
