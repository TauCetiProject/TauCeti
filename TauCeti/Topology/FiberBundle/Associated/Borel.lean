/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.TotalSpace
public import TauCeti.Topology.FiberBundle.Associated.Basic

/-!
# The Borel construction of an equivariant fibre bundle

Let `P → B` be a principal `G`-bundle, and let `E → Y` be a fibre bundle with model fibre `V` on
which `G` acts fibrewise, so trivially on the base `Y`, and continuously on the total space. The
bundle `P ×_G E` associated with `P` and the action on the total space of `E`
(`TauCeti.AssociatedBundle G P (TotalSpace V E)`) is a fibre bundle over `B` with fibre `E`. It
also maps to `B × Y` by `[p, v] ↦ (π p, π v)`, and over `(b, y)` the classes `[p, v]` with `p`
over `b` and `v` over `y` form a copy of the fibre `E y`, since `G` maps `E y` to itself. This file
proves that these fibres make `P ×_G E` a fibre bundle over `B × Y` with model fibre `V`. No linear
structure is used; for vector bundles see `TauCeti.Topology.VectorBundle.Associated.Borel`.

The bundle is `TauCeti.BorelBundle G P E`, whose fibre over `(b, y)` is `E y`. The point `v` of
`E y` over `(b, y)` stands for the class of `v` in the chart of `P ×_G E` at `b`, that is `[p, v]`
for the point `p` of `P` over `b` with coordinate `1` in the preferred trivialization of `P` at
`b`. The total space carries the topology for which this identification is a homeomorphism
`TauCeti.BorelBundle.homeomorph` onto the total space of `P ×_G E`; it lies over the map
`[p, v] ↦ (π p, π v)` (`TauCeti.BorelBundle.proj_homeomorph_symm_mk`).

**Charts.** Let `τ` be the preferred chart of `P ×_G E` at `b` and `φ` a trivialization of `E`
over `W ⊆ Y`. The chart `τ` acts on the `E`-coordinate of a point over `x` by an element of `G`
(`TauCeti.AssociatedBundle.trivializationAt_apply`), which preserves the base points of `E`. So the
composite of `τ` and `φ` is a trivialization of the Borel construction over the product of the base
set of `τ` with `W` (`TauCeti.BorelBundle.trivialization`).

No local triviality of the action is needed: the charts use any trivialization of `E`, with no
compatibility between the action and the trivialization.

## Main definitions

* `TauCeti.BorelBundle G P E`: the Borel construction `P ×_G E → B × Y`, with fibre `E y` over
  `(b, y)`.
* `TauCeti.BorelBundle.homeomorph`: the homeomorphism of its total space with the total space of
  the associated bundle `P ×_G E` over `B`.
* `TauCeti.BorelBundle.trivialization`: the trivialization assembled from the preferred chart of
  `P ×_G E` at a point of `B` and a trivialization of `E`.

## Main results

* `TauCeti.BorelBundle.instFiberBundle`: the Borel construction is a fibre bundle over `B × Y`
  with model fibre `V`.
* `TauCeti.BorelBundle.mem_trivializationAtlas_iff` and `TauCeti.BorelBundle.trivializationAt_eq`:
  its atlas and its preferred charts.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
-/

public section

noncomputable section

open Bundle Set Topology

namespace TauCeti

/-- The **Borel construction** `P ×_G E → B × Y` of a bundle `E → Y` on whose fibres `G` acts:
the bundle over `B × Y` whose fibre over `(b, y)` is `E y`. A point `v` of `E y` over `(b, y)`
stands for the class `[p, v]` in the associated bundle `P ×_G E`, where `p` is the point of `P`
over `b` with coordinate `1` in the preferred trivialization of `P` at `b`; the total space carries
the topology of `P ×_G E` (`TauCeti.BorelBundle.homeomorph`). -/
@[expose]
def BorelBundle (_G : Type*) {B : Type*} (_P : B → Type*) {Y : Type*} (E : Y → Type*)
    (z : B × Y) : Type _ :=
  E z.2

namespace BorelBundle

variable {G : Type*} [Group G] [TopologicalSpace G]
  {B : Type*} [TopologicalSpace B] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P]
  {Y : Type*} {V : Type*} {E : Y → Type*} [TopologicalSpace (TotalSpace V E)]

-- The fibre over `(b, y)` is a type synonym of `E y`, with its topology.
instance instTopologicalSpace [∀ y, TopologicalSpace (E y)] (z : B × Y) :
    TopologicalSpace (BorelBundle G P E z) :=
  inferInstanceAs (TopologicalSpace (E z.2))

variable [∀ y, MulAction G (E y)] [ContinuousSMul G (TotalSpace V E)]

/-- The total space of the Borel construction carries the topology of the associated bundle
`P ×_G E`, through the identification of the point `v` of `E y` over `(b, y)` with the point `v`
of the fibre `E` over `b`. -/
instance instTopologicalSpaceTotalSpace :
    TopologicalSpace (TotalSpace V (BorelBundle G P E)) :=
  TopologicalSpace.induced (fun z ↦
    (⟨z.proj.1, (TotalSpace.mk' V z.proj.2 z.snd : TotalSpace V E)⟩ :
      TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)))) inferInstance

variable (G P V E) in
/-- The homeomorphism of the total space of the Borel construction `P ×_G E → B × Y` with the
total space of the associated bundle `P ×_G E → B`: the point `v` of `E y` over `(b, y)` is the
point `v` of the fibre `E` over `b`. -/
def homeomorph : TotalSpace V (BorelBundle G P E) ≃ₜ
    TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) :=
  Equiv.toHomeomorphOfIsInducing
    { toFun z := ⟨z.proj.1, (TotalSpace.mk' V z.proj.2 z.snd : TotalSpace V E)⟩
      invFun w := ⟨(w.proj, (w.snd : TotalSpace V E).proj), (w.snd : TotalSpace V E).snd⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    ⟨rfl⟩

@[simp]
theorem homeomorph_apply (z : TotalSpace V (BorelBundle G P E)) :
    homeomorph G P V E z =
      ⟨z.proj.1, (TotalSpace.mk' V z.proj.2 z.snd : TotalSpace V E)⟩ :=
  (rfl)

@[simp]
theorem homeomorph_symm_apply
    (w : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))) :
    (homeomorph G P V E).symm w =
      ⟨(w.proj, (w.snd : TotalSpace V E).proj), (w.snd : TotalSpace V E).snd⟩ :=
  (rfl)

/-- The base point in `B × Y` of a point of `P ×_G E` is its base point in `B` together with the
base point in `Y` of its preferred coordinate. By `proj_homeomorph_symm_mk` this is `(π p, π v)`
for every representative `(p, v)`. -/
theorem proj_homeomorph_symm
    (w : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))) :
    ((homeomorph G P V E).symm w).proj = (w.proj, (w.snd : TotalSpace V E).proj) :=
  (rfl)

/-- The homeomorphism preserves base points in `B × Y`. -/
theorem homeomorph_proj (z : TotalSpace V (BorelBundle G P E)) :
    ((homeomorph G P V E z).proj, ((homeomorph G P V E z).snd : TotalSpace V E).proj) =
      z.proj :=
  (rfl)

-- The high priority makes this apply before `homeomorph_symm_apply`, which would leave projections
-- of `AssociatedBundle.mk`.
/-- The class `[p, v]` of any point `p` of `P` over `b` and any point `v` of `E` is the point
`g • v` over `(b, π v)`, where `g` is the coordinate of `p` in the preferred trivialization of `P`
at `b`. -/
@[simp high]
theorem homeomorph_symm_mk {b : B} (p : P b) (v : TotalSpace V E) :
    (homeomorph G P V E).symm ⟨b, AssociatedBundle.mk G p v⟩ =
      ⟨(b, v.proj), ((trivializationAt G P b ⟨b, p⟩).2 • v.snd : E v.proj)⟩ := by
  rw [AssociatedBundle.mk_def]
  exact homeomorph_symm_apply _

/-- The class `[p, v]` lies over `(π p, π v)`, for every representative `(p, v)`. -/
theorem proj_homeomorph_symm_mk {b : B} (p : P b) (v : TotalSpace V E) :
    ((homeomorph G P V E).symm ⟨b, AssociatedBundle.mk G p v⟩).proj = (b, v.proj) := by
  rw [homeomorph_symm_mk]

/-! ### The action of the charts of the associated bundle -/

/-- The preferred chart of `P ×_G E` preserves the base points in `Y`. -/
@[simp]
theorem proj_snd_trivializationAt_associatedBundle (b : B)
    (w : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))) :
    (trivializationAt (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) b w).2.proj =
      (w.snd : TotalSpace V E).proj := by
  obtain ⟨x, w⟩ := w
  -- The chart acts on the `E`-coordinate by an element of `G`, which fixes base points.
  exact congrArg (fun q : B × TotalSpace V E ↦ q.2.proj)
    (AssociatedBundle.trivializationAt_apply (G := G) (P := P) (F := TotalSpace V E) b x w)

/-- The inverse of the preferred chart of `P ×_G E` preserves the base points in `Y`. -/
@[simp]
theorem proj_snd_trivializationAt_associatedBundle_symm (b : B) (p : B × TotalSpace V E) :
    (((trivializationAt (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))
        b).toOpenPartialHomeomorph.symm p).snd : TotalSpace V E).proj = p.2.proj := by
  -- The inverse chart acts on the `E`-coordinate by an element of `G`, which fixes base points.
  exact congrArg (fun q : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) ↦
    (q.snd : TotalSpace V E).proj)
    (AssociatedBundle.trivializationAt_symm_apply (F := TotalSpace V E) b p)

variable [TopologicalSpace Y]

variable (G P) in
/-- The base point in `Y` of a point of `P ×_G E` is continuous when the projection of `E` is: on
classes it is `[p, v] ↦ π v`. -/
theorem continuous_proj_snd (hπ : Continuous (π V E)) :
    Continuous fun w : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) ↦
      (w.snd : TotalSpace V E).proj := by
  refine (AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk G P
    (TotalSpace V E)).continuous_comp_iff.1 ((hπ.comp continuous_snd).congr fun x ↦ ?_)
  exact (congrArg Prod.snd (proj_homeomorph_symm_mk x.1.snd x.2)).symm

/-- The projection of the Borel construction to `B × Y` is continuous. Once the Borel construction
is a fibre bundle this is `FiberBundle.continuous_proj`. -/
private theorem continuous_proj (hπ : Continuous (π V E)) :
    Continuous (π V (BorelBundle G P E)) :=
  ((FiberBundle.continuous_proj _ _).prodMk (continuous_proj_snd G P hπ)).comp
    (homeomorph G P V E).continuous

/-! ### Charts -/

variable [TopologicalSpace V]

/-- The preferred chart at `b` of the associated bundle `P ×_G E` over `B`. -/
local notation "τ" b =>
  trivializationAt (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) b

/-- The composite of the inverses of `φ`, of the chart `τ` at `b` and of `homeomorph` preserves the
base points in `B × Y`, over the product of the base sets. -/
private theorem proj_homeomorph_symm_symm (b : B) (φ : Trivialization V (π V E)) {p : (B × Y) × V}
    (hp : p.1 ∈ (τ b).baseSet ×ˢ φ.baseSet) :
    ((homeomorph G P V E).symm ((τ b).toOpenPartialHomeomorph.symm
      (p.1.1, φ.toOpenPartialHomeomorph.symm (p.1.2, p.2)))).proj = p.1 := by
  have hq : (p.1.1, φ.toOpenPartialHomeomorph.symm (p.1.2, p.2)) ∈ (τ b).target :=
    (τ b).mem_target.2 hp.1
  refine Prod.ext ((τ b).proj_symm_apply hq) ?_
  rw [proj_homeomorph_symm, proj_snd_trivializationAt_associatedBundle_symm,
    φ.proj_symm_apply (φ.mem_target.2 hp.2)]

variable [∀ y, TopologicalSpace (E y)] [FiberBundle V E]

variable (G P) in
/-- **The chart of the Borel construction** over `U × W`, assembled from the preferred chart `τ` of
`P ×_G E` at `b`, with base set `U`, and a trivialization `φ` of `E` over `W`: the point `v` of
`E y` over `(x, y)` goes to `((x, y), φ (τ [v]).2)`. The chart `τ` changes the `E`-coordinate by an
element of `G`, which keeps it over `y`, so `φ` applies to it. -/
def trivialization (b : B) (φ : Trivialization V (π V E)) :
    Trivialization V (π V (BorelBundle G P E)) where
  toFun z := (z.proj, (φ ((τ b) (homeomorph G P V E z)).2).2)
  invFun p := (homeomorph G P V E).symm
    ((τ b).toOpenPartialHomeomorph.symm (p.1.1, φ.toOpenPartialHomeomorph.symm (p.1.2, p.2)))
  source := π V (BorelBundle G P E) ⁻¹' ((τ b).baseSet ×ˢ φ.baseSet)
  target := ((τ b).baseSet ×ˢ φ.baseSet) ×ˢ univ
  map_source' _ hz := ⟨hz, mem_univ _⟩
  map_target' p hp := by
    rw [mem_preimage, proj_homeomorph_symm_symm b φ hp.1]
    exact hp.1
  left_inv' z hz := by
    obtain ⟨⟨x, y⟩, v⟩ := z
    have hw : homeomorph G P V E ⟨(x, y), v⟩ ∈ (τ b).source := (τ b).mem_source.2 hz.1
    have hy : ((τ b) (homeomorph G P V E ⟨(x, y), v⟩)).2.proj = y :=
      proj_snd_trivializationAt_associatedBundle _ _
    have ha : ((τ b) (homeomorph G P V E ⟨(x, y), v⟩)).2 ∈ φ.source :=
      φ.mem_source.2 (by rw [hy]; exact hz.2)
    -- Undo `φ` and then `τ`.
    have key : ∀ a ∈ φ.source, ∀ y', a.proj = y' →
        φ.toOpenPartialHomeomorph.symm (y', (φ a).2) = a := by
      rintro a ha _ rfl
      exact φ.symm_apply_mk_proj ha
    have h₁ := key _ ha y hy
    -- Unfold `invFun` and `toFun` at `⟨(x, y), v⟩`.
    change (homeomorph G P V E).symm ((τ b).toOpenPartialHomeomorph.symm
      (x, φ.toOpenPartialHomeomorph.symm (y, (φ ((τ b) (homeomorph G P V E ⟨(x, y), v⟩)).2).2))) = _
    rw [h₁]
    exact (homeomorph G P V E).symm_apply_eq.2 ((τ b).symm_apply_mk_proj hw)
  right_inv' p hp := by
    have hq : (p.1.1, φ.toOpenPartialHomeomorph.symm (p.1.2, p.2)) ∈ (τ b).target :=
      (τ b).mem_target.2 hp.1.1
    refine Prod.ext (proj_homeomorph_symm_symm b φ hp.1) ?_
    -- Unfold `toFun` at the image of `invFun`.
    change (φ ((τ b) ((homeomorph G P V E) ((homeomorph G P V E).symm
      ((τ b).toOpenPartialHomeomorph.symm
        (p.1.1, φ.toOpenPartialHomeomorph.symm (p.1.2, p.2)))))).2).2 = p.2
    rw [Homeomorph.apply_symm_apply, (τ b).apply_symm_apply hq,
      φ.apply_symm_apply (φ.mem_target.2 hp.1.2)]
  open_source := ((τ b).open_baseSet.prod φ.open_baseSet).preimage
    (continuous_proj (FiberBundle.continuous_proj V E))
  open_target := ((τ b).open_baseSet.prod φ.open_baseSet).prod isOpen_univ
  continuousOn_toFun := by
    refine (continuous_proj (FiberBundle.continuous_proj V E)).continuousOn.prodMk
      (continuous_snd.comp_continuousOn
      (φ.continuousOn.comp (continuous_snd.comp_continuousOn ((τ b).continuousOn.comp
        (homeomorph G P V E).continuous.continuousOn fun _ hz ↦ (τ b).mem_source.2 hz.1))
      fun z hz ↦ φ.mem_source.2 ?_))
    rw [proj_snd_trivializationAt_associatedBundle]
    exact hz.2
  continuousOn_invFun := by
    refine (homeomorph G P V E).symm.continuous.comp_continuousOn
      ((τ b).toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_fst.comp continuous_fst |>.continuousOn.prodMk
        (φ.toOpenPartialHomeomorph.continuousOn_symm.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp ↦ φ.mem_target.2 hp.1.2)) fun p hp ↦ (τ b).mem_target.2 hp.1.1)
  baseSet := (τ b).baseSet ×ˢ φ.baseSet
  open_baseSet := (τ b).open_baseSet.prod φ.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

@[simp]
theorem trivialization_baseSet (b : B) (φ : Trivialization V (π V E)) :
    (trivialization G P b φ).baseSet = (trivializationAt G P b).baseSet ×ˢ φ.baseSet := by
  rw [← AssociatedBundle.baseSet_trivializationAt (F := TotalSpace V E)]
  rfl

/-- The chart `TauCeti.BorelBundle.trivialization G P b φ` sends the point `v` of `E y`
over `(x, y)` to `((x, y), φ (g • v))`, where `g` is the coordinate change of `P` from its chart at
`x` to its chart at `b`. -/
theorem trivialization_apply (b : B) (φ : Trivialization V (π V E)) (x : B) (y : Y) (v : E y) :
    trivialization G P b φ ⟨(x, y), v⟩ = ((x, y),
      (φ ⟨y, (trivializationAt G P x).coordChange (trivializationAt G P b) x 1 • v⟩).2) := by
  -- The chart is `φ` applied to the image under `τ` of the point `v` of the fibre over `x`.
  change ((x, y), (φ ((τ b) (homeomorph G P V E ⟨(x, y), v⟩)).2).2) = _
  rw [homeomorph_apply, AssociatedBundle.trivializationAt_apply]
  rfl

/-- The inverse of the chart `TauCeti.BorelBundle.trivialization G P b φ` is the inverse of `φ`
followed by the inverse of the chart of `P ×_G E` at `b`. -/
theorem trivialization_symm_apply (b : B) (φ : Trivialization V (π V E)) (p : (B × Y) × V) :
    (trivialization G P b φ).toOpenPartialHomeomorph.symm p =
      (homeomorph G P V E).symm
        ((trivializationAt (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))
          b).toOpenPartialHomeomorph.symm
            (p.1.1, φ.toOpenPartialHomeomorph.symm (p.1.2, p.2))) :=
  (rfl)

variable (G P V E) in
/-- The Borel construction `P ×_G E → B × Y` is a fibre bundle with model fibre `V`, with the
charts `TauCeti.BorelBundle.trivialization`. -/
instance instFiberBundle : FiberBundle V (BorelBundle G P E) where
  totalSpaceMk_isInducing' z := by
    -- Through the homeomorphism, the fibre over `(b, y)` is the fibre `E y` of the fibre over `b`.
    refine (homeomorph G P V E).isInducing.of_comp_iff.1 ?_
    have h : homeomorph G P V E ∘ TotalSpace.mk z =
        TotalSpace.mk (F := TotalSpace V E) z.1 ∘ (TotalSpace.mk (F := V) z.2 : E z.2 → _) :=
      funext fun v ↦ homeomorph_apply ⟨z, v⟩
    rw [h]
    exact (FiberBundle.totalSpaceMk_isInducing (TotalSpace V E)
      (AssociatedBundle G P (TotalSpace V E)) z.1).comp
        (FiberBundle.totalSpaceMk_isInducing V E z.2)
  trivializationAtlas' :=
    {e | ∃ b, ∃ φ ∈ trivializationAtlas V E, e = trivialization G P b φ}
  trivializationAt' z := trivialization G P z.1 (trivializationAt V E z.2)
  mem_baseSet_trivializationAt' z := by
    rw [trivialization_baseSet]
    exact ⟨mem_baseSet_trivializationAt G P z.1, mem_baseSet_trivializationAt V E z.2⟩
  trivialization_mem_atlas' z := ⟨z.1, _, trivialization_mem_atlas V E z.2, rfl⟩

/-- The atlas of the Borel construction consists of the charts
`TauCeti.BorelBundle.trivialization G P b φ` for `φ` in the atlas of `E`. -/
theorem mem_trivializationAtlas_iff {e : Trivialization V (π V (BorelBundle G P E))} :
    e ∈ trivializationAtlas V (BorelBundle G P E) ↔
      ∃ b, ∃ φ ∈ trivializationAtlas V E, e = trivialization G P b φ :=
  Iff.rfl

instance instMemTrivializationAtlas (b : B) (φ : Trivialization V (π V E))
    [MemTrivializationAtlas φ] : MemTrivializationAtlas (trivialization G P b φ) :=
  ⟨mem_trivializationAtlas_iff.2 ⟨b, φ, MemTrivializationAtlas.out, rfl⟩⟩

/-- The preferred chart of the Borel construction at `(b, y)` is assembled from the preferred
charts of `P ×_G E` at `b` and of `E` at `y`. -/
theorem trivializationAt_eq (z : B × Y) :
    trivializationAt V (BorelBundle G P E) z =
      trivialization G P z.1 (trivializationAt V E z.2) :=
  (rfl)

end BorelBundle

end TauCeti
