/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Algebra.Group.Action.TotalSpace
public import TauCeti.Topology.FiberBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.EulerClass

/-!
# The Borel construction of an equivariant vector bundle

Let `P → B` be a principal `G`-bundle, and let `E → Y` be a vector bundle with model fibre `V` on
which `G` acts by linear maps of each fibre, continuously on the total space, and trivially on
the base `Y`. The bundle `P ×_G E` associated with `P` and the action on the total space of `E`
(`TauCeti.AssociatedBundle G P (TotalSpace V E)`) is a fibre bundle over `B` with fibre `E`. It
also maps to `B × Y` by `[p, v] ↦ (π p, π v)`, and over `(b, y)` the classes `[p, v]` with `p`
over `b` and `v` over `y` form a copy of the fibre `E y`, since `G` maps `E y` to itself. This file
proves that these fibres make `P ×_G E` a vector bundle over `B × Y` with model fibre `V`.

For `P` the universal bundle `EG → BG`, or the finite models `ETₙ → (CPⁿ)^ι` of a torus, this
is the Borel construction `EG ×_G E → BG × Y` of the `G`-vector bundle `E`. When `Y` is a fixed
component of a torus action on a manifold and `E` its normal bundle, the equivariant Thom and
Euler classes of `E` are the Thom and Euler classes of this bundle (Atiyah–Bott, §2).

The bundle is `TauCeti.BorelVectorBundle G P E`, whose fibre over `(b, y)` is `E y`. The point
`v` of `E y` over `(b, y)` stands for the class of `v` in the chart of `P ×_G E` at `b`, that is
`[p, v]` for the point `p` of `P` over `b` with coordinate `1` in the preferred trivialization of
`P` at `b`. The total space carries the topology for which this identification is a homeomorphism
`TauCeti.BorelVectorBundle.homeomorph` onto the total space of `P ×_G E`; it lies over the map
`[p, v] ↦ (π p, π v)` (`TauCeti.BorelVectorBundle.proj_homeomorph_symm_mk`).

**Charts.** Let `τ` be the preferred chart of `P ×_G E` at `b` and `φ` a trivialization of `E`
over `W ⊆ Y`. The chart `τ` acts on the `E`-coordinate of a point over `x` by an element of `G`
(`TauCeti.BorelVectorBundle.trivializationAt_associatedBundle_apply`), which preserves the base
points of `E`. So the composite of `τ` and `φ` is a trivialization of the Borel construction over
the product of the base set of `τ` with `W`
(`TauCeti.BorelVectorBundle.trivialization`). It is linear on fibres because `G` acts linearly
and `φ` is linear, and the coordinate changes between such trivializations are continuous since
`V` is finite-dimensional. Hence `TauCeti.BorelVectorBundle G P E` is a `FiberBundle` and a
`VectorBundle` over `B × Y`.

No local triviality of the action is needed: the charts use any trivialization of `E`, with no
compatibility between the action and the trivialization.

**The Thom pair.** Since `G` acts on the fibres of `E` by additive maps, it preserves the zero
section and its complement `E₀`. So the homeomorphism identifies the Thom pair of the Borel
construction, the total space with the complement of the zero section, with the pair formed by
`P ×_G E` and its subset `P ×_G E₀` of classes `[p, v]` with `v ≠ 0`
(`TauCeti.BorelVectorBundle.thomPairIso`,
`TauCeti.BorelVectorBundle.mk_mem_zeroSectionCompl_iff`), and the zero section with the classes
`[p, 0]` (`TauCeti.BorelVectorBundle.homeomorph_zeroSection`).

## Main definitions

* `TauCeti.BorelVectorBundle G P E`: the Borel construction `P ×_G E → B × Y`, with fibre `E y`
  over `(b, y)`.
* `TauCeti.BorelVectorBundle.homeomorph`: the homeomorphism of its total space with the total
  space of the associated bundle `P ×_G E` over `B`.
* `TauCeti.BorelVectorBundle.trivialization`: the trivialization assembled from the preferred
  chart of `P ×_G E` at a point of `B` and a trivialization of `E`.
* `TauCeti.BorelVectorBundle.thomPairIso`: the Thom pair of the Borel construction is the pair
  `(P ×_G E, P ×_G E₀)`.

## Main results

* `TauCeti.BorelVectorBundle.instFiberBundle`: the Borel construction is a fibre bundle over
  `B × Y` with model fibre `V`.
* `TauCeti.BorelVectorBundle.instVectorBundle`: it is a vector bundle when `E` is one and `V` is
  finite-dimensional over a complete field.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (equivariant Thom and Euler classes of normal bundles of fixed components).
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (`G`-vector bundles).
-/

public section

noncomputable section

open Bundle Set Topology

namespace TauCeti

/-- The **Borel construction** `P ×_G E → B × Y` of a bundle `E → Y` on whose fibres `G` acts:
the bundle over `B × Y` whose fibre over `(b, y)` is `E y`. A point `v` of `E y` over `(b, y)`
stands for the class `[p, v]` in the associated bundle `P ×_G E`, where `p` is the point of `P`
over `b` with coordinate `1` in the preferred trivialization of `P` at `b`; the total space carries
the topology of `P ×_G E` (`TauCeti.BorelVectorBundle.homeomorph`). -/
@[expose]
def BorelVectorBundle (_G : Type*) {B : Type*} (_P : B → Type*) {Y : Type*} (E : Y → Type*)
    (z : B × Y) : Type _ :=
  E z.2

section Construction

variable (G : Type*) [Group G] [TopologicalSpace G]
  {B : Type*} [TopologicalSpace B] (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P]
  {Y : Type*} (V : Type*) (E : Y → Type*) [TopologicalSpace (TotalSpace V E)]

namespace BorelVectorBundle

variable {G P V E}

-- The fibre over `(b, y)` is a type synonym of `E y`, with its structure.
instance instZero [∀ y, Zero (E y)] (z : B × Y) : Zero (BorelVectorBundle G P E z) :=
  inferInstanceAs (Zero (E z.2))

instance instAddCommGroup [∀ y, AddCommGroup (E y)] (z : B × Y) :
    AddCommGroup (BorelVectorBundle G P E z) :=
  inferInstanceAs (AddCommGroup (E z.2))

instance instModule {𝕜 : Type*} [Semiring 𝕜] [∀ y, AddCommGroup (E y)] [∀ y, Module 𝕜 (E y)]
    (z : B × Y) : Module 𝕜 (BorelVectorBundle G P E z) :=
  inferInstanceAs (Module 𝕜 (E z.2))

instance instTopologicalSpace [∀ y, TopologicalSpace (E y)] (z : B × Y) :
    TopologicalSpace (BorelVectorBundle G P E z) :=
  inferInstanceAs (TopologicalSpace (E z.2))

section Topology

variable [∀ y, MulAction G (E y)] [ContinuousSMul G (TotalSpace V E)]

/-- The total space of the Borel construction carries the topology of the associated bundle
`P ×_G E`, through the identification of the point `v` of `E y` over `(b, y)` with the point `v`
of the fibre `E` over `b`. -/
instance instTopologicalSpaceTotalSpace :
    TopologicalSpace (TotalSpace V (BorelVectorBundle G P E)) :=
  TopologicalSpace.induced (fun z ↦
    (⟨z.proj.1, (TotalSpace.mk' V z.proj.2 z.snd : TotalSpace V E)⟩ :
      TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)))) inferInstance

variable (G P V E) in
/-- The homeomorphism of the total space of the Borel construction `P ×_G E → B × Y` with the
total space of the associated bundle `P ×_G E → B`: the point `v` of `E y` over `(b, y)` is the
point `v` of the fibre `E` over `b`. -/
def homeomorph : TotalSpace V (BorelVectorBundle G P E) ≃ₜ
    TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) :=
  Equiv.toHomeomorphOfIsInducing
    { toFun z := ⟨z.proj.1, (TotalSpace.mk' V z.proj.2 z.snd : TotalSpace V E)⟩
      invFun w := ⟨(w.proj, (w.snd : TotalSpace V E).proj), (w.snd : TotalSpace V E).snd⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    ⟨rfl⟩

@[simp]
theorem homeomorph_apply (z : TotalSpace V (BorelVectorBundle G P E)) :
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
theorem homeomorph_proj (z : TotalSpace V (BorelVectorBundle G P E)) :
    ((homeomorph G P V E z).proj, ((homeomorph G P V E z).snd : TotalSpace V E).proj) =
      z.proj :=
  (rfl)

/-- The class `[p, v]` of any point `p` of `P` over `b` and any point `v` of `E` is the point
`g • v` over `(b, π v)`, where `g` is the coordinate of `p` in the preferred trivialization of `P`
at `b`. -/
theorem homeomorph_symm_mk {b : B} (p : P b) (v : TotalSpace V E) :
    (homeomorph G P V E).symm ⟨b, AssociatedBundle.mk G p v⟩ =
      ⟨(b, v.proj), (show E v.proj from (trivializationAt G P b ⟨b, p⟩).2 • v.snd)⟩ := by
  rw [AssociatedBundle.mk_def]
  exact homeomorph_symm_apply _

/-- The class `[p, v]` lies over `(π p, π v)`, for every representative `(p, v)`. -/
theorem proj_homeomorph_symm_mk {b : B} (p : P b) (v : TotalSpace V E) :
    ((homeomorph G P V E).symm ⟨b, AssociatedBundle.mk G p v⟩).proj = (b, v.proj) := by
  rw [homeomorph_symm_mk]

/-! ### The action of the charts of the associated bundle -/

/-- **The charts of `P ×_G E` act by the group.** The preferred chart of the associated bundle
`P ×_G E` at `b` sends the point `w` of the fibre over `x` to `(x, g • w)`, where `g` is the
coordinate change of `P` from its chart at `x` to its chart at `b`. -/
theorem trivializationAt_associatedBundle_apply (b x : B) (w : TotalSpace V E) :
    trivializationAt (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) b ⟨x, w⟩ =
      (x, (trivializationAt G P x).coordChange (trivializationAt G P b) x 1 • w) := by
  rw [AssociatedBundle.trivializationAt_eq_localTriv, FiberBundleCore.localTriv_apply,
    associatedBundleCore_indexAt]
  exact Prod.ext rfl (associatedBundleCore_coordChange (F := TotalSpace V E) x b x w)

/-- The inverse of the preferred chart of `P ×_G E` at `b` sends `(x, w)` to the point `g • w`
of the fibre over `x`, where `g` is the coordinate change of `P` from its chart at `b` to its
chart at `x`. -/
theorem trivializationAt_associatedBundle_symm_apply (b : B) (p : B × TotalSpace V E) :
    (trivializationAt (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))
        b).toOpenPartialHomeomorph.symm p =
      ⟨p.1, (trivializationAt G P b).coordChange (trivializationAt G P p.1) p.1 1 • p.2⟩ := by
  rw [AssociatedBundle.trivializationAt_eq_localTriv, FiberBundleCore.localTriv_symm_apply,
    associatedBundleCore_indexAt]
  exact congrArg (TotalSpace.mk p.1)
    (associatedBundleCore_coordChange (F := TotalSpace V E) b p.1 p.1 p.2)

/-- The preferred chart of `P ×_G E` preserves the base points in `Y`. -/
@[simp]
theorem proj_snd_trivializationAt_associatedBundle (b : B)
    (w : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))) :
    (trivializationAt (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) b w).2.proj =
      (w.snd : TotalSpace V E).proj := by
  obtain ⟨x, w⟩ := w
  -- The chart acts on the `E`-coordinate by an element of `G`, which fixes base points.
  exact congrArg (fun q : B × TotalSpace V E ↦ q.2.proj)
    (trivializationAt_associatedBundle_apply (G := G) (P := P) b x w)

/-- The inverse of the preferred chart of `P ×_G E` preserves the base points in `Y`. -/
@[simp]
theorem proj_snd_trivializationAt_associatedBundle_symm (b : B) (p : B × TotalSpace V E) :
    (((trivializationAt (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))
        b).toOpenPartialHomeomorph.symm p).snd : TotalSpace V E).proj = p.2.proj := by
  -- The inverse chart acts on the `E`-coordinate by an element of `G`, which fixes base points.
  exact congrArg (fun q : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) ↦
    (q.snd : TotalSpace V E).proj) (trivializationAt_associatedBundle_symm_apply b p)

variable [TopologicalSpace Y] [TopologicalSpace V] [∀ y, TopologicalSpace (E y)] [FiberBundle V E]

variable (G P V E) in
/-- The base point in `Y` of a point of `P ×_G E` is continuous: in each chart it is the base
point of the `E`-coordinate. -/
theorem continuous_proj_snd :
    Continuous fun w : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) ↦
      (w.snd : TotalSpace V E).proj := by
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  let τ := trivializationAt (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) w.proj
  have hw : w ∈ τ.source := τ.mem_source.2 (mem_baseSet_trivializationAt _ _ _)
  refine ((FiberBundle.continuous_proj V E).continuousAt.comp
    (continuous_snd.continuousAt.comp (τ.continuousAt hw))).congr ?_
  filter_upwards [τ.open_source.mem_nhds hw] with w' _
  exact proj_snd_trivializationAt_associatedBundle (G := G) (P := P) w.proj w'

/-- The projection of the Borel construction to `B × Y` is continuous. -/
theorem continuous_proj : Continuous (TotalSpace.proj : TotalSpace V (BorelVectorBundle G P E) →
    B × Y) :=
  ((FiberBundle.continuous_proj _ _).prodMk (continuous_proj_snd G P V E)).comp
    (homeomorph G P V E).continuous

/-! ### Charts -/

/-- The preferred chart at `b` of the associated bundle `P ×_G E` over `B`. -/
local notation "τ" b =>
  trivializationAt (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) b

variable (G P) in
/-- **The chart of the Borel construction** over `U × W`, assembled from the preferred chart `τ` of
`P ×_G E` at `b`, with base set `U`, and a trivialization `φ` of `E` over `W`: the point `v` of
`E y` over `(x, y)` goes to `((x, y), φ (τ [v]).2)`. The chart `τ` changes the `E`-coordinate by an
element of `G`, which keeps it over `y`, so `φ` applies to it. -/
def trivialization (b : B) (φ : Trivialization V (π V E)) :
    Trivialization V (π V (BorelVectorBundle G P E)) where
  toFun z := (z.proj, (φ ((τ b) (homeomorph G P V E z)).2).2)
  invFun p := (homeomorph G P V E).symm
    ((τ b).toOpenPartialHomeomorph.symm (p.1.1, φ.toOpenPartialHomeomorph.symm (p.1.2, p.2)))
  source := π V (BorelVectorBundle G P E) ⁻¹' ((τ b).baseSet ×ˢ φ.baseSet)
  target := ((τ b).baseSet ×ˢ φ.baseSet) ×ˢ univ
  map_source' _ hz := ⟨hz, mem_univ _⟩
  map_target' p hp := by
    have hq : (p.1.1, φ.toOpenPartialHomeomorph.symm (p.1.2, p.2)) ∈ (τ b).target :=
      (τ b).mem_target.2 hp.1.1
    refine ⟨(τ b).proj_symm_apply hq ▸ hp.1.1, ?_⟩
    rw [proj_homeomorph_symm, proj_snd_trivializationAt_associatedBundle_symm,
      φ.proj_symm_apply (φ.mem_target.2 hp.1.2)]
    exact hp.1.2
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
    have hproj : ((homeomorph G P V E).symm ((τ b).toOpenPartialHomeomorph.symm
        (p.1.1, φ.toOpenPartialHomeomorph.symm (p.1.2, p.2)))).proj = p.1 := by
      refine Prod.ext ((τ b).proj_symm_apply hq) ?_
      rw [proj_homeomorph_symm, proj_snd_trivializationAt_associatedBundle_symm,
        φ.proj_symm_apply (φ.mem_target.2 hp.1.2)]
    refine Prod.ext hproj ?_
    -- Unfold `toFun` at the image of `invFun`.
    change (φ ((τ b) ((homeomorph G P V E) ((homeomorph G P V E).symm
      ((τ b).toOpenPartialHomeomorph.symm
        (p.1.1, φ.toOpenPartialHomeomorph.symm (p.1.2, p.2)))))).2).2 = p.2
    rw [Homeomorph.apply_symm_apply, (τ b).apply_symm_apply hq,
      φ.apply_symm_apply (φ.mem_target.2 hp.1.2)]
  open_source := ((τ b).open_baseSet.prod φ.open_baseSet).preimage continuous_proj
  open_target := ((τ b).open_baseSet.prod φ.open_baseSet).prod isOpen_univ
  continuousOn_toFun := by
    refine continuous_proj.continuousOn.prodMk (continuous_snd.comp_continuousOn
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

/-- The chart `TauCeti.BorelVectorBundle.trivialization G P b φ` sends the point `v` of `E y`
over `(x, y)` to `((x, y), φ (g • v))`, where `g` is the coordinate change of `P` from its chart at
`x` to its chart at `b`. -/
theorem trivialization_apply (b : B) (φ : Trivialization V (π V E)) (x : B) (y : Y)
    (v : BorelVectorBundle G P E (x, y)) :
    trivialization G P b φ ⟨(x, y), v⟩ = ((x, y), (φ ⟨y,
      (trivializationAt G P x).coordChange (trivializationAt G P b) x 1 •
        (show E y from v)⟩).2) := by
  -- The chart is `φ` applied to the image under `τ` of the point `v` of the fibre over `x`.
  change ((x, y), (φ ((τ b) (homeomorph G P V E ⟨(x, y), v⟩)).2).2) = _
  rw [homeomorph_apply, trivializationAt_associatedBundle_apply]
  rfl

variable (G P V E) in
/-- The Borel construction `P ×_G E → B × Y` is a fibre bundle with model fibre `V`, with the
charts `TauCeti.BorelVectorBundle.trivialization`. -/
instance instFiberBundle : FiberBundle V (BorelVectorBundle G P E) where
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

end Topology

/-! ### The vector bundle structure -/

section Vector

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace Y] [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] [∀ y, AddCommGroup (E y)] [∀ y, Module 𝕜 (E y)]
  [∀ y, TopologicalSpace (E y)] [FiberBundle V E]
  [∀ y, DistribMulAction G (E y)] [∀ y, SMulCommClass G 𝕜 (E y)]
  [ContinuousSMul G (TotalSpace V E)]

/-- The chart `TauCeti.BorelVectorBundle.trivialization G P b φ` is linear on fibres when `φ` is:
on the fibre over `(x, y)` it is `φ` composed with the linear action of an element of `G`. -/
instance isLinear_trivialization (b : B) (φ : Trivialization V (π V E)) [φ.IsLinear 𝕜] :
    (trivialization G P b φ).IsLinear 𝕜 where
  linear z hz := by
    obtain ⟨x, y⟩ := z
    have hφ := φ.linear 𝕜 hz.2
    set g := (trivializationAt G P x).coordChange (trivializationAt G P b) x 1
    refine ⟨fun v w ↦ ?_, fun c v ↦ ?_⟩ <;> simp only [trivialization_apply]
    · exact (congrArg (fun u : E y ↦ (φ ⟨y, u⟩).2) (smul_add (A := E y) g v w)).trans
        (hφ.map_add _ _)
    · exact (congrArg (fun u : E y ↦ (φ ⟨y, u⟩).2) (smul_comm (α := E y) g c v)).trans
        (hφ.map_smul c _)

variable (𝕜 G P V E) in
/-- **The Borel construction is a vector bundle.** If `G` acts linearly on the fibres of a vector
bundle `E → Y` over a complete field, with finite-dimensional model fibre `V`, continuously on its
total space, then the Borel construction `P ×_G E → B × Y` is a vector bundle with model fibre
`V`. -/
instance instVectorBundle [CompleteSpace 𝕜] [FiniteDimensional 𝕜 V] [VectorBundle 𝕜 V E] :
    VectorBundle 𝕜 V (BorelVectorBundle G P E) where
  trivialization_linear' e he := by
    obtain ⟨b, φ, hφ, rfl⟩ := he.out
    have : MemTrivializationAtlas φ := ⟨hφ⟩
    infer_instance
  continuousOn_coordChange' e e' he he' := by
    obtain ⟨b, φ, hφ, rfl⟩ := he.out
    obtain ⟨b', φ', hφ', rfl⟩ := he'.out
    have : MemTrivializationAtlas φ := ⟨hφ⟩
    have : MemTrivializationAtlas φ' := ⟨hφ'⟩
    -- In finite dimension, continuity of the coordinate changes is continuity of their values.
    refine continuousOn_clm_apply.2 fun v ↦ ?_
    set e := trivialization G P b φ
    set e' := trivialization G P b' φ'
    have h₁ : MapsTo (fun z ↦ (z, v)) (e.baseSet ∩ e'.baseSet) e.target :=
      fun z hz ↦ e.mem_target.2 hz.1
    have h₂ : MapsTo (fun z ↦ e.toOpenPartialHomeomorph.symm (z, v)) (e.baseSet ∩ e'.baseSet)
        e'.source := fun z hz ↦ e'.mem_source.2 ((e.proj_symm_apply (h₁ hz)).symm ▸ hz.2)
    refine (continuous_snd.comp_continuousOn (e'.continuousOn.comp
      (e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuousOn_id.prodMk continuousOn_const) h₁) h₂)).congr fun z hz ↦ ?_
    exact e.coordChangeL_apply' e' hz v

end Vector

end BorelVectorBundle

end Construction

/-! ### The Thom pair -/

section ThomPair

universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
  {B : Type u} [TopologicalSpace B] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P]
  {Y : Type u} {V : Type*} {E : Y → Type u} [TopologicalSpace (TotalSpace V E)]
  [∀ y, AddMonoid (E y)] [∀ y, DistribMulAction G (E y)] [ContinuousSMul G (TotalSpace V E)]

namespace BorelVectorBundle

/-- The class `[p, v]` lies in `P ×_G E₀` if and only if `v ≠ 0`, for every representative
`(p, v)`: the action of `G` preserves the zero section and its complement `E₀`. -/
theorem mk_mem_zeroSectionCompl_iff {b : B} (p : P b) (v : TotalSpace V E) :
    (AssociatedBundle.mk G p v : TotalSpace V E) ∈ zeroSectionCompl V E ↔ v.snd ≠ 0 := by
  rw [AssociatedBundle.mk_def]
  exact (mem_zeroSectionCompl (F := V) (E := E)
    (v := (trivializationAt G P b ⟨b, p⟩).2 • v)).trans (smul_ne_zero_iff_ne _)

variable (G P V E) in
/-- **The Thom pair of the Borel construction** `P ×_G E → B × Y` is the Borel construction of the
Thom pair `(E, E₀)` of `E`: the pair formed by the total space of `P ×_G E` and its subset
`P ×_G E₀` of classes `[p, v]` with `v ≠ 0`. The subset is given by the preferred coordinates, and
`mk_mem_zeroSectionCompl_iff` describes it by arbitrary representatives. -/
def thomPairIso : thomPair V (BorelVectorBundle G P E) ≅
    TopPair.ofSubset (X := TopCat.of
      (TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))))
      {w | (w.snd : TotalSpace V E) ∈ zeroSectionCompl V E} :=
  TopPair.ofSubsetIso (homeomorph G P V E) fun z ↦
    mem_zeroSectionCompl.trans (mem_zeroSectionCompl (F := V) (E := E)
      (v := TotalSpace.mk' V z.proj.2 z.snd)).symm

@[simp]
theorem thomPairIso_hom_fst_apply (z : TotalSpace V (BorelVectorBundle G P E)) :
    TopPair.Hom.fst (thomPairIso G P V E).hom z = homeomorph G P V E z := by
  simp only [thomPairIso, TopPair.ofSubsetIso_hom]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of (TotalSpace V (BorelVectorBundle G P E)))
    (B := zeroSectionCompl V (BorelVectorBundle G P E)) _ _ z

@[simp]
theorem thomPairIso_inv_fst_apply
    (w : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))) :
    TopPair.Hom.fst (thomPairIso G P V E).inv w = (homeomorph G P V E).symm w := by
  simp only [thomPairIso, TopPair.ofSubsetIso_inv]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of
    (TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))))
    (B := {w | (w.snd : TotalSpace V E) ∈ zeroSectionCompl V E}) _ _ w

/-- The zero section of the Borel construction is the Borel construction of the zero section of
`E`: the zero vector over `(b, y)` is the class `[p, 0_y]`, for every point `p` of `P` over `b`. -/
theorem homeomorph_zeroSection {b : B} (p : P b) (y : Y) :
    homeomorph G P V E (zeroSection V (BorelVectorBundle G P E) (b, y)) =
      ⟨b, AssociatedBundle.mk G p (zeroSection V E y)⟩ := by
  rw [← Homeomorph.eq_symm_apply, homeomorph_symm_mk]
  exact congrArg (TotalSpace.mk (b, y)) (smul_zero (A := E y) _).symm

end BorelVectorBundle

end ThomPair

end TauCeti
