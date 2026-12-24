/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.LocalAtTarget

/-!
# Interiors and fibres in product spaces

A subset of a product has empty interior if its vertical fibres over a dense set of base
points have empty interior. This lets fibrewise empty-interior results apply to subsets of
arbitrary topological products, without countability, separation, or finite-dimensionality
assumptions on either factor.
In particular, graphs with values in a space without isolated points have empty interior.
The interior of the preimage of a set under a projection is the preimage of its interior
(`TauCeti.interior_preimage_fst`, `TauCeti.interior_preimage_snd`), so the vertical and
horizontal lines through non-isolated points have empty interior.

The file also records the underlying function of the homeomorphism between functions on a
sum type and pairs of functions, identifies a disjoint union of copies of one space, indexed by
a discrete space, with a product (`Homeomorph.sigmaEquivProd`), bundles a family of fibre
homeomorphisms into a homeomorphism of sigma types (`Homeomorph.sigmaCongrRight`), and splits a
subspace of a disjoint union into its parts in the two summands (`Homeomorph.subtypeSum`).
Gluing two closed pieces covering a space by inclusion is a quotient map
(`TauCeti.isQuotientMap_sumElim_subtypeVal`), and that gluing map is injective off the preimage of
any set containing the intersection (`TauCeti.injOn_sumElim_subtypeVal_compl_preimage`).

Finally, a function on a product that is eventually constant near a point has eventually constant
slices through that point (`Filter.EventuallyEq.prodMk_right_nhds`,
`Filter.EventuallyEq.prodMk_left_nhds`). If `g` has a cluster point `b` along a filter along
which `f` tends to `a`, then `(a, b)` is a cluster point of `t ↦ (f t, g t)`
(`MapClusterPt.prodMk_of_tendsto`). A map on `α × β`, with `α` linearly ordered, that is
equal to `(s, t) ↦ g t` on a closed half-space `s ≤ a` or `s ≥ a` agrees with it near every point
of the open half-space (`TauCeti.eventuallyEq_comp_snd_of_lt`,
`TauCeti.eventuallyEq_comp_snd_of_gt`). A function on a product that is continuous at every
point of the graph of a map over a set, where the map is continuous, restricts to a continuous map
on that graph (`TauCeti.continuousOn_comp_prodMk_of_continuousAt`,
`TauCeti.continuous_comp_prodMk_of_continuousAt`). The slice `t ↦ G (c, t)` of a jointly
continuous family `G : P × S → X → Z` is jointly continuous (`TauCeti.continuous_uncurry_of_eq`).
Pairing with a fixed point `x` sends a filter `l` to `𝓝 x ×ˢ l`
(`TauCeti.tendsto_prodMk_right_nhds`). A map of `X × Y` continuous on
`univ ×ˢ S` and sending it into `univ ×ˢ S'` restricts to a continuous map `X × S → X' × S'`
(`ContinuousOn.continuous_restrict_univ_prod`). If a family `g i` tends jointly to a filter `la`
near `z` along a filter `l`, then each member of `la` receives a common open neighbourhood of `z`
under `g i` for all `i` eventually along `l` (`Filter.Tendsto.exists_isOpen_eventually_mapsTo`).
-/

public section

open Filter Set Topology

/-- The sum-to-product homeomorphism has the same underlying function as the corresponding
coordinate equivalence. -/
theorem Homeomorph.coe_sumArrowHomeomorphProdArrow {X ι ι' : Type*} [TopologicalSpace X] :
    ⇑(sumArrowHomeomorphProdArrow (X := X) (ι := ι) (ι' := ι')) =
      ⇑(Equiv.sumArrowEquivProdArrow ι ι' X) := (rfl)

/-- A disjoint union of copies of `X` indexed by a discrete space `ι` is homeomorphic to the
product `ι × X`. -/
def Homeomorph.sigmaEquivProd (ι X : Type*) [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] : (Σ _ : ι, X) ≃ₜ ι × X where
  toEquiv := Equiv.sigmaEquivProd ι X
  continuous_toFun := continuous_sigma fun i ↦ Continuous.prodMk_right i
  continuous_invFun := continuous_prod_of_discrete_left.2 fun i ↦
    continuous_sigmaMk (σ := fun _ : ι ↦ X) (i := i)

/-- `Homeomorph.sigmaEquivProd` sends the point `x` of the copy of index `i` to `(i, x)`. -/
@[simp]
theorem Homeomorph.sigmaEquivProd_apply {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (p : Σ _ : ι, X) : Homeomorph.sigmaEquivProd ι X p = (p.1, p.2) :=
  (rfl)

/-- The inverse of `Homeomorph.sigmaEquivProd` sends `(i, x)` to the point `x` of the copy of
index `i`. -/
@[simp]
theorem Homeomorph.sigmaEquivProd_symm_apply {ι X : Type*} [TopologicalSpace ι]
    [DiscreteTopology ι] [TopologicalSpace X] (p : ι × X) :
    (Homeomorph.sigmaEquivProd ι X).symm p = ⟨p.1, p.2⟩ :=
  (rfl)

/-- A family of homeomorphisms `∀ a, β₁ a ≃ₜ β₂ a` induces a homeomorphism between
`Σ a, β₁ a` and `Σ a, β₂ a`. -/
def Homeomorph.sigmaCongrRight {α : Type*} {β₁ β₂ : α → Type*}
    [∀ a, TopologicalSpace (β₁ a)] [∀ a, TopologicalSpace (β₂ a)]
    (F : ∀ a, β₁ a ≃ₜ β₂ a) : (Σ a, β₁ a) ≃ₜ Σ a, β₂ a where
  toEquiv := Equiv.sigmaCongrRight fun a ↦ (F a).toEquiv
  continuous_toFun := Continuous.sigma_map (f₁ := id) fun a ↦ (F a).continuous
  continuous_invFun := Continuous.sigma_map (f₁ := id) fun a ↦ (F a).symm.continuous

/-- The underlying equivalence of `Homeomorph.sigmaCongrRight F` is `Equiv.sigmaCongrRight` of
the underlying equivalences. -/
@[simp]
theorem Homeomorph.sigmaCongrRight_toEquiv {α : Type*} {β₁ β₂ : α → Type*}
    [∀ a, TopologicalSpace (β₁ a)] [∀ a, TopologicalSpace (β₂ a)]
    (F : ∀ a, β₁ a ≃ₜ β₂ a) :
    (Homeomorph.sigmaCongrRight F).toEquiv = Equiv.sigmaCongrRight fun a ↦ (F a).toEquiv :=
  (rfl)

/-- `Homeomorph.sigmaCongrRight F` applies `F a` on each summand `a`. -/
@[simp]
theorem Homeomorph.sigmaCongrRight_apply {α : Type*} {β₁ β₂ : α → Type*}
    [∀ a, TopologicalSpace (β₁ a)] [∀ a, TopologicalSpace (β₂ a)]
    (F : ∀ a, β₁ a ≃ₜ β₂ a) (p : Σ a, β₁ a) :
    Homeomorph.sigmaCongrRight F p = ⟨p.1, F p.1 p.2⟩ :=
  (rfl)

/-- Bundled `Homeomorph.sigmaCongrRight` of identity homeomorphisms is the identity. -/
@[simp]
theorem Homeomorph.sigmaCongrRight_refl {α : Type*} {β : α → Type*}
    [∀ a, TopologicalSpace (β a)] :
    (Homeomorph.sigmaCongrRight fun a ↦ Homeomorph.refl (β a)) =
      Homeomorph.refl (Σ a, β a) :=
  Homeomorph.ext fun p ↦ by simp

/-- The inverse of `Homeomorph.sigmaCongrRight F` is `Homeomorph.sigmaCongrRight` of the
componentwise inverses. -/
@[simp]
theorem Homeomorph.sigmaCongrRight_symm {α : Type*} {β₁ β₂ : α → Type*}
    [∀ a, TopologicalSpace (β₁ a)] [∀ a, TopologicalSpace (β₂ a)]
    (F : ∀ a, β₁ a ≃ₜ β₂ a) :
    (Homeomorph.sigmaCongrRight F).symm = Homeomorph.sigmaCongrRight fun a ↦ (F a).symm :=
  Homeomorph.ext fun _ ↦ rfl

/-- Composing two `Homeomorph.sigmaCongrRight` homeomorphisms composes the component
homeomorphisms. -/
@[simp]
theorem Homeomorph.sigmaCongrRight_trans {α : Type*} {β₁ β₂ β₃ : α → Type*}
    [∀ a, TopologicalSpace (β₁ a)] [∀ a, TopologicalSpace (β₂ a)]
    [∀ a, TopologicalSpace (β₃ a)]
    (F : ∀ a, β₁ a ≃ₜ β₂ a) (G : ∀ a, β₂ a ≃ₜ β₃ a) :
    (Homeomorph.sigmaCongrRight F).trans (Homeomorph.sigmaCongrRight G) =
      Homeomorph.sigmaCongrRight fun a ↦ (F a).trans (G a) :=
  Homeomorph.ext fun p ↦ by simp

/-- A subspace of a disjoint union `X ⊕ Y` is homeomorphic to the disjoint union of its parts in
`X` and in `Y`: `Equiv.subtypeSum` as a homeomorphism. -/
def Homeomorph.subtypeSum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X ⊕ Y → Prop} : {z // p z} ≃ₜ {x // p (.inl x)} ⊕ {y // p (.inr y)} :=
  -- Each summand is included by an open embedding, since `X` and `Y` are open in `X ⊕ Y`.
  have hinl : IsOpenEmbedding (Subtype.map Sum.inl fun _ ↦ id : {x // p (.inl x)} → {z // p z}) :=
    IsOpenEmbedding.inl.restrictPreimage {z | p z}
  have hinr : IsOpenEmbedding (Subtype.map Sum.inr fun _ ↦ id : {y // p (.inr y)} → {z // p z}) :=
    IsOpenEmbedding.inr.restrictPreimage {z | p z}
  -- The inverse of `Equiv.subtypeSum` is, by its definition, the map that includes `x` and `y` as
  -- `⟨.inl x.val, _⟩` and `⟨.inr y.val, _⟩`, so the `rfl`s below unfold `Equiv.subtypeSum`, which
  -- has no evaluation lemmas in Mathlib.
  (Equiv.subtypeSum.symm.toHomeomorphOfIsInducing <| by
    convert (hinl.sumElim hinr ?_).isInducing using 1
    · ext (x | y) <;> rfl
    · convert Equiv.subtypeSum.symm.injective using 1
      ext (x | y) <;> rfl).symm

@[simp]
theorem Homeomorph.subtypeSum_apply_inl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X ⊕ Y → Prop} (x : X) (h : p (.inl x)) :
    Homeomorph.subtypeSum (p := p) ⟨.inl x, h⟩ = .inl ⟨x, h⟩ :=
  (rfl)

@[simp]
theorem Homeomorph.subtypeSum_apply_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X ⊕ Y → Prop} (y : Y) (h : p (.inr y)) :
    Homeomorph.subtypeSum (p := p) ⟨.inr y, h⟩ = .inr ⟨y, h⟩ :=
  (rfl)

@[simp]
theorem Homeomorph.subtypeSum_symm_apply_inl {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {p : X ⊕ Y → Prop} (x : {x // p (.inl x)}) :
    (Homeomorph.subtypeSum (p := p)).symm (.inl x) = ⟨.inl x.val, x.property⟩ :=
  (rfl)

@[simp]
theorem Homeomorph.subtypeSum_symm_apply_inr {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {p : X ⊕ Y → Prop} (y : {y // p (.inr y)}) :
    (Homeomorph.subtypeSum (p := p)).symm (.inr y) = ⟨.inr y.val, y.property⟩ :=
  (rfl)

/-- The underlying equivalence of `Homeomorph.subtypeSum` is `Equiv.subtypeSum`. -/
@[simp]
theorem Homeomorph.toEquiv_subtypeSum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X ⊕ Y → Prop} :
    (Homeomorph.subtypeSum (p := p)).toEquiv = Equiv.subtypeSum :=
  (rfl)

/-- If `f` is eventually constant near `(x, y)`, then its slice `y' ↦ f (x, y')` is eventually
equal to `f (x, y)` near `y`. -/
theorem Filter.EventuallyEq.prodMk_right_nhds {X Y A : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X × Y → A} {x : X} {y : Y} {a : A} (h : f =ᶠ[𝓝 (x, y)] fun _ ↦ a) :
    (fun y' ↦ f (x, y')) =ᶠ[𝓝 y] fun _ ↦ f (x, y) := by
  rw [h.self_of_nhds]
  exact h.comp_tendsto ((Continuous.prodMk_right x).tendsto y)

/-- If `f` is eventually constant near `(x, y)`, then its slice `x' ↦ f (x', y)` is eventually
equal to `f (x, y)` near `x`. -/
theorem Filter.EventuallyEq.prodMk_left_nhds {X Y A : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X × Y → A} {x : X} {y : Y} {a : A} (h : f =ᶠ[𝓝 (x, y)] fun _ ↦ a) :
    (fun x' ↦ f (x', y)) =ᶠ[𝓝 x] fun _ ↦ f (x, y) := by
  rw [h.self_of_nhds]
  exact h.comp_tendsto ((Continuous.prodMk_left y).tendsto x)

/-- If `g` has a cluster point `b` along `l` and `f` tends to `a` along `l`, then `(a, b)` is a
cluster point of `t ↦ (f t, g t)` along `l`. -/
theorem MapClusterPt.prodMk_of_tendsto {α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter α} {f : α → X} {g : α → Y} {a : X} {b : Y} (hg : MapClusterPt b l g)
    (hf : Tendsto f l (𝓝 a)) : MapClusterPt (a, b) l fun t ↦ (f t, g t) := by
  refine mapClusterPt_iff_frequently.2 fun s hs ↦ ?_
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 hs
  exact ((mapClusterPt_iff_frequently.1 hg W hW).and_eventually (hf hU)).mono
    fun t ht ↦ hUW ⟨ht.2, ht.1⟩

/-- A map `f : X × Y → X' × Y'` that is continuous on `univ ×ˢ S` and sends it into
`univ ×ˢ S'` restricts to a continuous map `X × S → X' × S'`. -/
theorem ContinuousOn.continuous_restrict_univ_prod {X Y X' Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'] {S : Set Y} {S' : Set Y'}
    {f : X × Y → X' × Y'} (hf : ContinuousOn f (univ ×ˢ S))
    (hmaps : ∀ x : X × S, (f (x.1, x.2)).2 ∈ S') :
    Continuous fun x : X × S ↦ ((f (x.1, x.2)).1, (⟨(f (x.1, x.2)).2, hmaps x⟩ : S')) := by
  have h := hf.comp_continuous (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    fun x ↦ ⟨mem_univ _, x.2.property⟩
  exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).subtype_mk hmaps)

/-- If `g i : Z → A` tends jointly to a filter `la` at `z` along the filter `l` on the indices,
then every set `s ∈ la` receives a common open neighbourhood `O` of `z` under `g i`, for all `i`
eventually along `l`. -/
theorem Filter.Tendsto.exists_isOpen_eventually_mapsTo {κ Z A : Type*} [TopologicalSpace Z]
    {l : Filter κ} {z : Z} {g : κ → Z → A} {la : Filter A}
    (hg : Tendsto (fun x : κ × Z ↦ g x.1 x.2) (l ×ˢ 𝓝 z) la) {s : Set A} (hs : s ∈ la) :
    ∃ O : Set Z, IsOpen O ∧ z ∈ O ∧ ∀ᶠ i in l, MapsTo (g i) O s := by
  obtain ⟨J, hJ, O', hO', hJO⟩ := mem_prod_iff.1 (hg hs)
  obtain ⟨O, hOO, hOo, hzO⟩ := mem_nhds_iff.1 hO'
  exact ⟨O, hOo, hzO, mem_of_superset hJ fun i hi v hv ↦ hJO (mk_mem_prod hi (hOO hv))⟩

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pairing with a fixed point `x` sends a filter `l` to `𝓝 x ×ˢ l`: the map `a ↦ (x, a)` tends
to `𝓝 x ×ˢ l` along `l`. -/
theorem tendsto_prodMk_right_nhds {α : Type*} (x : X) {l : Filter α} :
    Tendsto (fun a : α ↦ (x, a)) l (𝓝 x ×ˢ l) :=
  tendsto_const_nhds.prodMk tendsto_id

/-- If `F` is continuous at every point `(x, u x)` with `x ∈ s` and `u` is continuous on `s`,
then `x ↦ F (x, u x)` is continuous on `s`. -/
theorem continuousOn_comp_prodMk_of_continuousAt {Z : Type*} [TopologicalSpace Z]
    {F : X × Y → Z} {u : X → Y} {s : Set X} (hF : ∀ x ∈ s, ContinuousAt F (x, u x))
    (hu : ContinuousOn u s) : ContinuousOn (fun x ↦ F (x, u x)) s :=
  fun x hx ↦ (hF x hx).comp₂_continuousWithinAt continuousWithinAt_id (hu x hx)

/-- If `F` is continuous at every point `(x, u x)` of the graph of a continuous map `u`, then
`x ↦ F (x, u x)` is continuous. -/
theorem continuous_comp_prodMk_of_continuousAt {Z : Type*} [TopologicalSpace Z] {F : X × Y → Z}
    {u : X → Y} (hF : ∀ x, ContinuousAt F (x, u x)) (hu : Continuous u) :
    Continuous fun x ↦ F (x, u x) :=
  continuousOn_univ.1 <|
    continuousOn_comp_prodMk_of_continuousAt (fun x _ ↦ hF x) hu.continuousOn

/-- **The slices of a jointly continuous family are jointly continuous.** If the family
`G : P × S → X → Z` is jointly continuous and its slice at `c : P` is `H`, that is
`G (c, t) = H t` for every `t`, then `H` is jointly continuous. -/
theorem continuous_uncurry_of_eq {P S Z : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [TopologicalSpace Z] {G : P × S → X → Z} {H : S → X → Z} {c : P}
    (hG : Continuous (Function.uncurry G)) (hc : ∀ t, G (c, t) = H t) :
    Continuous (Function.uncurry H) := by
  have h : Function.uncurry H = fun p : S × X ↦ Function.uncurry G ((c, p.1), p.2) :=
    funext fun ⟨t, x⟩ ↦ by simp [hc]
  rw [h]
  exact hG.comp (by fun_prop)

/-- If `f (s, t) = g t` for `s ≤ a`, then `f` agrees with `(s, t) ↦ g t` near every point with
`s < a`. -/
theorem eventuallyEq_comp_snd_of_lt {α E : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] {f : α × Y → E} {g : Y → E} {a : α}
    (h : ∀ s ≤ a, ∀ t, f (s, t) = g t) {z : α × Y} (hz : z.1 < a) :
    f =ᶠ[𝓝 z] fun w ↦ g w.2 :=
  Filter.eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds
    (show z ∈ {w : α × Y | w.1 < a} from hz)) fun w hw ↦ h w.1 (le_of_lt hw) w.2

/-- If `f (s, t) = g t` for `s ≥ a`, then `f` agrees with `(s, t) ↦ g t` near every point with
`s > a`. -/
theorem eventuallyEq_comp_snd_of_gt {α E : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] {f : α × Y → E} {g : Y → E} {a : α}
    (h : ∀ s, a ≤ s → ∀ t, f (s, t) = g t) {z : α × Y} (hz : a < z.1) :
    f =ᶠ[𝓝 z] fun w ↦ g w.2 :=
  Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds
    (show z ∈ {w : α × Y | a < w.1} from hz)) fun w hw ↦ h w.1 (le_of_lt hw) w.2

/-- A subset of a product has empty interior if its vertical fibres over a dense set of base
points have empty interior. -/
theorem interior_eq_empty_of_dense_setOf_interior_preimage_prodMk_eq_empty {s : Set (X × Y)}
    (hs : Dense {x | interior (Prod.mk x ⁻¹' s) = ∅}) : interior s = ∅ := by
  by_contra h
  obtain ⟨_, hx, ⟨x, y⟩, hxy, rfl⟩ := hs.exists_mem_open (isOpenMap_fst _ isOpen_interior)
    ((ne_empty_iff_nonempty.mp h).image _)
  exact hx.le (preimage_interior_subset_interior_preimage (Continuous.prodMk_right x) hxy)

/-- A subset of a product has empty interior if every vertical fibre has empty interior. -/
theorem interior_eq_empty_of_forall_interior_preimage_prodMk_eq_empty {s : Set (X × Y)}
    (hs : ∀ x, interior (Prod.mk x ⁻¹' s) = ∅) : interior s = ∅ :=
  interior_eq_empty_of_dense_setOf_interior_preimage_prodMk_eq_empty <| by simp [hs]

/-- A graph with values in a space without isolated points has empty interior, even when
neither the function nor its domain is open or continuous. -/
@[simp]
theorem _root_.Set.interior_graphOn [∀ y : Y, NeBot (𝓝[≠] y)] (s : Set X) (f : X → Y) :
    interior (s.graphOn f) = ∅ := by
  refine interior_eq_empty_of_forall_interior_preimage_prodMk_eq_empty fun x ↦ ?_
  have hsub : Prod.mk x ⁻¹' s.graphOn f ⊆ {f x} := fun y hy ↦ (mem_graphOn.mp hy).2.symm
  simpa using interior_mono hsub

/-- The interior of the preimage of a set under the first projection is the preimage of its
interior. -/
theorem interior_preimage_fst (s : Set X) :
    interior (Prod.fst ⁻¹' s : Set (X × Y)) = Prod.fst ⁻¹' interior s :=
  (isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst s).symm

/-- The interior of the preimage of a set under the second projection is the preimage of its
interior. -/
theorem interior_preimage_snd (s : Set Y) :
    interior (Prod.snd ⁻¹' s : Set (X × Y)) = Prod.snd ⁻¹' interior s :=
  (isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd s).symm

/-- A vertical line `{x} × Y` through a non-isolated point `x` has empty interior. -/
theorem interior_preimage_fst_singleton (x : X) [NeBot (𝓝[≠] x)] :
    interior (Prod.fst ⁻¹' {x} : Set (X × Y)) = ∅ := by
  rw [interior_preimage_fst, interior_singleton, preimage_empty]

/-- A horizontal line `X × {y}` through a non-isolated point `y` has empty interior. -/
theorem interior_preimage_snd_singleton (y : Y) [NeBot (𝓝[≠] y)] :
    interior (Prod.snd ⁻¹' {y} : Set (X × Y)) = ∅ := by
  rw [interior_preimage_snd, interior_singleton, preimage_empty]

end TauCeti

namespace TauCeti

/-- **Gluing two closed pieces by inclusion is a quotient map.** If `A` and `B` are closed subsets
of `X` covering `X`, then `Sum.elim Subtype.val Subtype.val : A ⊕ B → X` is a quotient map. -/
theorem isQuotientMap_sumElim_subtypeVal {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hcover : ∀ x : X, x ∈ A ∨ x ∈ B) :
    IsQuotientMap (Sum.elim (Subtype.val : A → X) (Subtype.val : B → X)) := by
  have hcont : Continuous (Sum.elim (Subtype.val : A → X) (Subtype.val : B → X)) :=
    continuous_sumElim.mpr ⟨continuous_subtypeVal, continuous_subtypeVal⟩
  have hsurj : Function.Surjective
      (Sum.elim (Subtype.val : A → X) (Subtype.val : B → X)) := by
    intro x
    rcases hcover x with hx | hx
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  have hclosed : IsClosedMap (Sum.elim (Subtype.val : A → X) (Subtype.val : B → X)) :=
    hA.isClosedMap_subtypeVal.sumElim hB.isClosedMap_subtypeVal
  exact hclosed.isQuotientMap hcont hsurj

/-- If `S` contains `A ∩ B`, then the inclusion map `Sum.elim Subtype.val Subtype.val : A ⊕ B → X`
is injective away from the preimage of `S`: points of the two pieces map to the same point only
when they both lie over `A ∩ B ⊆ S`. -/
theorem injOn_sumElim_subtypeVal_compl_preimage {X : Type*} {A B S : Set X} (hAB : A ∩ B ⊆ S) :
    Set.InjOn (Sum.elim (Subtype.val : A → X) (Subtype.val : B → X))
      (Sum.elim (Subtype.val : A → X) (Subtype.val : B → X) ⁻¹' S)ᶜ := by
  intro y₁ hy₁ y₂ _ hq
  have hq' : Sum.elim (Subtype.val : A → X) (Subtype.val : B → X) y₁ =
      Sum.elim (Subtype.val : A → X) (Subtype.val : B → X) y₂ := hq
  have hy₁' : Sum.elim (Subtype.val : A → X) (Subtype.val : B → X) y₁ ∉ S := hy₁
  cases y₁ with
  | inl p₁ =>
    simp only [Sum.elim_inl] at hq' hy₁'
    cases y₂ with
    | inl p₂ =>
      simp only [Sum.elim_inl] at hq'
      exact congrArg Sum.inl (Subtype.ext hq')
    | inr p₂ =>
      simp only [Sum.elim_inr] at hq'
      exact absurd (hAB ⟨p₁.property, hq'.symm ▸ p₂.property⟩) hy₁'
  | inr p₁ =>
    simp only [Sum.elim_inr] at hq' hy₁'
    cases y₂ with
    | inl p₂ =>
      simp only [Sum.elim_inl] at hq'
      exact absurd (hAB ⟨hq'.symm ▸ p₂.property, p₁.property⟩) hy₁'
    | inr p₂ =>
      simp only [Sum.elim_inr] at hq'
      exact congrArg Sum.inr (Subtype.ext hq')

end TauCeti
