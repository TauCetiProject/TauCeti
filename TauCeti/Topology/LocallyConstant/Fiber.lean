/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Sets.Clopens

/-!
# Fibers of a locally constant function as clopen sets

The fibers `f⁻¹{a}` of a locally constant function `f : X → α` are clopen
(`IsLocallyConstant.isClopen_fiber`). Because these open fibers cover `X`, a map out of `X` is
continuous if and only if its restriction to each fiber is continuous
(`IsLocallyConstant.continuous_iff`), and likewise for joint fibers of two locally constant
functions (`IsLocallyConstant.continuous_iff₂`) and for maps into a sigma space landing in each
corresponding summand (`IsLocallyConstant.continuous_iff_of_eq_sigmaMk`).

For any family of subsets, a locally constant choice of an index containing each point exists
exactly when the projection from the disjoint union has a continuous section
(`TauCeti.exists_isLocallyConstant_index_iff_exists_continuous_section`).

This file also packages the fibers of `f : LocallyConstant X α` as elements of `Clopens X`
(`LocallyConstant.fiberClopens`). They are pairwise disjoint (`pairwise_disjoint_fiberClopens`),
their underlying open sets `(f.fiberClopens a).toOpens` can index restrictions of sheaves and cover
`X` (`iSup_toOpens_fiberClopens`, and `iSup_toOpens_fiberClopens_apply` for the fibers over the
values of `f` only), on a compact space the fibers over the finite range cover `X`
(`finset_sup_fiberClopens`, and without compactness for any finite superset of the range via
`finset_sup_fiberClopens_of_forall_mem`), and their preimages under a continuous map `g` are the
fibers of `f ∘ g` (`LocallyConstant.comap_toOpens_fiberClopens`,
`LocallyConstant.preimage_fiberClopens`). For a locally constant function `f` on an open `U` of
`X`, `LocallyConstant.fiberOpen f y` is the fiber over `y` as an open subset of `X`
(`LocallyConstant.mem_fiberOpen_iff`); these fibers lie in `U` and cover it
(`LocallyConstant.fiberOpen_le`, `LocallyConstant.mem_fiberOpen`).

For distinct values `a` and `b`, any clopen set with decidable membership is the fiber over `a`
of a locally constant function taking the value `b` elsewhere
(`LocallyConstant.exists_fiberClopens_eq`).

When `f` takes a constant value `b₀` off a compact set, its fibers over the other values are compact
open, and `IsLocallyConstant.fiberCompactOpens` packages them as pairwise disjoint elements of
`CompactOpens X`. A compact open set `K ⊆ X × Y` whose slice at `x` is `π (f x)`, with `π b₀ = ⊥`,
is then the union of the rectangles over these fibers
(`IsLocallyConstant.mem_iff_exists_fiberCompactOpens`).

Locally constant functions on two spaces whose images cover `X` glue to a locally constant function
on `X` when each pair of fibers is cut out by a common open set
(`LocallyConstant.exists_apply_eq_and_apply_eq_of_fibers`).
-/

public section

open TopologicalSpace

namespace IsLocallyConstant

/-- A map out of `X` is continuous if and only if its restriction to each fiber of a locally
constant function `f : X → α` is continuous. -/
theorem continuous_iff {X α T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {f : X → α} (hf : IsLocallyConstant f) {g : X → T} :
    Continuous g ↔ ∀ a : α, Continuous (fun x : {x : X // f x = a} => g x.val) := by
  refine ⟨fun hg _ => hg.comp continuous_subtypeVal, fun hg => ?_⟩
  exact continuous_of_cover_nhds (s := fun a => {x : X | f x = a})
    (fun x => ⟨f x, (hf.isOpen_fiber (f x)).mem_nhds rfl⟩)
    (fun a => continuousOn_iff_continuous_domRestrict.2 (hg a))

/-- A map `g : X → Σ a, Z a` into a disjoint union that lands in summand `Z a` via `h a` on each
fiber `{x // f x = a}` of a locally constant function `f` is continuous if and only if each `h a`
is continuous. -/
theorem continuous_iff_of_eq_sigmaMk {X α : Type*} {Z : α → Type*}
    [TopologicalSpace X] [∀ a, TopologicalSpace (Z a)]
    {f : X → α} (hf : IsLocallyConstant f) {g : X → Σ a, Z a}
    (h : ∀ a, {x : X // f x = a} → Z a)
    (hg : ∀ a (x : {x : X // f x = a}), g x.val = ⟨a, h a x⟩) :
    Continuous g ↔ ∀ a : α, Continuous (h a) := by
  rw [hf.continuous_iff]
  refine forall_congr' fun a ↦ ?_
  rw [(Topology.IsEmbedding.sigmaMk (σ := Z) (i := a)).continuous_iff]
  exact ⟨fun h' ↦ h'.congr (hg a), fun h' ↦ h'.congr fun x ↦ (hg a x).symm⟩

end IsLocallyConstant

namespace TauCeti

/-- A locally constant choice of an index containing each point is equivalent to a continuous
section of the projection from the disjoint union. The subsets need not be open. -/
theorem exists_isLocallyConstant_index_iff_exists_continuous_section {X : Type*}
    [TopologicalSpace X] {ι : Type*} (U : ι → Set X) :
    (∃ g : X → ι, (∀ x, x ∈ U (g x)) ∧ IsLocallyConstant g) ↔
      ∃ s : X → Σ i, U i, Continuous s ∧ ∀ x, (s x).2.val = x := by
  constructor
  · rintro ⟨g, hg, hloc⟩
    let s : X → Σ i, U i := fun x ↦ ⟨g x, x, hg x⟩
    refine ⟨s, ?_, fun _ ↦ rfl⟩
    let h : ∀ i, {x : X // g x = i} → U i := fun i x ↦
      ⟨x.val, (congrArg (fun j ↦ x.val ∈ U j) x.property).mp (hg x.val)⟩
    exact (hloc.continuous_iff_of_eq_sigmaMk (g := s) h
      (fun _ x ↦ Sigma.subtype_ext x.property rfl)).2 fun _ ↦
        continuous_subtypeVal.subtype_mk _
  · rintro ⟨s, hs, hsec⟩
    refine ⟨fun x ↦ (s x).1, fun x ↦ ?_, IsLocallyConstant.iff_isOpen_fiber.mpr fun i ↦
      (isOpen_sigma_fst_preimage {i}).preimage hs⟩
    simpa only [hsec x] using (s x).2.property

end TauCeti

namespace IsLocallyConstant

/-- A map out of `X` is continuous if and only if its restriction to each joint fiber of two
locally constant functions `f₁ : X → α` and `f₂ : X → β` is continuous. -/
theorem continuous_iff₂ {X α β T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {f₁ : X → α} {f₂ : X → β} (hf₁ : IsLocallyConstant f₁) (hf₂ : IsLocallyConstant f₂)
    {g : X → T} :
    Continuous g ↔
      ∀ (a : α) (b : β), Continuous (fun x : {x : X // f₁ x = a ∧ f₂ x = b} => g x.val) := by
  rw [(hf₁.prodMk hf₂).continuous_iff, Prod.forall]
  exact forall₂_congr fun a b =>
    ⟨fun h => h.comp ((continuous_subtypeVal (p := fun x => f₁ x = a ∧ f₂ x = b)).subtype_mk
        fun x => Prod.ext x.property.1 x.property.2),
     fun h => h.comp ((continuous_subtypeVal
        (p := fun x => (fun y => (f₁ y, f₂ y)) x = (a, b))).subtype_mk
        fun x => ⟨congrArg Prod.fst x.property, congrArg Prod.snd x.property⟩)⟩

section CompactOpens

variable {X β : Type*} [TopologicalSpace X] {f : X → β} (hf : IsLocallyConstant f) {c : Set X}
  (hc : IsCompact c) {b₀ : β} (hfc : ∀ x ∉ c, f x = b₀)

/-- The fiber of a locally constant function `f` over a value `b` other than the value `b₀` that
`f` takes off a compact set `c`, as a compact open set; it is empty for `b = b₀`. -/
def fiberCompactOpens (b : β) : CompactOpens X where
  carrier := {x | f x = b ∧ b ≠ b₀}
  isCompact' := hc.of_isClosed_subset ((hf.isClosed_fiber b).inter isClosed_const)
    fun x hx ↦ by_contra fun hxc ↦ hx.2 (hx.1 ▸ hfc x hxc)
  isOpen' := (hf.isOpen_fiber b).inter isOpen_const

@[simp]
theorem mem_fiberCompactOpens {b : β} {x : X} :
    x ∈ hf.fiberCompactOpens hc hfc b ↔ f x = b ∧ b ≠ b₀ :=
  Iff.rfl

@[simp]
theorem coe_fiberCompactOpens {b : β} (hb : b ≠ b₀) :
    (hf.fiberCompactOpens hc hfc b : Set X) = f ⁻¹' {b} := by
  ext x
  simp [hb]

theorem pairwiseDisjoint_fiberCompactOpens (s : Set β) :
    s.PairwiseDisjoint fun b ↦ (hf.fiberCompactOpens hc hfc b : Set X) :=
  fun _ _ _ _ hbb' ↦ Set.disjoint_left.2 fun _ hx hx' ↦
    hbb' (((hf.mem_fiberCompactOpens hc hfc).1 hx).1.symm.trans
      ((hf.mem_fiberCompactOpens hc hfc).1 hx').1)

/-- If a compact open set `K ⊆ X × Y` has slice `π (f x)` at each `x`, with `π b₀ = ⊥`, then `K` is
the union of the rectangles `hf.fiberCompactOpens hc hfc p ×ˢ π p` over any finite set `P` of
values containing `f '' c`. -/
theorem mem_iff_exists_fiberCompactOpens {Y : Type*} [TopologicalSpace Y]
    (π : β → CompactOpens Y) (hπ : π b₀ = ⊥) {K : CompactOpens (X × Y)}
    (hK : ∀ x y, (x, y) ∈ K ↔ y ∈ π (f x)) {P : Finset β} (hP : ∀ x ∈ c, f x ∈ P) (x : X) (y : Y) :
    (x, y) ∈ K ↔ ∃ p ∈ P, x ∈ hf.fiberCompactOpens hc hfc p ∧ y ∈ π p := by
  rw [hK]
  refine ⟨fun hy ↦ ?_, fun ⟨p, _, hxp, hy⟩ ↦ (hf.mem_fiberCompactOpens hc hfc).1 hxp |>.1 ▸ hy⟩
  have hb : f x ≠ b₀ := fun hb ↦ by
    rw [hb, hπ, ← SetLike.mem_coe, CompactOpens.coe_bot] at hy
    exact Set.notMem_empty y hy
  exact ⟨f x, hP x (by_contra fun hx ↦ hb (hfc x hx)),
    (hf.mem_fiberCompactOpens hc hfc).2 ⟨rfl, hb⟩, hy⟩

end CompactOpens

end IsLocallyConstant

namespace LocallyConstant

variable {X α : Type*} [TopologicalSpace X]

/-- The fiber `f⁻¹{a}` of a locally constant function `f`, as a clopen subset of `X`. -/
def fiberClopens (f : LocallyConstant X α) (a : α) : Clopens X :=
  ⟨f ⁻¹' {a}, f.isLocallyConstant.isClopen_fiber a⟩

@[simp]
theorem mem_fiberClopens {f : LocallyConstant X α} {a : α} {x : X} :
    x ∈ f.fiberClopens a ↔ f x = a :=
  (Iff.rfl)

@[simp]
theorem coe_fiberClopens (f : LocallyConstant X α) (a : α) :
    (f.fiberClopens a : Set X) = f ⁻¹' {a} :=
  (rfl)

/-- Given distinct values `a` and `b` and decidable membership in a clopen set `U`, there is a
locally constant function with fiber `U` over `a` that takes the value `b` outside `U`. -/
theorem exists_fiberClopens_eq (U : Clopens X) {a b : α} (hab : a ≠ b)
    [∀ x : X, Decidable (x ∈ U)] :
    ∃ f : LocallyConstant X α, f.fiberClopens a = U ∧ ∀ x, f x = if x ∈ U then a else b := by
  let f := (ofIsClopen U.isClopen).map fun i ↦ if i = 0 then a else b
  have value (x : X) : f x = if x ∈ U then a else b := by
    have h0 : ofIsClopen U.isClopen x = 0 ↔ x ∈ U :=
      Set.ext_iff.mp (ofIsClopen_fiber_zero U.isClopen) x
    simp only [f, LocallyConstant.map_apply, Function.comp_apply, h0]
  refine ⟨f, SetLike.ext fun x ↦ ?_, value⟩
  rw [mem_fiberClopens, value]
  by_cases hx : x ∈ U <;> simp [hx, hab.symm]

/-- A property holds at every point of the fiber of `f` over `a` if and only if it holds at every
`x` with `f x = a`. -/
theorem forall_fiberClopens_iff {f : LocallyConstant X α} {a : α} {P : X → Prop} :
    (∀ x : f.fiberClopens a, P x) ↔ ∀ x, f x = a → P x :=
  ⟨fun h x hx ↦ h ⟨x, mem_fiberClopens.2 hx⟩, fun h x ↦ h x (mem_fiberClopens.1 x.property)⟩

/-- Away from the value taken off the compact set, the compact-open and clopen fibers
have the same underlying set. -/
@[simp]
theorem toClopens_fiberCompactOpens [T2Space X] (f : LocallyConstant X α) {s : Set X}
    (hs : IsCompact s) {a₀ a : α} (hf : ∀ x ∉ s, f x = a₀) (ha : a ≠ a₀) :
    (f.isLocallyConstant.fiberCompactOpens hs hf a).toClopens = f.fiberClopens a :=
  Clopens.ext (by rw [CompactOpens.coe_toClopens, IsLocallyConstant.coe_fiberCompactOpens _ _ _ ha,
    toFun_eq_coe, coe_fiberClopens])

/-- Distinct fibers of a locally constant function are disjoint clopen sets. -/
theorem pairwise_disjoint_fiberClopens (f : LocallyConstant X α) :
    Pairwise (Function.onFun Disjoint f.fiberClopens) := by
  intro a b hab
  dsimp only [Function.onFun]
  rw [← Clopens.coe_disjoint, Set.disjoint_left]
  intro x hxa hxb
  exact hab ((mem_fiberClopens.1 hxa).symm.trans (mem_fiberClopens.1 hxb))

/-- The fibers of a locally constant function, as open sets, cover its domain. -/
theorem iSup_toOpens_fiberClopens (f : LocallyConstant X α) :
    ⨆ a, (f.fiberClopens a).toOpens = ⊤ :=
  top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨f x, mem_fiberClopens.2 rfl⟩

/-- The fibers of a locally constant function over the values it takes, as open sets, cover its
domain. -/
theorem iSup_toOpens_fiberClopens_apply (f : LocallyConstant X α) :
    ⨆ x, (f.fiberClopens (f x)).toOpens = ⊤ :=
  top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨x, mem_fiberClopens.2 rfl⟩

/-- If a finite set `s` contains every value of a locally constant function `f`, then the fibers
over `s` cover the domain. -/
theorem finset_sup_fiberClopens_of_forall_mem (f : LocallyConstant X α) {s : Finset α}
    (hs : ∀ x, f x ∈ s) :
    s.sup f.fiberClopens = ⊤ := by
  apply Clopens.ext
  rw [Clopens.coe_finset_sup, Clopens.coe_top]
  exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion₂.2 ⟨f x, hs x, mem_fiberClopens.2 rfl⟩

/-- On a compact space, the fibers over the finite range of a locally constant function cover the
whole space. -/
theorem finset_sup_fiberClopens [CompactSpace X] (f : LocallyConstant X α) :
    f.range_finite.toFinset.sup f.fiberClopens = ⊤ :=
  f.finset_sup_fiberClopens_of_forall_mem fun x ↦ f.range_finite.mem_toFinset.2 ⟨x, rfl⟩

/-- The preimage under a continuous map `g` of the fiber of `f` over `a` is the fiber of `f ∘ g`
over `a`. -/
theorem comap_toOpens_fiberClopens {Y : Type*} [TopologicalSpace Y] (g : C(Y, X))
    (f : LocallyConstant X α) (a : α) :
    Opens.comap g (f.fiberClopens a).toOpens = ((f.comap g).fiberClopens a).toOpens :=
  Opens.ext (by ext; simp)

/-- The clopen preimage under a continuous map `g` of the fiber of `f` over `a` is the fiber of
`f ∘ g` over `a`. -/
@[simp]
theorem preimage_fiberClopens {Y : Type*} [TopologicalSpace Y] (g : C(Y, X))
    (f : LocallyConstant X α) (a : α) :
    Clopens.comap g (f.fiberClopens a) = (f.comap g).fiberClopens a :=
  Clopens.ext (by ext; simp)

/-- If the images of `f₁ : X₁ → X` and `f₂ : X₂ → X` cover `X`, then locally constant functions
`x` on `X₁` and `y` on `X₂` glue to a locally constant function on `X` provided every fiber pair
`(x ⁻¹' {c}, y ⁻¹' {c})` is the preimage of a single open set `W ⊆ X`. -/
theorem exists_apply_eq_and_apply_eq_of_fibers {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    {f₁ : X₁ → X} {f₂ : X₂ → X} (hcover : ∀ p : X, p ∈ Set.range f₁ ∨ p ∈ Set.range f₂)
    (x : LocallyConstant X₁ α) (y : LocallyConstant X₂ α)
    (hfiber : ∀ c : α, ∃ W : Set X, IsOpen W ∧ x ⁻¹' {c} = f₁ ⁻¹' W ∧ y ⁻¹' {c} = f₂ ⁻¹' W) :
    ∃ f : LocallyConstant X α, (∀ p : X₁, f (f₁ p) = x p) ∧ ∀ p : X₂, f (f₂ p) = y p := by
  choose W hW_open hWx hWy using hfiber
  have hval : ∀ p : X, ∃ c : α, ∀ k : α, c = k ↔ p ∈ W k := fun p ↦ by
    obtain ⟨p₁, rfl⟩ | ⟨p₂, rfl⟩ := hcover p
    · exact ⟨x p₁, fun k ↦ Set.ext_iff.mp (hWx k) p₁⟩
    · exact ⟨y p₂, fun k ↦ Set.ext_iff.mp (hWy k) p₂⟩
  choose f hf using hval
  have hfiber_eq : ∀ c : α, f ⁻¹' {c} = W c := fun c ↦ Set.ext fun p ↦ hf p c
  have hlc : IsLocallyConstant f :=
    IsLocallyConstant.iff_isOpen_fiber.mpr fun c ↦ by simpa only [hfiber_eq] using hW_open c
  exact ⟨⟨f, hlc⟩, fun p ↦ (hf (f₁ p) (x p)).mpr ((hWx (x p)).subset rfl),
    fun p ↦ (hf (f₂ p) (y p)).mpr ((hWy (y p)).subset rfl)⟩

section Opens

variable {Y : Type*} {U : Opens X}

/-- The fiber over `y` of a locally constant function `f` on an open `U` of `X`, as an open subset
of `X`. -/
def fiberOpen (f : LocallyConstant U Y) (y : Y) : Opens X :=
  ⟨Subtype.val '' (f ⁻¹' {y}),
    U.isOpen.isOpenMap_subtypeVal _ (f.isLocallyConstant.isOpen_fiber y)⟩

@[simp]
theorem coe_fiberOpen (f : LocallyConstant U Y) (y : Y) :
    (f.fiberOpen y : Set X) = Subtype.val '' (f ⁻¹' {y}) :=
  (rfl)

@[simp]
theorem mem_fiberOpen_iff {f : LocallyConstant U Y} {y : Y} {x : X} :
    x ∈ f.fiberOpen y ↔ ∃ hx : x ∈ U, f ⟨x, hx⟩ = y := by
  rw [← SetLike.mem_coe, coe_fiberOpen, Set.mem_image]
  exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ ⟨z.property, hz⟩, fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩

/-- A fiber of a locally constant function on `U` is contained in `U`. -/
theorem fiberOpen_le (f : LocallyConstant U Y) (y : Y) : f.fiberOpen y ≤ U :=
  fun _ hx ↦ (mem_fiberOpen_iff.1 hx).1

/-- A point of `U` lies in the fiber of `f` over the value of `f` at that point. -/
theorem mem_fiberOpen (f : LocallyConstant U Y) {x : X} (hx : x ∈ U) :
    x ∈ f.fiberOpen (f ⟨x, hx⟩) :=
  mem_fiberOpen_iff.2 ⟨hx, rfl⟩

/-- On the fiber of `f` over `y`, the function `f` takes the value `y`. -/
theorem apply_eq_of_mem_fiberOpen (f : LocallyConstant U Y) {y : Y} {x : X}
    (h : x ∈ f.fiberOpen y) (hx : x ∈ U) : f ⟨x, hx⟩ = y :=
  (mem_fiberOpen_iff.1 h).2

end Opens

end LocallyConstant
