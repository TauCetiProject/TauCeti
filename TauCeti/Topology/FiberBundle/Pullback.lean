/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.FiberBundle.Constructions
public import TauCeti.Topology.Constructions.Basic

/-!
# Pullbacks of fibre bundles

Seven facts about Mathlib's pullback bundle `f *ᵖ E`, whose fibre over `x` is the fibre of `E` over
`f x`, needed to pull back bundles with extra structure on their fibres or on their atlas.

* The fibres of `f *ᵖ E` carry the scalar operations and monoid actions on the fibres of `E`
  (`Bundle.Pullback.instSMul`, `Bundle.Pullback.instMulAction`), as Mathlib already does for
  module structures. This is what
  makes the pullback of a principal bundle again carry a right action on its fibres.
* The coordinate change between the pullbacks `e.pullback f` and `e'.pullback f` of two
  trivializations, over a point `x` with `f x` in the base set of `e`, is the coordinate change
  between `e` and `e'` over `f x` (`Bundle.Trivialization.coordChange_pullback`). This transfers
  regularity of the coordinate changes of `E` to those of `f *ᵖ E`.
* The canonical lift `Bundle.Pullback.lift f : TotalSpace F (f *ᵖ E) → TotalSpace F E` has range
  `(π F E) ⁻¹' Set.range f` and inherits injectivity, inducingness, and topological (or open /
  closed) embedding properties from `f` (`Bundle.Pullback.isEmbedding_lift`). A point of the
  total space of `f *ᵖ E` is determined by its projection and its lift
  (`Bundle.Pullback.totalSpace_ext`).
* A map into the total space of `f *ᵖ E` is continuous exactly when its projection and its lift to
  the total space of `E` are (`Bundle.Pullback.continuous_iff`); in particular continuous
  fibrewise maps pull back to continuous fibrewise maps (`Bundle.Pullback.continuous_fiberwise`),
  `Bundle.Pullback.compHomeomorph` identifies an iterated pullback `g *ᵖ (f *ᵖ E)` with the
  composite pullback `(f ∘ g) *ᵖ E`, and `Bundle.Pullback.continuous_totalSpaceMap_comp_left` and
  `Bundle.Pullback.continuous_totalSpaceMap_comp_right` restrict maps out of or into iterated
  pullbacks along a continuous map.
* The total space of `f *ᵖ E` is homeomorphic to the fibre product of the projection of `E` with
  `f`, by sending a point to its lift and its projection (`Bundle.Pullback.totalSpaceHomeomorph`).
* The canonical lift is the base change of `f` along the projection of `E`, so it inherits
  openness from `f` (`Bundle.Pullback.isOpenMap_lift`). If `f` is the quotient map of a covering
  action of a group `G` and `G` acts on the total space of `f *ᵖ E` over its action on the base,
  fixing the lifts of points, then the lift is the quotient map of this action
  (`Bundle.Pullback.isQuotientCoveringMap_lift`). For the orientation double cover this makes the
  total space of the bundle pulled back to the cover a double cover of the original total space.
* If a monoid `G` acts on `B'` and `f` is invariant, `f (g • x) = f x`, then `G` acts on the total
  space of `f *ᵖ E` by moving base points and keeping vectors
  (`Bundle.Pullback.totalSpaceMulAction`). This action covers the action on `B'`, fixes the lifts
  of points, and is continuous when the action on `B'` is; for a quotient covering map `f` it
  presents the total space of `E` as the quotient of the total space of `f *ᵖ E`
  (`Bundle.Pullback.totalSpaceMulAction_isQuotientCoveringMap_lift`). For the universal cover of
  the base, this is the deck action of the fundamental group on the bundle pulled back to the
  universal cover.
-/

public section

open Bundle Set Topology

variable {B B' : Type*}

/-- The fibres of a pullback bundle inherit scalar multiplication from the original fibres. -/
instance Bundle.Pullback.instSMul {M : Type*} {E : B → Type*}
    [i : ∀ b, SMul M (E b)] (f : B' → B) (x : B') : SMul M ((f *ᵖ E) x) :=
  i (f x)

/-- The fibres of a pullback bundle `f *ᵖ E` carry the actions on the fibres of `E`: the fibre over
`x` is the fibre of `E` over `f x`. -/
instance Bundle.Pullback.instMulAction {M : Type*} [Monoid M] {E : B → Type*}
    [i : ∀ b, MulAction M (E b)] (f : B' → B) (x : B') : MulAction M ((f *ᵖ E) x) :=
  i (f x)

/-- Scalar multiplication on a fibre of a pullback bundle `f *ᵖ E` agrees with the scalar
multiplication on the corresponding fibre of `E`. -/
theorem Bundle.Pullback.smul_eq {M : Type*} {E : B → Type*} [∀ b, SMul M (E b)] (f : B' → B)
    (x : B') (m : M) (v : (f *ᵖ E) x) :
    m • v = @HSMul.hSMul M (E (f x)) (E (f x)) _ m v :=
  rfl

section Lift

variable {F : Type*} {E : B → Type*}

/-- The canonical lift from the pullback total space `f *ᵖ E` to `E` has image equal to the
part of `E` lying over the range of `f`. -/
@[simp]
theorem Bundle.Pullback.range_lift (f : B' → B) :
    range (Pullback.lift (F := F) (E := E) f) = π F E ⁻¹' range f := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.proj, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, ?_⟩, ?_⟩
    · exact cast (congrArg E hx.symm) w.snd
    · cases w with | mk b v => cases hx; rfl

/-- If `f` is injective, the canonical lift `Pullback.lift f` on total spaces is injective. -/
theorem Bundle.Pullback.lift_injective {f : B' → B} (hf : Function.Injective f) :
    Function.Injective (Pullback.lift (F := F) (E := E) f) := by
  rintro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ h
  obtain rfl : x₁ = x₂ := hf (congrArg (π F E) h)
  exact TotalSpace.ext rfl (TotalSpace.ext_iff.mp h).2

/-- Two points of the total space of a pullback bundle are equal when they have the same base
point and the same lift to the original total space. -/
theorem Bundle.Pullback.totalSpace_ext {f : B' → B} {z z' : TotalSpace F (f *ᵖ E)}
    (h : z.proj = z'.proj) (h' : Pullback.lift f z = Pullback.lift f z') : z = z' := by
  obtain ⟨y, a⟩ := z
  obtain ⟨y', a'⟩ := z'
  obtain rfl : y = y' := h
  exact congrArg (TotalSpace.mk y) (TotalSpace.mk_injective (F := F) (E := E) (f y) h')

section TotalSpaceMulAction

variable {G : Type*} [Monoid G] [MulAction G B'] {f : B' → B}

/-- **The action on a pullback bundle over an action on its base.** Let a monoid `G` act on `B'`,
and let `f : B' → B` be invariant, `f (g • x) = f x`. Then `G` acts on the total space of
`f *ᵖ E` by moving the base point and keeping the vector: the fibre over `g • x` is the fibre of
`E` over `f (g • x) = f x`, which is the fibre over `x`. This action covers the action on `B'`
(`Bundle.Pullback.totalSpaceMulAction_proj_smul`) and fixes the lift of each point to the total
space of `E` (`Bundle.Pullback.totalSpaceMulAction_lift_smul`).

This is not an instance, since it depends on the invariance of `f`; when the fibres are additive
groups, the total space also carries the fibrewise action `Bundle.TotalSpace.instMulAction` of
groups acting on the fibres, which keeps the base point instead. -/
abbrev Bundle.Pullback.totalSpaceMulAction (hf : ∀ (g : G) (x : B'), f (g • x) = f x) :
    MulAction G (TotalSpace F (f *ᵖ E)) :=
  letI : SMul G (TotalSpace F (f *ᵖ E)) :=
    ⟨fun g z ↦ ⟨g • z.proj, cast (congrArg E (hf g z.proj).symm) z.snd⟩⟩
  have hlift (g : G) (z : TotalSpace F (f *ᵖ E)) : Pullback.lift f (g • z) = Pullback.lift f z :=
    TotalSpace.mk_cast (hf g z.proj).symm z.snd
  { one_smul z := totalSpace_ext (one_smul G z.proj) (hlift 1 z)
    mul_smul g g' z := totalSpace_ext (mul_smul g g' z.proj)
      ((hlift _ z).trans ((hlift g _).trans (hlift g' z)).symm) }

/-- The action `Bundle.Pullback.totalSpaceMulAction` on the total space of a pullback bundle covers
the action on the base. -/
@[simp]
theorem Bundle.Pullback.totalSpaceMulAction_proj_smul (hf : ∀ (g : G) (x : B'), f (g • x) = f x)
    (g : G) (z : TotalSpace F (f *ᵖ E)) :
    letI := totalSpaceMulAction (F := F) (E := E) hf
    (g • z).proj = g • z.proj :=
  (rfl)

/-- The action `Bundle.Pullback.totalSpaceMulAction` on the total space of a pullback bundle fixes
the lift of each point to the total space of the original bundle. -/
@[simp]
theorem Bundle.Pullback.totalSpaceMulAction_lift_smul (hf : ∀ (g : G) (x : B'), f (g • x) = f x)
    (g : G) (z : TotalSpace F (f *ᵖ E)) :
    letI := totalSpaceMulAction (F := F) (E := E) hf
    Pullback.lift f (g • z) = Pullback.lift f z :=
  TotalSpace.mk_cast (hf g z.proj).symm z.snd

end TotalSpaceMulAction

variable [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace (TotalSpace F E)]

omit [TopologicalSpace B] in
/-- A map into the total space of a pullback bundle `f *ᵖ E` is continuous exactly when its
projection to the new base and its lift to the total space of `E` are continuous. -/
theorem Bundle.Pullback.continuous_iff {Z : Type*} [TopologicalSpace Z] {f : B' → B}
    {g : Z → TotalSpace F (f *ᵖ E)} :
    Continuous g ↔ Continuous (fun z ↦ (g z).proj) ∧ Continuous (fun z ↦ Pullback.lift f (g z)) :=
  (inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff.trans continuous_prodMk

omit [TopologicalSpace B] in
/-- Pulling back a continuous fibrewise map `Φ b : E b → E' b` of total spaces along any map
`f : B' → B` gives a continuous fibrewise map of the total spaces of `f *ᵖ E` and `f *ᵖ E'`. -/
theorem Bundle.Pullback.continuous_fiberwise {F' : Type*} {E' : B → Type*}
    [TopologicalSpace (TotalSpace F' E')] {Φ : ∀ b, E b → E' b}
    (hΦ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E'))
    (f : B' → B) :
    Continuous fun v : TotalSpace F (f *ᵖ E) ↦
      (⟨v.proj, Φ (f v.proj) v.snd⟩ : TotalSpace F' (f *ᵖ E')) :=
  continuous_iff.2 ⟨Pullback.continuous_proj F E f, hΦ.comp (Pullback.continuous_lift F E f)⟩

omit [TopologicalSpace B] in
/-- The canonical homeomorphism identifying an iterated pullback `g *ᵖ (f *ᵖ E)` with the
composite pullback `(f ∘ g) *ᵖ E`. -/
def Bundle.Pullback.compHomeomorph {B'' : Type*} [TopologicalSpace B'']
    {f : B' → B} {g : B'' → B'} (hg : Continuous g) :
    TotalSpace F (g *ᵖ (f *ᵖ E)) ≃ₜ TotalSpace F ((f ∘ g) *ᵖ E) where
  toFun p := ⟨p.proj, p.snd⟩
  invFun p := ⟨p.proj, p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Bundle.Pullback.continuous_iff.2
    ⟨Pullback.continuous_proj F (f *ᵖ E) g,
      (Pullback.continuous_lift F E f).comp (Pullback.continuous_lift F (f *ᵖ E) g)⟩
  continuous_invFun := Bundle.Pullback.continuous_iff.2
    ⟨Pullback.continuous_proj F E (f ∘ g), Bundle.Pullback.continuous_iff.2
      ⟨hg.comp (Pullback.continuous_proj F E (f ∘ g)),
        Pullback.continuous_lift F E (f ∘ g)⟩⟩

omit [TopologicalSpace B] in
@[simp]
theorem Bundle.Pullback.compHomeomorph_apply {B'' : Type*} [TopologicalSpace B'']
    {f : B' → B} {g : B'' → B'} (hg : Continuous g) (p : TotalSpace F (g *ᵖ (f *ᵖ E))) :
    Bundle.Pullback.compHomeomorph hg p = ⟨p.proj, p.snd⟩ :=
  (rfl)

omit [TopologicalSpace B] in
@[simp]
theorem Bundle.Pullback.compHomeomorph_symm_apply {B'' : Type*} [TopologicalSpace B'']
    {f : B' → B} {g : B'' → B'} (hg : Continuous g) (p : TotalSpace F ((f ∘ g) *ᵖ E)) :
    (Bundle.Pullback.compHomeomorph (F := F) (E := E) (f := f) hg).symm p = ⟨p.proj, p.snd⟩ :=
  (rfl)

omit [TopologicalSpace B] in
/-- Pulling back a base-preserving continuous map from `p *ᵖ (f *ᵖ E₁)` to `f' *ᵖ E₂` along a
continuous map `s` such that `p ∘ s` is continuous yields a continuous map from
`(f ∘ p ∘ s) *ᵖ E₁` to `(f' ∘ s) *ᵖ E₂`. -/
theorem Bundle.Pullback.continuous_totalSpaceMap_comp_left
    {B₀ B₁ B₂ B'' F₁ F₂ : Type*}
    [TopologicalSpace B₀] [TopologicalSpace B'']
    {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
    [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
    {f : B₀ → B₁} {f' : B' → B₂} {p : B' → B₀} {s : B'' → B'}
    (hs : Continuous s) (hps : Continuous (p ∘ s))
    {ϕ : ∀ b', (p *ᵖ (f *ᵖ E₁)) b' → (f' *ᵖ E₂) b'}
    (hϕ : Continuous fun v : TotalSpace F₁ (p *ᵖ (f *ᵖ E₁)) ↦
      TotalSpace.mk' F₂ (E := f' *ᵖ E₂) v.proj (ϕ v.proj v.snd)) :
    Continuous fun v : TotalSpace F₁ ((f ∘ p ∘ s) *ᵖ E₁) ↦
      TotalSpace.mk' F₂ (E := (f' ∘ s) *ᵖ E₂) v.proj (ϕ (s v.proj) v.snd) :=
  ((compHomeomorph hs).continuous.comp
    ((continuous_fiberwise hϕ s).comp (compHomeomorph hs).symm.continuous)).comp
    (compHomeomorph hps).symm.continuous

omit [TopologicalSpace B] in
/-- Pulling back a base-preserving continuous map from `f' *ᵖ E₁` to `p *ᵖ (f *ᵖ E₂)` along a
continuous map `s` such that `p ∘ s` is continuous yields a continuous map from
`(f' ∘ s) *ᵖ E₁` to `(f ∘ p ∘ s) *ᵖ E₂`. -/
theorem Bundle.Pullback.continuous_totalSpaceMap_comp_right
    {B₀ B₁ B₂ B'' F₁ F₂ : Type*}
    [TopologicalSpace B₀] [TopologicalSpace B'']
    {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
    [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
    {f' : B' → B₁} {f : B₀ → B₂} {p : B' → B₀} {s : B'' → B'}
    (hs : Continuous s) (hps : Continuous (p ∘ s))
    {ϕ : ∀ b', (f' *ᵖ E₁) b' → (p *ᵖ (f *ᵖ E₂)) b'}
    (hϕ : Continuous fun v : TotalSpace F₁ (f' *ᵖ E₁) ↦
      TotalSpace.mk' F₂ (E := p *ᵖ (f *ᵖ E₂)) v.proj (ϕ v.proj v.snd)) :
    Continuous fun v : TotalSpace F₁ ((f' ∘ s) *ᵖ E₁) ↦
      TotalSpace.mk' F₂ (E := (f ∘ p ∘ s) *ᵖ E₂) v.proj (ϕ (s v.proj) v.snd) :=
  (compHomeomorph hps).continuous.comp
    ((compHomeomorph hs).continuous.comp
      ((continuous_fiberwise hϕ s).comp (compHomeomorph hs).symm.continuous))

omit [TopologicalSpace B] in
/-- The total space of a pullback bundle `f *ᵖ E` is homeomorphic to the fibre product of the
projection of `E` with `f`: a point goes to its lift to the total space of `E` and its projection
to the new base. -/
def Bundle.Pullback.totalSpaceHomeomorph (f : B' → B) :
    TotalSpace F (f *ᵖ E) ≃ₜ Function.Pullback (π F E) f where
  toFun z := ⟨(Pullback.lift f z, z.proj), rfl⟩
  invFun w := ⟨w.snd, cast (congrArg E w.property) w.fst.snd⟩
  left_inv z := totalSpace_ext rfl (TotalSpace.mk_cast (F := F) (E := E) rfl z.snd)
  right_inv w := Subtype.ext (Prod.ext (TotalSpace.mk_cast w.property w.fst.snd) rfl)
  continuous_toFun :=
    ((Pullback.continuous_lift F E f).prodMk (Pullback.continuous_proj F E f)).subtype_mk _
  continuous_invFun := continuous_iff.2 ⟨Function.Pullback.continuous_snd,
    Function.Pullback.continuous_fst.congr fun w ↦ (TotalSpace.mk_cast w.property w.fst.snd).symm⟩

omit [TopologicalSpace B] in
/-- The first component of `Bundle.Pullback.totalSpaceHomeomorph` is the canonical lift. -/
@[simp]
theorem Bundle.Pullback.totalSpaceHomeomorph_apply_fst (f : B' → B) (z : TotalSpace F (f *ᵖ E)) :
    (totalSpaceHomeomorph f z).fst = Pullback.lift f z :=
  (rfl)

omit [TopologicalSpace B] in
/-- The second component of `Bundle.Pullback.totalSpaceHomeomorph` is the projection. -/
@[simp]
theorem Bundle.Pullback.totalSpaceHomeomorph_apply_snd (f : B' → B) (z : TotalSpace F (f *ᵖ E)) :
    (totalSpaceHomeomorph f z).snd = z.proj :=
  (rfl)

omit [TopologicalSpace B] in
/-- The inverse of `Bundle.Pullback.totalSpaceHomeomorph` lies over the second component. -/
@[simp]
theorem Bundle.Pullback.proj_totalSpaceHomeomorph_symm_apply (f : B' → B)
    (w : Function.Pullback (π F E) f) : ((totalSpaceHomeomorph f).symm w).proj = w.snd :=
  (rfl)

omit [TopologicalSpace B] in
/-- The inverse of `Bundle.Pullback.totalSpaceHomeomorph` lifts to the first component. -/
@[simp]
theorem Bundle.Pullback.lift_totalSpaceHomeomorph_symm_apply (f : B' → B)
    (w : Function.Pullback (π F E) f) : Pullback.lift f ((totalSpaceHomeomorph f).symm w) = w.fst :=
  TotalSpace.mk_cast (F := F) w.property w.fst.snd

omit [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace (TotalSpace F E)] in
/-- The canonical lift sends the points of the total space of `f *ᵖ E` over `U` whose lift lies in
`V` onto the points of `V` over `f '' U`. -/
theorem Bundle.Pullback.image_lift_inter (f : B' → B) (U : Set B') (V : Set (TotalSpace F E)) :
    Pullback.lift f '' (π F (f *ᵖ E) ⁻¹' U ∩ Pullback.lift f ⁻¹' V) =
      V ∩ π F E ⁻¹' (f '' U) := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨hzU, hzV⟩, rfl⟩
    exact ⟨hzV, z.proj, hzU, rfl⟩
  · obtain ⟨b, v⟩ := w
    rintro ⟨hwV, x, hxU, rfl⟩
    exact ⟨⟨x, v⟩, ⟨hxU, hwV⟩, rfl⟩

/-- If `f` is an open map and the projection `π F E` is continuous, the canonical lift
`Pullback.lift f` is an open map: it is the base change of `f` along the projection. -/
theorem Bundle.Pullback.isOpenMap_lift {f : B' → B} (hf : IsOpenMap f) (hπ : Continuous (π F E)) :
    IsOpenMap (Pullback.lift (F := F) (E := E) f) := by
  refine fun O hO ↦ isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  -- A basic neighbourhood of `z` inside `O`: the points over `U` whose lift lies in `V`.
  have hO' := hO.mem_nhds hz
  rw [(inducing_pullbackTotalSpaceEmbedding F E f).nhds_eq_comap, nhds_prod_eq] at hO'
  obtain ⟨t, ht, htO⟩ := hO'
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 ht
  obtain ⟨U', hU'U, hU', hzU'⟩ := mem_nhds_iff.1 hU
  obtain ⟨V', hV'V, hV', hzV'⟩ := mem_nhds_iff.1 hV
  refine Filter.mem_of_superset ((hV'.inter ((hf U' hU').preimage hπ)).mem_nhds
    ⟨hzV', z.proj, hzU', rfl⟩) ?_
  rw [← image_lift_inter]
  exact image_mono fun y hy ↦ htO (hUV ⟨hU'U hy.1, hV'V hy.2⟩)

/-- **The pullback of a quotient covering map.** Let `f : B' → B` present `B` as the quotient of
`B'` by a group `G`, in the sense of Mathlib's `IsQuotientCoveringMap`, and let `G` act on the
total space of the pullback `f *ᵖ E` over its action on `B'`, fixing the lift of each point to the
total space of `E`. Then the canonical lift `Pullback.lift f` presents the total space of `E` as the
quotient of the total space of `f *ᵖ E` by `G`. -/
theorem Bundle.Pullback.isQuotientCoveringMap_lift {G : Type*} [Group G] [MulAction G B']
    {f : B' → B} [MulAction G (TotalSpace F (f *ᵖ E))] (hf : IsQuotientCoveringMap f G)
    (hπ : Continuous (π F E))
    (hproj : ∀ (g : G) (z : TotalSpace F (f *ᵖ E)), (g • z).proj = g • z.proj)
    (hlift : ∀ (g : G) (z : TotalSpace F (f *ᵖ E)), Pullback.lift f (g • z) = Pullback.lift f z) :
    IsQuotientCoveringMap (Pullback.lift (F := F) (E := E) f) G := by
  have : ContinuousConstSMul G B' := hf.toContinuousConstSMul
  refine
    { toIsQuotientMap := IsOpenQuotientMap.isQuotientMap
        ⟨fun w ↦ ?_, Pullback.continuous_lift F E f,
          isOpenMap_lift hf.isOpenQuotientMap.isOpenMap hπ⟩
      continuous_const_smul := fun g ↦ continuous_iff.2 ⟨?_, ?_⟩
      apply_eq_iff_mem_orbit := fun {z₁ z₂} ↦ ⟨fun h ↦ ?_, ?_⟩
      disjoint := fun z ↦ ?_ }
  · rw [← mem_range, range_lift]
    exact hf.surjective w.proj
  · simp_rw [hproj]
    exact (continuous_const_smul g).comp (Pullback.continuous_proj F E f)
  · simp_rw [hlift]
    exact Pullback.continuous_lift F E f
  · obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.1 (congrArg (π F E) h)
    exact ⟨g, totalSpace_ext ((hproj g z₂).trans hg) ((hlift g z₂).trans h.symm)⟩
  · rintro ⟨g, rfl⟩
    exact hlift g z₂
  · -- The points over a neighbourhood of `z.proj` with pairwise disjoint translates.
    obtain ⟨U, hU, hUd⟩ := hf.disjoint z.proj
    refine ⟨π F (f *ᵖ E) ⁻¹' U, (Pullback.continuous_proj F E f).continuousAt.preimage_mem_nhds hU,
      fun g ⟨_, ⟨y, hy, rfl⟩, hy'⟩ ↦ hUd g ⟨_, ⟨y.proj, hy, rfl⟩, ?_⟩⟩
    rw [mem_preimage, hproj] at hy'
    exact hy'

section TotalSpaceMulAction

variable {G : Type*} [Monoid G] [MulAction G B'] {f : B' → B}

omit [TopologicalSpace B] in
/-- The action `Bundle.Pullback.totalSpaceMulAction` on the total space of a pullback bundle is
continuous when the action on the base is: it acts on base points and fixes lifts. -/
theorem Bundle.Pullback.totalSpaceMulAction_continuousConstSMul [ContinuousConstSMul G B']
    (hf : ∀ (g : G) (x : B'), f (g • x) = f x) :
    letI := totalSpaceMulAction (F := F) (E := E) hf
    ContinuousConstSMul G (TotalSpace F (f *ᵖ E)) :=
  letI := totalSpaceMulAction (F := F) (E := E) hf
  ⟨fun g ↦ continuous_iff.2
    ⟨((continuous_const_smul g).comp (Pullback.continuous_proj F E f)).congr fun z ↦
        (totalSpaceMulAction_proj_smul hf g z).symm,
      (Pullback.continuous_lift F E f).congr fun z ↦
        (totalSpaceMulAction_lift_smul hf g z).symm⟩⟩

end TotalSpaceMulAction

/-- **The pullback along a quotient covering map is a quotient covering map.** If `f : B' → B` is
the quotient covering map of an action of a group `G`, the canonical lift
`Bundle.Pullback.lift f` presents the total space of `E` as the quotient of the total space of
`f *ᵖ E` by the action `Bundle.Pullback.totalSpaceMulAction`, which moves base points and keeps
vectors. -/
theorem Bundle.Pullback.totalSpaceMulAction_isQuotientCoveringMap_lift {G : Type*} [Group G]
    [MulAction G B'] {f : B' → B} (hf : IsQuotientCoveringMap f G) (hπ : Continuous (π F E)) :
    letI := totalSpaceMulAction (F := F) (E := E) fun g _ ↦ hf.map_smul g
    IsQuotientCoveringMap (Pullback.lift (F := F) (E := E) f) G :=
  letI := totalSpaceMulAction (F := F) (E := E) fun g _ ↦ hf.map_smul g
  isQuotientCoveringMap_lift hf hπ (totalSpaceMulAction_proj_smul _)
    (totalSpaceMulAction_lift_smul _)

/-- If `f` is a topological inducing map and the projection `π F E` is continuous, then
`Pullback.lift f` is a topological inducing map. -/
theorem Bundle.Pullback.isInducing_lift_of_continuous_proj {f : B' → B} (hf : IsInducing f)
    (hπ : Continuous (π F E)) :
    IsInducing (Pullback.lift (F := F) (E := E) f) :=
  IsInducing.of_comp (Pullback.continuous_lift F E f) (hπ.prodMk continuous_id)
    ((hf.prodMap .id).comp (inducing_pullbackTotalSpaceEmbedding F E f))

variable [TopologicalSpace F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- Along a topological inducing map `f`, the canonical lift `Pullback.lift f` of a fibre bundle
is a topological inducing map. -/
theorem Bundle.Pullback.isInducing_lift {f : B' → B} (hf : IsInducing f) :
    IsInducing (Pullback.lift (F := F) (E := E) f) :=
  isInducing_lift_of_continuous_proj hf (FiberBundle.continuous_proj F E)

/-- Along a topological embedding `f`, the canonical lift `Pullback.lift f` of a fibre bundle is a
topological embedding. -/
theorem Bundle.Pullback.isEmbedding_lift {f : B' → B} (hf : IsEmbedding f) :
    IsEmbedding (Pullback.lift (F := F) (E := E) f) :=
  ⟨isInducing_lift hf.isInducing, lift_injective hf.injective⟩

/-- Along a closed embedding `f`, the canonical lift `Pullback.lift f` of a fibre bundle is a
closed embedding. -/
theorem Bundle.Pullback.isClosedEmbedding_lift {f : B' → B} (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (Pullback.lift (F := F) (E := E) f) :=
  ⟨isEmbedding_lift hf.isEmbedding,
    (range_lift (F := F) (E := E) f).symm ▸
      hf.isClosed_range.preimage (FiberBundle.continuous_proj F E)⟩

/-- Along an open embedding `f`, the canonical lift `Pullback.lift f` of a fibre bundle is an open
embedding. -/
theorem Bundle.Pullback.isOpenEmbedding_lift {f : B' → B} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (Pullback.lift (F := F) (E := E) f) :=
  ⟨isEmbedding_lift hf.isEmbedding,
    (range_lift (F := F) (E := E) f).symm ▸
      hf.isOpen_range.preimage (FiberBundle.continuous_proj F E)⟩

end Lift

variable {F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, Nonempty (E b)] {K : Type*} [FunLike K B' B]
  [ContinuousMapClass K B' B]

/-- The fibre coordinate in a pullback chart is the original chart's fibre coordinate at the
canonical lift. -/
theorem Bundle.Pullback.trivializationAt_snd [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    (f : K) (x₀ : B') (z : TotalSpace F ((f : B' → B) *ᵖ E)) :
    (trivializationAt F ((f : B' → B) *ᵖ E) x₀ z).2 =
      (trivializationAt F E (f x₀) (Pullback.lift f z)).2 := by
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_apply]

/-- The coordinate change between the pullbacks of two trivializations, over a point `x` whose
image `f x` lies in the base set of the first, is the coordinate change between the
trivializations over `f x`. -/
theorem Bundle.Trivialization.coordChange_pullback (e e' : Trivialization F (π F E)) (f : K)
    {x : B'} (hx : f x ∈ e.baseSet) (v : F) :
    (e.pullback f).coordChange (e'.pullback f) x v = e.coordChange e' (f x) v := by
  rw [Trivialization.coordChange, Trivialization.coordChange, Trivialization.pullback_apply,
    ← e.mk_symm hx]
  -- By construction, the inverse of `e.pullback f` sends `(x, v)` to the point `e.symm (f x) v` of
  -- the fibre over `x`, and `Pullback.lift f` sends that point to `⟨f x, e.symm (f x) v⟩`.
  rfl
