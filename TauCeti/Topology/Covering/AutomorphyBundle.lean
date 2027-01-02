/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.Topology.Covering.DeckChange
public import TauCeti.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.Homeomorph.Quotient
public import TauCeti.Topology.VectorBundle.FiniteRank.Basic
import TauCeti.Topology.VectorBundle.Core.Basic
import TauCeti.Topology.VectorBundle.Core.Congr
import TauCeti.Algebra.Module.ZLattice.Family.LinearAction

/-!
# Topological vector bundles attached to automorphy factors

The local sections of a quotient covering define the charts of the bundle attached to a
continuous automorphy factor. The transition from one chart to another evaluates the factor
on the deck transformation and the source lift. This construction generalizes the
associated bundle of a deck-group representation, whose factor is constant in the base variable.

The bundle is the quotient of the product of the covering space and the model fibre by the
twisted deck action. Its set-theoretic sections are linearly equivalent to equivariant
functions on the cover. The quotient construction follows the API for `P ×_G F` in
`TauCeti.Topology.FiberBundle.Associated.Basic`: `TauCeti.AssociatedBundle.orbitRel`,
`isOpenQuotientMap_totalSpaceMk_mk`, and `quotientHomeomorph` via
`Topology.IsQuotientMap.homeomorph`.

In finite rank, `automorphyPointIndexedCore` uses chosen lifts as chart indices.
The comparison `automorphyFiniteRankCoreHomeomorph` identifies this presentation with
the original total space. The equivalence `automorphyHomEquiv` describes bundle morphisms
by continuous families of linear maps on the cover intertwining the two factors.
It preserves identities and composition.

The construction uses bundle cores as in Huybrechts, *Complex Geometry*, §2.2. For the
automorphy bundle of a q-difference equation and its sections, see Sauloy,
*Galois theory of fuchsian q-difference equations* (2003), §§2.3.1–2.3.2.
-/

public section

open Bundle CategoryTheory Filter Set Topology VectorBundleCore
open TauCeti (FiniteRankBundleCore)
open TauCeti.AutomorphicBundles (AutomorphyFactor)

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)

omit [TopologicalSpace E] in
private theorem factor_val_comp {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ) (g h : G) (y : E) :
    (J g (h • y)).val.comp (J h y).val = (J (g * h) y).val := by
  rw [J.map_mul, Units.val_mul, ContinuousLinearMap.mul_def]

section AutomorphyCore

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ) (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
  {y : E}

/-- The vector bundle attached to a continuous automorphy factor `J` on a normed fibre `F`.
The transition from the chart through `e` to the chart through `e'` over `x` evaluates `J`
at the deck transformation and the point of the section through `e` over `x`. -/
noncomputable def automorphyCore : VectorBundleCore 𝕜 X F E where
  baseSet e := (hp.isLocalHomeomorph.localInverseAt e).source
  isOpen_baseSet e := (hp.isLocalHomeomorph.localInverseAt e).open_source
  indexAt := Function.surjInv hp.surjective
  mem_baseSet_at x :=
    hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective x
  coordChange e e' x :=
    (J (hp.deckChange e e' x) (hp.isLocalHomeomorph.localInverseAt e x)).val
  coordChange_self e x _ v := by
    rw [hp.deckChange_self, J.map_one, Units.val_one, one_apply_eq_self]
  continuousOn_coordChange e e' x hx := by
    have hc := (hJ (hp.deckChange e e' x)).continuousAt.comp
      ((hp.isLocalHomeomorph.localInverseAt e).continuousAt hx.1)
    exact (hc.congr (by
      filter_upwards [hp.eventually_deckChange_eq hx] with z hz
      simp only [Function.comp_apply, hz])).continuousWithinAt
  coordChange_comp e e' e'' x hx v := by
    rw [← hp.deckChange_smul_localInverseAt hx.1, ← hp.deckChange_mul_deckChange hx,
      ← ContinuousLinearMap.comp_apply, factor_val_comp]

/-- The chart through `e` lives over the domain of the local section of `p` through `e`. -/
theorem automorphyCore_baseSet (e : E) :
    (hp.automorphyCore J hJ).baseSet e = (hp.isLocalHomeomorph.localInverseAt e).source :=
  (rfl)

/-- The chart through `e` lives over the domain of the local section of `p` through `e`. -/
@[simp]
theorem automorphyCore_localTriv_baseSet (e : E) :
    ((hp.automorphyCore J hJ).localTriv e).baseSet =
      (hp.isLocalHomeomorph.localInverseAt e).source :=
  (rfl)

/-- The chart through `y` is defined at `p y`. -/
theorem mem_automorphyCore_baseSet_self (y : E) : p y ∈ (hp.automorphyCore J hJ).baseSet y := by
  rw [automorphyCore_baseSet]
  exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source

/-- The preferred chart at `x` is the chart through a chosen point over `x`. -/
theorem automorphyCore_indexAt (x : X) :
    (hp.automorphyCore J hJ).indexAt x = Function.surjInv hp.surjective x :=
  (rfl)

/-- The transitions of the automorphy bundle evaluate `J` on the deck transformations and
the source local sections. -/
@[simp]
theorem automorphyCore_coordChange (e e' : E) (x : X) :
    (hp.automorphyCore J hJ).coordChange e e' x =
      (J (hp.deckChange e e' x) (hp.isLocalHomeomorph.localInverseAt e x)).val :=
  (rfl)

/-! ### Sections as equivariant functions -/

/-- Passing from the chart through `y` to the chart through `g • y` at `p y` applies `J g`. -/
private theorem automorphyCore_coordChange_smul {e : E}
    (he : p y ∈ (hp.automorphyCore J hJ).baseSet e) (g : G) (v : F) :
    (hp.automorphyCore J hJ).coordChange e (g • y) (p y) v =
      (J g y).val ((hp.automorphyCore J hJ).coordChange e y (p y) v) := by
  have hmem := hp.mem_automorphyCore_baseSet_self J hJ (g • y)
  rw [hp.map_smul] at hmem
  rw [← (hp.automorphyCore J hJ).coordChange_comp _ y (g • y) (p y)
    ⟨⟨he, hp.mem_automorphyCore_baseSet_self J hJ y⟩, hmem⟩,
    automorphyCore_coordChange, deckChange_self_smul,
    IsLocalHomeomorph.localInverseAt_apply_self]

/-- The equivariance of the coordinates of a section in the charts through the points of `E`. -/
private theorem localTriv_automorphyCore_smul (σ : ∀ x, (hp.automorphyCore J hJ).Fiber x) (g : G)
    (y : E) :
    ((hp.automorphyCore J hJ).localTriv (g • y) ⟨p (g • y), σ (p (g • y))⟩).2 =
      (J g y).val (((hp.automorphyCore J hJ).localTriv y ⟨p y, σ (p y)⟩).2) := by
  rw [hp.map_smul, VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply]
  exact hp.automorphyCore_coordChange_smul J hJ
    ((hp.automorphyCore J hJ).mem_baseSet_at _) g (σ (p y))

/-- Set-theoretic sections of the bundle attached to `J` are the same as `J`-equivariant
functions on `E`. The function attached to `σ` sends `y` to the coordinate of `σ (p y)` in
the chart through `y`. -/
noncomputable def automorphySectionEquiv :
    (∀ x, (hp.automorphyCore J hJ).Fiber x) ≃ₗ[𝕜]
      J.sections 𝕜 F where
  toFun σ := ⟨fun y ↦ ((hp.automorphyCore J hJ).localTriv y ⟨p y, σ (p y)⟩).2,
    AutomorphyFactor.mem_sections_iff.2 (hp.localTriv_automorphyCore_smul J hJ σ)⟩
  invFun f x := (f : E → F) ((hp.automorphyCore J hJ).indexAt x)
  left_inv σ := funext fun x ↦ by
    have hx : p ((hp.automorphyCore J hJ).indexAt x) = x := Function.surjInv_eq hp.surjective x
    simp only [VectorBundleCore.localTriv_apply]
    rw [hx]
    exact (hp.automorphyCore J hJ).coordChange_self _ x
      ((hp.automorphyCore J hJ).mem_baseSet_at x) (σ x)
  right_inv f := by
    obtain ⟨f, hf⟩ := f
    refine Subtype.ext (funext fun y ↦ ?_)
    simp only [VectorBundleCore.localTriv_apply, automorphyCore_coordChange]
    have hz : p ((hp.automorphyCore J hJ).indexAt (p y)) = p y :=
      Function.surjInv_eq hp.surjective _
    generalize (hp.automorphyCore J hJ).indexAt (p y) = z at hz ⊢
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hz.symm
    rw [hp.map_smul, deckChange_self_smul, IsLocalHomeomorph.localInverseAt_apply_self]
    exact (AutomorphyFactor.mem_sections_iff.1 hf g z).symm
  map_add' σ τ := by
    apply Subtype.ext
    funext y
    simp only [VectorBundleCore.localTriv_apply, Pi.add_apply]
    exact map_add _ _ _
  map_smul' c σ := by
    apply Subtype.ext
    funext y
    simp only [VectorBundleCore.localTriv_apply, Pi.smul_apply]
    exact map_smul _ _ _

/-- The equivariant function attached to a section sends `y` to the coordinate of the section at
`p y` in the chart through `y`. -/
@[simp]
theorem automorphySectionEquiv_apply_coe (σ : ∀ x, (hp.automorphyCore J hJ).Fiber x) (y : E) :
    (hp.automorphySectionEquiv J hJ σ : E → F) y =
      ((hp.automorphyCore J hJ).localTriv y ⟨p y, σ (p y)⟩).2 :=
  (rfl)

/-- The section attached to an equivariant function `f` takes at `x` the value of `f` at the
point chosen over `x`, read in the preferred chart at `x`. -/
@[simp]
theorem automorphySectionEquiv_symm_apply
    (f : J.sections 𝕜 F) (x : X) :
    (hp.automorphySectionEquiv J hJ).symm f x = (f : E → F) ((hp.automorphyCore J hJ).indexAt x) :=
  (rfl)

/-- Over the domain of the chart through `y`, a section reads, in that chart, as the
corresponding equivariant function composed with the local section of `p` through `y`. -/
theorem localTriv_automorphyCore_apply_snd (σ : ∀ x, (hp.automorphyCore J hJ).Fiber x) {y : E}
    {x : X} (hx : x ∈ (hp.isLocalHomeomorph.localInverseAt y).source) :
    ((hp.automorphyCore J hJ).localTriv y ⟨x, σ x⟩).2 =
      (hp.automorphySectionEquiv J hJ σ : E → F) (hp.isLocalHomeomorph.localInverseAt y x) := by
  have hz := hp.isLocalHomeomorph.apply_localInverseAt_of_mem hx
  rw [automorphySectionEquiv_apply_coe, VectorBundleCore.localTriv_apply,
    VectorBundleCore.localTriv_apply, hz]
  rw [automorphyCore_coordChange, automorphyCore_coordChange,
    hp.deckChange_localInverseAt_right hx]

/-- Near `y`, the coordinates in the chart through `y`, pulled back along `p`, agree with
the equivariant function of the section. -/
theorem eventuallyEq_localTriv_automorphySectionEquiv
    (σ : ∀ x, (hp.automorphyCore J hJ).Fiber x) (y : E) :
    ((fun x ↦ ((hp.automorphyCore J hJ).localTriv y ⟨x, σ x⟩).2) ∘ p) =ᶠ[𝓝 y]
      (hp.automorphySectionEquiv J hJ σ : E → F) := by
  set s := hp.isLocalHomeomorph.localInverseAt y
  filter_upwards [s.open_target.mem_nhds (hp.isLocalHomeomorph.self_mem_localInverseAt_target)]
    with z hz
  have hsource := s.map_target hz
  have hinv := s.right_inv hz
  rw [hp.isLocalHomeomorph.localInverseAt_symm] at hsource hinv
  rw [Function.comp_apply, hp.localTriv_automorphyCore_apply_snd J hJ σ hsource, hinv]

/-- **Equivariant functions with prescribed germs.** Every function `f : E → F` agrees near `y` with
the equivariant function of a section of the automorphy bundle: the section which is `f` in the
chart through `y`. -/
theorem exists_automorphySectionEquiv_eventuallyEq (f : E → F) (y : E) :
    ∃ σ : ∀ x, (hp.automorphyCore J hJ).Fiber x,
      (hp.automorphySectionEquiv J hJ σ : E → F) =ᶠ[𝓝 y] f := by
  set s := hp.isLocalHomeomorph.localInverseAt y
  refine ⟨fun x ↦ ((hp.automorphyCore J hJ).localTriv y).symm x (f (s x)), ?_⟩
  refine (hp.eventuallyEq_localTriv_automorphySectionEquiv J hJ _ y).symm.trans ?_
  filter_upwards [s.open_target.mem_nhds hp.isLocalHomeomorph.self_mem_localInverseAt_target,
    hp.isLocalHomeomorph.localInverseAt_comp_eventuallyEq continuousAt_id
      hp.isLocalHomeomorph.self_mem_localInverseAt_target .rfl] with z hz hinv
  have hsource := hp.isLocalHomeomorph.apply_mem_localInverseAt_source_of_mem_target hz
  rw [Function.comp_apply, Trivialization.apply_mk_symm _ (by
    rwa [automorphyCore_localTriv_baseSet])]
  exact congrArg f hinv

/-- The section attached to an equivariant function `f` reads as `x ↦ f (localInverseAt y x)` in
the chart through `y`. -/
theorem localTriv_automorphySectionEquiv_symm_apply_snd
    (f : J.sections 𝕜 F) {y : E} {x : X}
    (hx : x ∈ (hp.isLocalHomeomorph.localInverseAt y).source) :
    ((hp.automorphyCore J hJ).localTriv y ⟨x, (hp.automorphySectionEquiv J hJ).symm f x⟩).2 =
      (f : E → F) (hp.isLocalHomeomorph.localInverseAt y x) := by
  rw [hp.localTriv_automorphyCore_apply_snd J hJ ((hp.automorphySectionEquiv J hJ).symm f) hx,
    LinearEquiv.apply_symm_apply]

/-- The equivariant function attached to a section vanishes at `y` exactly when the section
vanishes at `p y`. -/
theorem automorphySectionEquiv_apply_eq_zero_iff (σ : ∀ x, (hp.automorphyCore J hJ).Fiber x)
    (y : E) : (hp.automorphySectionEquiv J hJ σ : E → F) y = 0 ↔ σ (p y) = 0 := by
  have hy : p y ∈ ((hp.automorphyCore J hJ).localTriv y).baseSet := by
    rw [automorphyCore_localTriv_baseSet]
    exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  rw [automorphySectionEquiv_apply_coe,
    Trivialization.apply_eq_prod_continuousLinearEquivAt 𝕜 _ _ hy]
  exact (((hp.automorphyCore J hJ).localTriv y).continuousLinearEquivAt 𝕜 (p y) hy).map_eq_zero_iff

/-! ### The total space as a quotient of `E × F` -/

/-- The point of the automorphy bundle `E ×_G F` represented by `(y, v) ∈ E × F`: the point over
`p y` whose coordinate in the chart through `y` is `v`
(`IsQuotientCoveringMap.localTriv_automorphyMk_self`). Two pairs represent the same point exactly
when they lie in one orbit of `g • (y, v) = (g • y, J g y v)`
(`IsQuotientCoveringMap.automorphyMk_eq_automorphyMk_iff`), and this map is an open quotient map
(`IsQuotientCoveringMap.isOpenQuotientMap_automorphyMk`), so the total space is the quotient of
`E × F` by that action. -/
noncomputable def automorphyMk (q : E × F) : (hp.automorphyCore J hJ).TotalSpace :=
  let Z := hp.automorphyCore J hJ
  ⟨p q.1, Z.coordChange q.1 (Z.indexAt (p q.1)) (p q.1) q.2⟩

/-- The point represented by `(y, v)` lies over `p y`. -/
@[simp]
theorem automorphyMk_proj (q : E × F) : (hp.automorphyMk J hJ q).proj = p q.1 :=
  (rfl)

/-- The representative in preferred coordinates uses the transition to the chosen lift. -/
theorem automorphyMk_mk (y : E) (v : F) :
    hp.automorphyMk J hJ (y, v) =
      ⟨p y, (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y).val v⟩ := by
  simp only [automorphyMk, automorphyCore_coordChange, automorphyCore_indexAt,
    IsLocalHomeomorph.localInverseAt_apply_self]

/-- The point represented by `(y, v)` is the point with coordinates `(p y, v)` in the chart
through `y`. -/
theorem automorphyMk_eq_localTriv_symm (y : E) (v : F) :
    hp.automorphyMk J hJ (y, v) =
      ((hp.automorphyCore J hJ).localTriv y).toOpenPartialHomeomorph.symm (p y, v) := by
  rw [VectorBundleCore.localTriv_symm_fst]
  rfl

/-- In the chart through `e`, the point represented by `(y, v)` has coordinate
`coordChange y e (p y) v`. -/
theorem localTriv_automorphyMk {e y : E} (he : p y ∈ (hp.automorphyCore J hJ).baseSet e) (v : F) :
    (hp.automorphyCore J hJ).localTriv e (hp.automorphyMk J hJ (y, v)) =
      (p y, (hp.automorphyCore J hJ).coordChange y e (p y) v) := by
  rw [VectorBundleCore.localTriv_apply]
  exact Prod.ext rfl ((hp.automorphyCore J hJ).coordChange_comp _ _ _ (p y)
    ⟨⟨hp.mem_automorphyCore_baseSet_self J hJ y, (hp.automorphyCore J hJ).mem_baseSet_at _⟩, he⟩ v)

/-- In the chart through `y`, the point represented by `(y, v)` has coordinate `v`. -/
theorem localTriv_automorphyMk_self (y : E) (v : F) :
    (hp.automorphyCore J hJ).localTriv y (hp.automorphyMk J hJ (y, v)) = (p y, v) := by
  rw [hp.localTriv_automorphyMk J hJ (hp.mem_automorphyCore_baseSet_self J hJ y),
    (hp.automorphyCore J hJ).coordChange_self _ _ (hp.mem_automorphyCore_baseSet_self J hJ y)]

/-- Near `e`, along the local section of `p` through `e`, the chart through `e` reads the point
represented by `(y, v)` as `(p y, v)`. -/
theorem localTriv_automorphyMk_of_mem_target {e y : E}
    (hy : y ∈ (hp.isLocalHomeomorph.localInverseAt e).target) (v : F) :
    (hp.automorphyCore J hJ).localTriv e (hp.automorphyMk J hJ (y, v)) = (p y, v) := by
  have he : p y ∈ (hp.automorphyCore J hJ).baseSet e := by
    rw [automorphyCore_baseSet]
    exact hp.isLocalHomeomorph.apply_mem_localInverseAt_source_of_mem_target hy
  rw [hp.localTriv_automorphyMk J hJ he, automorphyCore_coordChange,
    hp.deckChange_eq_one_of_mem_target hy, J.map_one, Units.val_one, one_apply_eq_self]

/-- Two pairs with the same first component represent the same point only if they are equal. -/
@[simp]
theorem automorphyMk_right_inj {y : E} {v v' : F} :
    hp.automorphyMk J hJ (y, v) = hp.automorphyMk J hJ (y, v') ↔ v = v' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa only [localTriv_automorphyMk_self] using
    congrArg (fun z ↦ ((hp.automorphyCore J hJ).localTriv y z).2) h

/-- The pairs `(y, v)` and `g • (y, v) = (g • y, J g y v)` represent the same point. -/
@[simp]
theorem automorphyMk_smul (g : G) (y : E) (v : F) :
    hp.automorphyMk J hJ (g • y, (J g y).val v) = hp.automorphyMk J hJ (y, v) := by
  have hy := hp.mem_automorphyCore_baseSet_self J hJ y
  have hgy := hp.mem_automorphyCore_baseSet_self J hJ (g • y)
  rw [hp.map_smul] at hgy
  refine ((hp.automorphyCore J hJ).localTriv (g • y)).eq_of_apply_eq
    (by rwa [automorphyMk_proj, hp.map_smul]) hgy ?_
  rw [localTriv_automorphyMk_self, hp.localTriv_automorphyMk J hJ hgy,
    hp.automorphyCore_coordChange_smul J hJ hy, (hp.automorphyCore J hJ).coordChange_self _ _ hy,
    hp.map_smul]

/-- **The fibres of `E × F → E ×_G F` are the orbits** of `g • (y, v) = (g • y, J g y v)`. -/
theorem automorphyMk_eq_automorphyMk_iff {y y' : E} {v v' : F} :
    hp.automorphyMk J hJ (y, v) = hp.automorphyMk J hJ (y', v') ↔
      ∃ g : G, g • y = y' ∧ (J g y).val v = v' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 (congrArg Bundle.TotalSpace.proj h).symm
    rw [← hp.automorphyMk_smul J hJ g y v, automorphyMk_right_inj] at h
    exact ⟨g, rfl, h⟩
  · rintro ⟨g, rfl, rfl⟩
    exact (hp.automorphyMk_smul J hJ g y v).symm

/-- Every point of the automorphy bundle is represented by a pair in `E × F`. -/
theorem automorphyMk_surjective : Function.Surjective (hp.automorphyMk J hJ) := by
  rintro ⟨x, (w : F)⟩
  have hx : p ((hp.automorphyCore J hJ).indexAt x) = x := by
    rw [automorphyCore_indexAt]
    exact Function.surjInv_eq hp.surjective x
  have hmem := (hp.automorphyCore J hJ).mem_baseSet_at x
  refine ⟨((hp.automorphyCore J hJ).indexAt x, w),
    ((hp.automorphyCore J hJ).localTriv _).eq_of_apply_eq (by rwa [automorphyMk_proj, hx]) hmem ?_⟩
  rw [localTriv_automorphyMk_self, VectorBundleCore.localTriv_apply, hx]
  exact Prod.ext rfl ((hp.automorphyCore J hJ).coordChange_self _ x hmem w).symm

/-- The pair `(y, f y)`, for the equivariant function `f` attached to a section `σ`, represents
the value of `σ` at `p y`. -/
theorem automorphyMk_automorphySectionEquiv (σ : ∀ x, (hp.automorphyCore J hJ).Fiber x) (y : E) :
    hp.automorphyMk J hJ (y, (hp.automorphySectionEquiv J hJ σ : E → F) y) = ⟨p y, σ (p y)⟩ := by
  have hy := hp.mem_automorphyCore_baseSet_self J hJ y
  refine ((hp.automorphyCore J hJ).localTriv y).eq_of_apply_eq hy hy ?_
  rw [localTriv_automorphyMk_self, automorphySectionEquiv_apply_coe]
  exact ((hp.automorphyCore J hJ).localTriv y).mk_proj_snd' (x := ⟨p y, σ (p y)⟩) hy

/-- **The map `E × F → E ×_G F` is a local homeomorphism.** Near `(e, v)`, it is the inverse of
the chart through `e` composed with `p × id`, restricted to the image of the local section of `p`
through `e`. -/
theorem isLocalHomeomorph_automorphyMk : IsLocalHomeomorph (hp.automorphyMk J hJ) := by
  refine IsLocalHomeomorph.mk _ fun q ↦ ?_
  set s := hp.isLocalHomeomorph.localInverseAt q.1
  set T := (hp.automorphyCore J hJ).localTriv q.1
  refine ⟨(s.symm.prod (OpenPartialHomeomorph.refl F)).trans T.toOpenPartialHomeomorph.symm,
    ?_, ?_⟩
  · refine ⟨⟨hp.isLocalHomeomorph.self_mem_localInverseAt_target, trivial⟩, (T.mem_target).2 ?_⟩
    simp only [s, OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.prod_apply,
      IsLocalHomeomorph.localInverseAt_symm]
    exact hp.mem_automorphyCore_baseSet_self J hJ q.1
  · rintro ⟨y, v⟩ hq
    have hy' : y ∈ s.target := by
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
        OpenPartialHomeomorph.symm_source, mem_inter_iff, mem_prod] at hq
      exact hq.1.1
    have hsrc : hp.automorphyMk J hJ (y, v) ∈ T.source := by
      rw [VectorBundleCore.mem_localTriv_source, automorphyMk_proj, automorphyCore_baseSet]
      exact hp.isLocalHomeomorph.apply_mem_localInverseAt_source_of_mem_target hy'
    simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.prod_apply,
      OpenPartialHomeomorph.refl_apply, id_eq, Function.comp_apply, s,
      IsLocalHomeomorph.localInverseAt_symm]
    rw [← hp.localTriv_automorphyMk_of_mem_target J hJ hy' v]
    exact (T.toOpenPartialHomeomorph.left_inv hsrc).symm

/-- **The total space of `E ×_G F` is the quotient of `E × F`** by `g • (y, v) = (g • y, J g y v)`:
the map `E × F → E ×_G F` is an open quotient map, whose fibres are the orbits by
`IsQuotientCoveringMap.automorphyMk_eq_automorphyMk_iff`. -/
theorem isOpenQuotientMap_automorphyMk : IsOpenQuotientMap (hp.automorphyMk J hJ) :=
  ⟨hp.automorphyMk_surjective J hJ, (hp.isLocalHomeomorph_automorphyMk J hJ).continuous,
    (hp.isLocalHomeomorph_automorphyMk J hJ).isOpenMap⟩

omit [TopologicalSpace E] in
private theorem automorphyMulAction_one {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ)
    (y : E) (v : F) :
    (J 1 y).val.toLinearMap.toAddMonoidHom v = v := by
  simp only [J.map_one, Units.val_one, LinearMap.toAddMonoidHom_coe,
    ContinuousLinearMap.coe_coe, one_apply_eq_self]

omit [TopologicalSpace E] in
private theorem automorphyMulAction_mul {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ)
    (g h : G) (y : E) (v : F) :
    (J (g * h) y).val.toLinearMap.toAddMonoidHom v =
      (J g (h • y)).val.toLinearMap.toAddMonoidHom ((J h y).val.toLinearMap.toAddMonoidHom v) := by
  simp only [LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearMap.comp_apply, factor_val_comp]

omit [TopologicalSpace E] in
variable (E) in
/-- The relation on `E × F` identifying `(y, v)` with `(g • y, J g y v)` for every `g : G`. For a
quotient covering `p : E → X`, its quotient is the total space of the automorphy bundle
(`IsQuotientCoveringMap.automorphyQuotientHomeomorph`). -/
def _root_.TauCeti.automorphyOrbitRel : Setoid (E × F) :=
  @MulAction.orbitRel G (E × F) _
    (TauCeti.linearCocycleMulAction (fun g y ↦ (J g y).val.toLinearMap.toAddMonoidHom)
      (automorphyMulAction_one J) (automorphyMulAction_mul J))

omit [TopologicalSpace E] in
/-- Two pairs are related by `TauCeti.automorphyOrbitRel` when they differ by the action of an
element of `G`. -/
theorem _root_.TauCeti.automorphyOrbitRel_iff {q q' : E × F} :
    TauCeti.automorphyOrbitRel E J q q' ↔
      ∃ g : G, g • q.1 = q'.1 ∧ (J g q.1).val q.2 = q'.2 := by
  let _ := TauCeti.linearCocycleMulAction (fun g y ↦ (J g y).val.toLinearMap.toAddMonoidHom)
    (automorphyMulAction_one J) (automorphyMulAction_mul J)
  rw [TauCeti.automorphyOrbitRel, Setoid.comm', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine exists_congr fun g ↦ ?_
  rw [TauCeti.linearCocycleMulAction_smul, Prod.ext_iff]
  simp only [LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe]

omit [TopologicalSpace E] in
/-- Passing to orbits preserves distinct vectors over a chosen lift if and only if its
whole point stabilizer acts trivially. This test also applies to nonfree effective actions. -/
theorem _root_.TauCeti.injective_automorphyOrbitRel_mk_iff (y : E) :
    Function.Injective (fun v : F ↦ Quotient.mk (TauCeti.automorphyOrbitRel E J) (y, v)) ↔
      ∀ g ∈ MulAction.stabilizer G y, J g y = 1 := by
  constructor
  · intro hinj g hg
    apply Units.ext
    ext v
    rw [Units.val_one, one_apply_eq_self]
    apply Eq.symm
    apply hinj
    exact Quotient.sound ((TauCeti.automorphyOrbitRel_iff J).2
      ⟨g, MulAction.mem_stabilizer_iff.mp hg, rfl⟩)
  · intro h v w hvw
    obtain ⟨g, hg, he⟩ := (TauCeti.automorphyOrbitRel_iff J).1 (Quotient.exact hvw)
    simpa only [h g (MulAction.mem_stabilizer_iff.mpr hg), Units.val_one,
      one_apply_eq_self] using he

/-- The orbit relation is the kernel of `E × F → E ×_G F`. -/
theorem automorphyOrbitRel_eq_ker :
    TauCeti.automorphyOrbitRel E J = Setoid.ker (hp.automorphyMk J hJ) :=
  Setoid.ext fun _ _ ↦
    (TauCeti.automorphyOrbitRel_iff J).trans (hp.automorphyMk_eq_automorphyMk_iff J hJ).symm

/-- The total space of the automorphy bundle is homeomorphic to the quotient of `E × F` by the
orbit relation `(y, v) ∼ (g • y, J g y v)`; the homeomorphism sends the class of `(y, v)` to the
point it represents (`IsQuotientCoveringMap.automorphyQuotientHomeomorph_mk`). -/
noncomputable def automorphyQuotientHomeomorph :
    Quotient (TauCeti.automorphyOrbitRel E J) ≃ₜ (hp.automorphyCore J hJ).TotalSpace :=
  (Homeomorph.Quotient.congrRight (Setoid.ext_iff.1 (hp.automorphyOrbitRel_eq_ker J hJ))).trans
    (Topology.IsQuotientMap.homeomorph
      (f := ⟨_, (hp.isLocalHomeomorph_automorphyMk J hJ).continuous⟩)
      (hp.isOpenQuotientMap_automorphyMk J hJ).isQuotientMap)

/-- The homeomorphism `automorphyQuotientHomeomorph` sends the class of `(y, v)` to the point it
represents. -/
@[simp]
theorem automorphyQuotientHomeomorph_mk (q : E × F) :
    hp.automorphyQuotientHomeomorph J hJ (Quotient.mk _ q) = hp.automorphyMk J hJ q := by
  rw [automorphyQuotientHomeomorph, Homeomorph.trans_apply, Homeomorph.Quotient.congrRight_mk,
    Topology.IsQuotientMap.homeomorph_apply]
  exact Setoid.kerLift_mk _ q

end AutomorphyCore

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Core

variable {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
  (hJ : ∀ g, Continuous fun y ↦ (J g y).val)

/-- The core restricted to the charts through the chosen lift of each base point. -/
noncomputable def automorphyPointIndexedCore : VectorBundleCore 𝕜 X (Fin r → 𝕜) X :=
  (hp.automorphyCore J hJ).reindexWith (Function.surjInv hp.surjective) id
    (fun x ↦ (hp.automorphyCore_indexAt J hJ x).symm)

@[simp] theorem automorphyPointIndexedCore_indexAt (x : X) :
    (hp.automorphyPointIndexedCore J hJ).indexAt x = x := by
  simp [automorphyPointIndexedCore]

/-- The finite-rank presentation of the automorphy bundle using the chart through the chosen lift
of each base point. -/
@[expose, implicit_reducible]
noncomputable def automorphyFiniteRankCore : FiniteRankBundleCore 𝕜 X where
  rank := r
  core := automorphyPointIndexedCore hp J hJ
  indexAt_eq := hp.automorphyPointIndexedCore_indexAt J hJ

@[simp] theorem rank_automorphyFiniteRankCore : (hp.automorphyFiniteRankCore J hJ).rank = r := rfl

theorem automorphyFiniteRankCore_baseSet (x : X) :
    (hp.automorphyFiniteRankCore J hJ).core.baseSet x =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source := by
  unfold automorphyFiniteRankCore automorphyPointIndexedCore
  exact (VectorBundleCore.reindexWith_baseSet _ _ _ _ x).trans (hp.automorphyCore_baseSet J hJ _)

@[simp] theorem automorphyFiniteRankCore_localTriv_baseSet (x : X) :
    ((hp.automorphyFiniteRankCore J hJ).core.localTriv x).baseSet =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source := by
  exact hp.automorphyFiniteRankCore_baseSet J hJ x

@[simp] theorem automorphyFiniteRankCore_coordChange (i j x : X) :
    (hp.automorphyFiniteRankCore J hJ).core.coordChange i j x =
      (J (hp.deckChange (Function.surjInv hp.surjective i) (Function.surjInv hp.surjective j) x)
        (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)).val := by
  simp [automorphyFiniteRankCore, automorphyPointIndexedCore]

end Core


section FiniteRankComparison

variable {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
  (hJ : ∀ g, Continuous fun y ↦ (J g y).val)

/-- The two cores give the same fiber coordinates in the preferred chart at each point. -/
theorem automorphyFiniteRankCore_trivializationAt_snd (b x : X) (v : Fin r → 𝕜) :
    (trivializationAt (Fin r → 𝕜) (hp.automorphyFiniteRankCore J hJ).core.Fiber b
      ⟨x, v⟩).2 =
    (trivializationAt (Fin r → 𝕜) (hp.automorphyCore J hJ).Fiber b ⟨x, v⟩).2 := by
  simp only [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
    VectorBundleCore.localTriv_apply, (hp.automorphyFiniteRankCore J hJ).indexAt_eq,
    automorphyCore_indexAt, automorphyCore_coordChange, automorphyFiniteRankCore_coordChange]

/-- The general automorphy core and its finite-rank presentation have the same total space in
preferred coordinates. -/
noncomputable def automorphyFiniteRankCoreHomeomorph :
    (hp.automorphyFiniteRankCore J hJ).core.TotalSpace ≃ₜ (hp.automorphyCore J hJ).TotalSpace :=
  ((hp.automorphyCore J hJ).reindexWithHomeomorph (Function.surjInv hp.surjective) id
    (fun x ↦ (hp.automorphyCore_indexAt J hJ x).symm)).symm

@[simp] theorem automorphyFiniteRankCoreHomeomorph_apply
    (z : (hp.automorphyFiniteRankCore J hJ).core.TotalSpace) :
    hp.automorphyFiniteRankCoreHomeomorph J hJ z = ⟨z.proj, z.snd⟩ := by
  exact VectorBundleCore.reindexWithHomeomorph_symm_apply _ _ _ _ z

@[simp] theorem automorphyFiniteRankCoreHomeomorph_symm_apply
    (z : (hp.automorphyCore J hJ).TotalSpace) :
    (hp.automorphyFiniteRankCoreHomeomorph J hJ).symm z = ⟨z.proj, z.snd⟩ := by
  exact VectorBundleCore.reindexWithHomeomorph_apply _ _ _ _ z

end FiniteRankComparison

section Morphisms

variable {r s : ℕ}
  (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
  (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
  (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
  (hK : ∀ g, Continuous fun y ↦ (K g y).val)

/-- Switching the chosen lift and `y` in the deck transformation inverts its factor. -/
private theorem automorphy_surjInv_eq_inv (y : E) :
    J (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y)) =
      (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y)⁻¹ := by
  have h := J.map_inv_smul (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y
  rw [hp.deckChange_surjInv_right_smul_self y] at h
  rw [hp.deckChange_symm]
  exact h

/-- Transport to the chosen lift and back acts as the identity at `y`. -/
private theorem automorphy_surjInv_comp (y : E) :
    (J (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y))).val.comp
      (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y).val =
      ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) := by
  rw [hp.automorphy_surjInv_eq_inv J y]
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
    Units.inv_mul (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y)

/-- Transport from the chosen lift through `y` and back acts as the identity at the lift. -/
private theorem automorphy_comp_surjInv (y : E) :
    (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y).val.comp
      (J (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y))).val =
      ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) := by
  rw [hp.automorphy_surjInv_eq_inv J y]
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
    Units.mul_inv (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y)

/-- The operator of a bundle morphism in the coordinates at a point of the covering space. -/
private noncomputable def homToEquivariant
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK)
    (y : E) : (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜 :=
  (K (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
    (Function.surjInv hp.surjective (p y))).val.comp
    ((a.fiberMap (p y)).comp
      (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y).val)

private theorem homToEquivariant_smul
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) (g : G) (y : E) :
    (hp.homToEquivariant J hJ K hK a (g • y)).comp (J g y).val =
      (K g y).val.comp (hp.homToEquivariant J hJ K hK a y) := by
  dsimp only [homToEquivariant]; rw [hp.map_smul g]
  have hy := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y)
  have hgy := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := g • y)
  rw [hp.map_smul g] at hgy
  have he := hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective (p y)
  have hdcJ := hp.deckChange_mul_deckChange ⟨⟨hy, hgy⟩, he⟩
  rw [hp.deckChange_self_smul] at hdcJ
  have hJeq : (J (hp.deckChange (g • y) (Function.surjInv hp.surjective (p y)) (p y))
      (g • y)).val.comp (J g y).val =
      (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y).val := by
    rw [factor_val_comp, hdcJ]
  have hKeq : (K (hp.deckChange (Function.surjInv hp.surjective (p y)) (g • y) (p y))
      (Function.surjInv hp.surjective (p y))).val =
      (K g y).val.comp (K (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y))).val := by
    rw [hp.deckChange_smul_right he g, ← factor_val_comp, hp.deckChange_surjInv_left_smul_surjInv y]
  simp only [ContinuousLinearMap.comp_assoc, hJeq, hKeq]

/-- Near `y`, the upstairs operator at `z` equals the chart expression at `p z` composed
on the right with `J g z` and on the left with `K g⁻¹ (g • z)`, where `g` takes `y` to
the chosen lift of `p y`. -/
private theorem eventuallyEq_homToEquivariant
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) (y : E) :
    (fun z ↦ (K (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y))⁻¹
        (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y) • z)).val.comp
      (((hp.automorphyFiniteRankCore J hJ).core.inChartCoordinates
        (hp.automorphyFiniteRankCore K hK).core (p y) (p y) (p z) (a.fiberMap (p z))).comp
        (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) z).val)) =ᶠ[𝓝 y]
      hp.homToEquivariant J hJ K hK a := by
  set s₀ := hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective (p y))
  let g := hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)
  have : ContinuousConstSMul G E := hp.toContinuousConstSMul
  filter_upwards [(continuous_const_smul g).continuousAt (s₀.open_target.mem_nhds
    (by rw [hp.deckChange_surjInv_right_smul_self y]
        exact hp.isLocalHomeomorph.self_mem_localInverseAt_target))] with z hz
  have hpx : p z ∈ s₀.source := by
    simpa only [hp.map_smul g] using
      hp.isLocalHomeomorph.apply_mem_localInverseAt_source_of_mem_target hz
  have hinv : s₀ (p z) = g • z := by
    simpa only [s₀, IsLocalHomeomorph.localInverseAt_symm, hp.map_smul g] using s₀.right_inv hz
  rw [FiniteRankBundleCore.inChartCoordinates_core, automorphyFiniteRankCore_coordChange,
    automorphyFiniteRankCore_coordChange,
    hp.isLocalHomeomorph.localInverseAt_surjInv_apply_self hp.surjective]
  have h2 : (K (hp.deckChange (Function.surjInv hp.surjective (p z))
        (Function.surjInv hp.surjective (p y)) (p z))
      (Function.surjInv hp.surjective (p z))).val.comp
      ((a.fiberMap (p z)).comp (J (hp.deckChange (Function.surjInv hp.surjective (p y))
        (Function.surjInv hp.surjective (p z)) (p z)) (s₀ (p z))).val) =
      hp.homToEquivariant J hJ K hK a (s₀ (p z)) := by
    dsimp only [homToEquivariant]
    rw [hp.isLocalHomeomorph.apply_localInverseAt_of_mem hpx]
    rw [hp.deckChange_localInverseAt_right hpx, hp.deckChange_localInverseAt_left hpx]
  rw [h2, hinv]
  -- Fold the deck transformation back to `g` before applying equivariance.
  change (K g⁻¹ (g • z)).val.comp
      ((hp.homToEquivariant J hJ K hK a (g • z)).comp (J g z).val) = _
  rw [hp.homToEquivariant_smul J hJ K hK a g z, ← ContinuousLinearMap.comp_assoc,
    factor_val_comp, inv_mul_cancel, K.map_one, Units.val_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]

private theorem continuous_homToEquivariant
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) :
    Continuous (hp.homToEquivariant J hJ K hK a) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  let g := hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)
  have hmem : p y ∈ (hp.automorphyFiniteRankCore J hJ).core.baseSet (p y) ∩
      (hp.automorphyFiniteRankCore K hK).core.baseSet (p y) :=
    ⟨(hp.automorphyFiniteRankCore J hJ).mem_baseSet_self _,
      (hp.automorphyFiniteRankCore K hK).mem_baseSet_self _⟩
  have hchart : ContinuousAt (fun z ↦ (hp.automorphyFiniteRankCore J hJ).core.inChartCoordinates
      (hp.automorphyFiniteRankCore K hK).core (p y) (p y) (p z) (a.fiberMap (p z))) y :=
    ((VectorBundleCore.continuousOn_inChartCoordinates
      (Z := (hp.automorphyFiniteRankCore J hJ).core)
      (W := (hp.automorphyFiniteRankCore K hK).core) (i := p y) (j := p y)
      a.continuous_fiberMap.continuousOn).continuousAt
      ((((hp.automorphyFiniteRankCore J hJ).core.isOpen_baseSet _).inter
        ((hp.automorphyFiniteRankCore K hK).core.isOpen_baseSet _)).mem_nhds hmem)).comp
      hp.continuous.continuousAt
  have : ContinuousConstSMul G E := hp.toContinuousConstSMul
  exact (((hK g⁻¹).comp (continuous_const_smul g)).continuousAt.clm_comp
    (hchart.clm_comp (hJ g).continuousAt)).congr_of_eventuallyEq
      (hp.eventuallyEq_homToEquivariant J hJ K hK a y).symm

private theorem equivariant_totalSpaceMap_mk
    (H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜)
    (hH : ∀ (g : G) (y : E), (H (g • y)).comp (J g y).val = (K g y).val.comp (H y))
    (y : E) (v : Fin r → 𝕜) :
    (⟨p y, H (Function.surjInv hp.surjective (p y)) (hp.automorphyMk J hJ (y, v)).snd⟩ :
      (hp.automorphyCore K hK).TotalSpace) = hp.automorphyMk K hK (y, H y v) := by
  rw [hp.automorphyMk_mk J hJ, hp.automorphyMk_mk K hK]
  let g := hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)
  have heq := congrFun (congrArg DFunLike.coe (hH g y)) v
  rw [hp.deckChange_surjInv_right_smul_self y] at heq
  exact congrArg (TotalSpace.mk' _ (p y)) heq

private noncomputable def equivariantToHom
    (H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) (hHc : Continuous H)
    (hHeq : ∀ (g : G) (y : E), (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)) :
    hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK := by
  let f := H ∘ Function.surjInv hp.surjective
  let A := hp.automorphyFiniteRankCoreHomeomorph J hJ
  let B := hp.automorphyFiniteRankCoreHomeomorph K hK
  refine CoordinateHom.ofContinuousTotalSpacePi _ _ f ?_
  have h : Continuous (fun z : (hp.automorphyCore J hJ).TotalSpace ↦
      (⟨z.proj, f z.proj z.snd⟩ : (hp.automorphyCore K hK).TotalSpace)) := by
    rw [(hp.isOpenQuotientMap_automorphyMk J hJ).isQuotientMap.continuous_iff]
    refine ((hp.isOpenQuotientMap_automorphyMk K hK).continuous.comp
      (continuous_fst.prodMk ((hHc.comp continuous_fst).clm_apply continuous_snd))).congr ?_
    rintro ⟨y, v⟩
    exact (equivariant_totalSpaceMap_mk hp J hJ K hK H hHeq y v).symm
  exact (B.symm.continuous.comp (h.comp A.continuous)).congr fun z ↦ by
    simp only [Function.comp_apply, A, B, automorphyFiniteRankCoreHomeomorph_apply,
      automorphyFiniteRankCoreHomeomorph_symm_apply]
    rw [hp.automorphyFiniteRankCoreHomeomorph_apply J hJ z]

private theorem equivariantToHom_fiberMap
    (H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) (hHc : Continuous H)
    (hHeq : ∀ (g : G) (y : E), (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)) (x : X) :
    (equivariantToHom hp J hJ K hK H hHc hHeq).fiberMap x =
      H (Function.surjInv hp.surjective x) :=
  CoordinateHom.fiberMap_ofContinuousTotalSpacePi _ _ _ _ x

/-- Bundle morphisms `V_J ⟶ V_K` correspond bijectively to continuous equivariant operator
families `H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜` with `H (g • y) ∘ J g y = K g y ∘ H y`. -/
noncomputable def automorphyHomEquiv :
    (hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) ≃
      {H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜 // Continuous H ∧ ∀ (g : G) (y : E),
        (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)} where
  toFun a := ⟨hp.homToEquivariant J hJ K hK a,
    hp.continuous_homToEquivariant J hJ K hK a, hp.homToEquivariant_smul J hJ K hK a⟩
  invFun H := hp.equivariantToHom J hJ K hK H.val H.property.1 H.property.2
  left_inv a := FiniteRankBundleCore.hom_ext fun x ↦ by
    rw [hp.equivariantToHom_fiberMap]; dsimp only [homToEquivariant]
    have hx : p (Function.surjInv hp.surjective x) = x := Function.surjInv_eq hp.surjective x
    simp only [hx, hp.deckChange_self, J.map_one,
      K.map_one, Units.val_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id]
  right_inv H := Subtype.ext <| funext fun y ↦ by
    dsimp only [homToEquivariant]; rw [hp.equivariantToHom_fiberMap]
    have hH := H.property.2 (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
      (Function.surjInv hp.surjective (p y))
    rw [hp.deckChange_surjInv_left_smul_surjInv y] at hH
    have hmul := congrArg (· ∘L (J (hp.deckChange y (Function.surjInv hp.surjective (p y))
      (p y)) y).val) hH
    rw [ContinuousLinearMap.comp_assoc, hp.automorphy_surjInv_comp J y,
      ContinuousLinearMap.comp_id] at hmul
    exact hmul.symm

/-- The operator upstairs is the fiber map conjugated by the two chart changes. -/
theorem automorphyHomEquiv_apply
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) (y : E) :
    (hp.automorphyHomEquiv J hJ K hK a).val y =
      (K (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y))).val.comp
        ((a.fiberMap (p y)).comp
          (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y).val) := (rfl)

/-- Near `y`, the upstairs operator at `z` equals the chart expression at `p z` composed
on the right with `J g z` and on the left with `K g⁻¹ (g • z)`, where `g` takes `y` to
the chosen lift of `p y`. -/
theorem eventuallyEq_automorphyHomEquiv
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) (y : E) :
    (fun z ↦ (K (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y))⁻¹
        (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y) • z)).val.comp
      (((hp.automorphyFiniteRankCore J hJ).core.inChartCoordinates
        (hp.automorphyFiniteRankCore K hK).core (p y) (p y) (p z) (a.fiberMap (p z))).comp
        (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) z).val)) =ᶠ[𝓝 y]
      (hp.automorphyHomEquiv J hJ K hK a).val :=
  eventuallyEq_homToEquivariant hp J hJ K hK a y

/-- The descended fibre map is the upstairs operator evaluated at the chosen lift. -/
@[simp] theorem automorphyHomEquiv_symm_apply_fiberMap
    (H : {H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜 // Continuous H ∧ ∀ (g : G) (y : E),
      (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)}) (x : X) :
    ((hp.automorphyHomEquiv J hJ K hK).symm H).fiberMap x =
      H.val (Function.surjInv hp.surjective x) :=
  equivariantToHom_fiberMap hp J hJ K hK H.val H.property.1 H.property.2 x

/-- A bundle morphism acts on every quotient representative by its upstairs operator. -/
theorem automorphyHomEquiv_totalSpaceMap_mk
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK)
    (y : E) (v : Fin r → 𝕜) :
    hp.automorphyFiniteRankCoreHomeomorph K hK
        (a.totalSpaceMap ((hp.automorphyFiniteRankCoreHomeomorph J hJ).symm
          (hp.automorphyMk J hJ (y, v)))) =
      hp.automorphyMk K hK (y, (hp.automorphyHomEquiv J hJ K hK a).val y v) := by
  let H := hp.automorphyHomEquiv J hJ K hK a
  have ha : (hp.automorphyHomEquiv J hJ K hK).symm H = a :=
    Equiv.symm_apply_apply (hp.automorphyHomEquiv J hJ K hK) a
  have hf := hp.automorphyHomEquiv_symm_apply_fiberMap J hJ K hK H (p y)
  rw [ha] at hf
  let w : Fin r → 𝕜 := (hp.automorphyMk J hJ (y, v)).snd
  have hw : (hp.automorphyFiniteRankCoreHomeomorph J hJ).symm
      (hp.automorphyMk J hJ (y, v)) = ⟨p y, w⟩ := by
    rw [hp.automorphyFiniteRankCoreHomeomorph_symm_apply J hJ, automorphyMk_proj]
  rw [hw]
  rw [a.totalSpaceMap_mk (p y) w, hp.automorphyFiniteRankCoreHomeomorph_apply K hK, hf]
  exact equivariant_totalSpaceMap_mk hp J hJ K hK H.val H.property.2 y v

/-- The upstairs operator evaluated at the chosen lift agrees with the fibre map. -/
@[simp] theorem automorphyHomEquiv_apply_fiberMap
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) (x : X) :
    ((hp.automorphyHomEquiv J hJ K hK a).val (Function.surjInv hp.surjective x)) =
      a.fiberMap x := by
  have hx := hp.automorphyHomEquiv_symm_apply_fiberMap J hJ K hK
    (hp.automorphyHomEquiv J hJ K hK a) x
  rw [Equiv.symm_apply_apply] at hx
  exact hx.symm

/-- The upstairs operator of the identity is the identity. -/
@[simp] theorem automorphyHomEquiv_id :
    (hp.automorphyHomEquiv J hJ J hJ (𝟙 _)).val = fun _ ↦ ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) := by
  funext y; simp only [automorphyHomEquiv_apply]
  rw [FiniteRankBundleCore.fiberMap_id, ContinuousLinearMap.id_comp,
    hp.automorphy_surjInv_comp J y]

/-- Composition of bundle maps corresponds to pointwise composition upstairs. -/
@[simp] theorem automorphyHomEquiv_comp {t : ℕ}
    {L : AutomorphyFactor G E ((Fin t → 𝕜) →L[𝕜] Fin t → 𝕜)ˣ}
    {hL : ∀ g, Continuous fun y ↦ (L g y).val}
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK)
    (b : hp.automorphyFiniteRankCore K hK ⟶ hp.automorphyFiniteRankCore L hL) (y : E) :
    (hp.automorphyHomEquiv J hJ L hL (a ≫ b)).val y =
      ((hp.automorphyHomEquiv K hK L hL b).val y).comp
        ((hp.automorphyHomEquiv J hJ K hK a).val y) := by
  simp only [automorphyHomEquiv_apply]
  rw [FiniteRankBundleCore.fiberMap_comp]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (K _ y).val (K _ _).val,
    hp.automorphy_comp_surjInv K y, ContinuousLinearMap.id_comp]

/-- In charts `i` and `j`, the chart operator of a bundle morphism `a` is the target transition
from `i` to `j` composed with the equivariant family evaluated along the `i`-section. -/
theorem inChartCoordinates_automorphyHomEquiv
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK)
    {i j x : X} (hi : x ∈ (hp.automorphyFiniteRankCore J hJ).core.baseSet i)
    (hj : x ∈ (hp.automorphyFiniteRankCore K hK).core.baseSet j) :
    (hp.automorphyFiniteRankCore J hJ).core.inChartCoordinates
        (hp.automorphyFiniteRankCore K hK).core i j x (a.fiberMap x) =
      ((hp.automorphyFiniteRankCore K hK).core.coordChange i j x).comp
        ((hp.automorphyHomEquiv J hJ K hK a).val
          (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)) := by
  let e := Function.surjInv hp.surjective i
  let z := hp.isLocalHomeomorph.localInverseAt e x
  have hiK : x ∈ (hp.automorphyFiniteRankCore K hK).core.baseSet i := by
    simpa only [automorphyFiniteRankCore_baseSet] using hi
  rw [hp.automorphyFiniteRankCore_baseSet J hJ] at hi
  have hz : p z = x := hp.isLocalHomeomorph.apply_localInverseAt_of_mem hi
  rw [FiniteRankBundleCore.inChartCoordinates_core]
  simp only [automorphyHomEquiv_apply]
  rw [hz, hp.deckChange_localInverseAt_right hi, hp.deckChange_localInverseAt_left hi]
  -- The target transport through chart `i` composes to the transition to chart `j`.
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply, automorphyFiniteRankCore_coordChange,
    hp.isLocalHomeomorph.localInverseAt_surjInv_apply_self hp.surjective]
  have hv := (hp.automorphyFiniteRankCore K hK).core.coordChange_comp x i j x
    ⟨⟨(hp.automorphyFiniteRankCore K hK).mem_baseSet_self x, hiK⟩, hj⟩
      (a.fiberMap x ((hp.automorphyFiniteRankCore J hJ).core.coordChange i x x v))
  simpa only [automorphyFiniteRankCore_coordChange,
    hp.isLocalHomeomorph.localInverseAt_surjInv_apply_self hp.surjective] using hv.symm

end Morphisms


end IsQuotientCoveringMap
