/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map
public import TauCeti.Topology.CategoryTheory.QuiverTotal
public import TauCeti.Topology.ContinuousOn.Invariant
public import TauCeti.Topology.IsLocalHomeomorph.Basic
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Finite local arrow charts for proper étale presentations

Give the objects and the total arrows of a quiver their own topologies. If the source is a
local homeomorphism and the source-target map is proper, there are finitely many arrows between
any two objects. In particular, the isotropy of a category with these properties is finite
(`TauCeti.finite_aut_of_proper_source_target`).

If target is also a local homeomorphism and the arrow space is Hausdorff, the arrows at an
object admit pairwise disjoint open bisection neighborhoods. After shrinking the object
neighborhood, these bisections contain every arrow with both endpoints in that neighborhood.
This is the finite retained-arrow neighborhood needed to reconstruct local finite actions:
different isotropy arrows remain separate, even if their induced object maps coincide.

For a groupoid whose units and composition are also continuous, these bisections assemble into
a local action of the isotropy group (`TauCeti.exists_isotropy_action_of_proper_source_target`).
Following each bisection from a nearby source gives a local homeomorphism for each isotropy arrow
`g`. Continuity of composition makes these maps compose like `Aut x` near `x`, and an invariant
shrinking gives an open neighbourhood `U` with a continuous action of `Aut x`. The resulting
functor from the action groupoid `Aut x ⋉ U` is fully faithful and the inclusion on objects, so
it identifies `Aut x ⋉ U` with the full subgroupoid on `U`. The arrows of each label form an open
set, parametrized homeomorphically by their sources. The isotropy group acts with its
multiplication `g * h = h ≫ g`, and each isotropy arrow is its own label even when it acts
trivially near `x`.

For a category with continuous units, the identity arrows are open when the source is a local
homeomorphism, as the image of a continuous section of the source (`TauCeti.isOpen_range_unit`),
and closed when the source is continuous and the arrow space Hausdorff, as a retract of the arrow
space (`TauCeti.isClosed_range_unit`). So they are clopen in an étale category with Hausdorff
arrow space (`TauCeti.isClopen_range_unit`).

If the source is a local homeomorphism and the arrow space is second countable, only countably
many objects receive an arrow from a given object (`TauCeti.countable_setOf_nonempty_hom`). So
when a connected monoid acts continuously on completely regular T1 objects, it fixes an object
exactly when every `g • x` receives an arrow from `x`
(`TauCeti.mem_fixedPoints_iff_forall_nonempty_hom`). If the action also carries isomorphic
objects to isomorphic objects, the fixed objects are a union of isomorphism classes
(`TauCeti.isomorphismClasses_preimage_image_fixedPoints`), whose classes form a closed subset of
the coarse space (`TauCeti.isClosed_isomorphismClasses_image_fixedPoints`).

No new groupoid carrier or topology on individual hom types is introduced. The results apply
to native categorical groupoids through `Quiver.Total`, and only use the displayed topological
hypotheses. Inversion is never needed, and the neighbourhood statements need no composition.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Chapter 1.
-/

public section

open Set Topology

namespace TauCeti

section Quiver

variable {C : Type*} [Quiver C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- A proper source-target map and a locally homeomorphic source imply that each set of
arrows with prescribed endpoints is finite. No separation hypothesis is needed. -/
theorem finite_total_arrows_of_proper_source_target
    (hp : IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right)))
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (x y : C) :
    Set.Finite {a : Quiver.Total C | a.left = x ∧ a.right = y} := by
  have hc : IsCompact {a : Quiver.Total C | a.left = x ∧ a.right = y} := by
    simpa only [Set.preimage, Set.mem_singleton_iff, Prod.mk.injEq] using
      hp.isCompact_preimage (isCompact_singleton (x := (x, y)))
  exact hs.isLocallyInjective.finite_preimage_singleton_inter (s := Quiver.Total.right ⁻¹' {y}) hc

/-- Every hom type is finite in a quiver with proper source-target map and locally
homeomorphic source. Applied with equal endpoints, this gives finiteness of isotropy. -/
theorem finite_hom_of_proper_source_target
    (hp : IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right)))
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (x y : C) :
    Finite (x ⟶ y) := by
  have := (finite_total_arrows_of_proper_source_target hp hs x y).to_subtype
  exact Finite.of_injective (fun f : x ⟶ y ↦
    (⟨⟨x, y, f⟩, rfl, rfl⟩ : {a : Quiver.Total C // a.left = x ∧ a.right = y}))
    (by intro f g h; simpa using congrArg Subtype.val h)

/-- Near an object of a Hausdorff proper étale presentation, all arrows lie in finitely many
pairwise disjoint open bisections, one through each isotropy arrow. The bisections retain
actual arrows, not just the germs of the corresponding object maps. -/
theorem exists_disjoint_bisections_of_proper_source_target [T2Space (Quiver.Total C)]
    (hp : IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right)))
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C)) (x : C) :
    ∃ (U : Set C) (W : (x ⟶ x) → Set (Quiver.Total C)),
      IsOpen U ∧ x ∈ U ∧
      (∀ f, IsOpen (W f) ∧ (⟨x, x, f⟩ : Quiver.Total C) ∈ W f ∧
        IsOpenEmbedding ((W f).domRestrict Quiver.Total.left) ∧
        IsOpenEmbedding ((W f).domRestrict Quiver.Total.right)) ∧
      Pairwise (fun f g ↦ Disjoint (W f) (W g)) ∧
      ∀ a : Quiver.Total C, a.left ∈ U → a.right ∈ U → ∃! f, a ∈ W f := by
  classical
  let A := {a : Quiver.Total C | a.left = x ∧ a.right = x}
  have hA : A.Finite := finite_total_arrows_of_proper_source_target hp hs x x
  obtain ⟨O, hO, hdisj⟩ := hA.t2_separation
  have hb (a : Quiver.Total C) : ∃ W : Set (Quiver.Total C),
      IsOpen W ∧ a ∈ W ∧ W ⊆ O a ∧
      IsOpenEmbedding (W.domRestrict Quiver.Total.left) ∧
      IsOpenEmbedding (W.domRestrict Quiver.Total.right) := by
    obtain ⟨S, hS, hsS⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hs a
    obtain ⟨T, hT, htT⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp ht a
    obtain ⟨W, hWsub, hW, haW⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem hS hT) ((hO a).2.mem_nhds (hO a).1))
    refine ⟨W, hW, haW, fun b hb ↦ (hWsub hb).2, ?_, ?_⟩
    · exact hsS.comp (.inclusion (fun b hb ↦ (hWsub hb).1.1)
        (hW.preimage continuous_subtypeVal))
    · exact htT.comp (.inclusion (fun b hb ↦ (hWsub hb).1.2)
        (hW.preimage continuous_subtypeVal))
  choose B hBopen hBmem hBsub hBs hBt using hb
  let W (f : x ⟶ x) := B ⟨x, x, f⟩
  have hcover : ∀ a : Quiver.Total C, a.left = x → a.right = x → a ∈ ⋃ f, W f := by
    rintro ⟨a, b, f⟩ ha hb
    dsimp only at ha hb
    subst a b
    exact mem_iUnion.mpr ⟨f, hBmem _⟩
  have hpair : Pairwise (fun f g ↦ Disjoint (W f) (W g)) := by
    intro f g hfg
    apply (hdisj (by exact ⟨rfl, rfl⟩) (by exact ⟨rfl, rfl⟩) ?_).mono (hBsub _) (hBsub _)
    intro h
    exact hfg (by simpa using h)
  -- Closedness excludes every arrow outside these bisections near the whole isotropy fiber.
  have hnear := hp.isClosedMap.eventually_nhds_fiber (p := fun a ↦ a ∈ ⋃ f, W f) (x, x)
    (by
      intro a ha
      exact (isOpen_iUnion fun f ↦ hBopen ⟨x, x, f⟩).mem_nhds
        (hcover a (Prod.mk.inj ha).1 (Prod.mk.inj ha).2))
  obtain ⟨U, V, hU, hxU, hV, hxV, hUV⟩ := mem_nhds_prod_iff'.mp hnear
  refine ⟨U ∩ V, W, hU.inter hV, ⟨hxU, hxV⟩,
    fun f ↦ ⟨hBopen _, hBmem _, hBs _, hBt _⟩, hpair, ?_⟩
  intro a ha hb
  obtain ⟨f, hf⟩ := mem_iUnion.mp (hUV ⟨ha.1, hb.2⟩ a rfl)
  exact ⟨f, hf, fun g hg ↦ by
    by_contra hgf
    exact Set.disjoint_left.mp (hpair hgf) hg hf⟩

/-- **Countably many targets.** If the source is a local homeomorphism and the arrow space is
second countable, only countably many objects receive an arrow from a given object `x`: the
arrows out of `x` form a discrete subset of the arrow space. -/
theorem countable_setOf_nonempty_hom [SecondCountableTopology (Quiver.Total C)]
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (x : C) :
    {y : C | Nonempty (x ⟶ y)}.Countable := by
  have := (hs.isLocallyInjective.isDiscrete_preimage_singleton x).to_subtype
  refine ((countable_of_Lindelof_of_discrete (X := (Quiver.Total.left ⁻¹' {x} :
    Set (Quiver.Total C)))).to_set.image Quiver.Total.right).mono ?_
  rintro y ⟨f⟩
  exact ⟨⟨x, y, f⟩, rfl, rfl⟩

end Quiver

open CategoryTheory

section Category

variable {C : Type*} [Category C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- Every automorphism group is finite in a category with proper source-target map and locally
homeomorphic source. -/
theorem finite_aut_of_proper_source_target
    (hp : IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right)))
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (x : C) :
    Finite (Aut x) :=
  have := finite_hom_of_proper_source_target hp hs x x
  .of_injective (fun g : Aut x ↦ g.asIso.hom) fun _ _ h ↦ Aut.ext (Iso.ext h)

variable (hu : Continuous fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C))
include hu

/-- In a topological category with continuous units and locally homeomorphic source, the identity
arrows form an open set: they are the image of a continuous section of the source. -/
theorem isOpen_range_unit (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) :
    IsOpen (Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  (hs.isOpenEmbedding_of_comp (f := fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C))
    IsOpenEmbedding.id hu).isOpen_range

/-- In a topological category with continuous units, continuous source and Hausdorff arrow
space, the identity arrows form a closed set: they are a retract of the arrow space. -/
theorem isClosed_range_unit [T2Space (Quiver.Total C)]
    (hl : Continuous (Quiver.Total.left : Quiver.Total C → C)) :
    IsClosed (Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  Function.LeftInverse.isClosed_range (f := Quiver.Total.left) (fun _ ↦ rfl) hl hu

variable [T2Space (Quiver.Total C)]
  (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
include hs

/-- In a topological category with continuous units, locally homeomorphic source and Hausdorff
arrow space, the identity arrows form a clopen set. -/
theorem isClopen_range_unit : IsClopen (Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  ⟨isClosed_range_unit hu hs.continuous, isOpen_range_unit hu hs⟩

end Category

section FixedPoints

open MulAction

variable {C : Type*} [Category C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
  [T35Space C] [SecondCountableTopology (Quiver.Total C)]
  (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
  {G : Type*} [Monoid G] [TopologicalSpace G] [PreconnectedSpace G] [MulAction G C]
  [ContinuousSMul G C]
include hs

/-- **Fixed objects of a connected monoid.** Let the source of a category be a local
homeomorphism from a second countable arrow space to completely regular T1 objects, and let a
connected monoid `G` act continuously on the objects. Then `G` fixes an object `x` exactly when
every `g • x` receives an arrow from `x`: the orbit of `x` is then a connected subset of the
countable set of targets of arrows out of `x`, so it is a point. -/
theorem mem_fixedPoints_iff_forall_nonempty_hom {x : C} :
    x ∈ fixedPoints G C ↔ ∀ g : G, Nonempty (x ⟶ g • x) := by
  refine ⟨fun hx g ↦ ⟨eqToHom (hx g).symm⟩, fun hx g ↦ ?_⟩
  have hconn : IsPreconnected (range fun g : G ↦ g • x) :=
    isPreconnected_range (continuous_id.smul continuous_const)
  exact Set.Countable.isTotallyDisconnected (countable_setOf_nonempty_hom hs x) _
    (range_subset_iff.2 hx) hconn (mem_range_self g) ⟨1, one_smul G x⟩

variable (hiso : ∀ (g : G) {x y : C}, (x ⟶ y) → Nonempty (g • x ⟶ g • y))
include hiso

/-- **Fixed objects are a union of isomorphism classes.** Under the hypotheses of
`TauCeti.mem_fixedPoints_iff_forall_nonempty_hom`, if `G` also carries isomorphic objects to
isomorphic objects, then an object isomorphic to a fixed object is fixed. -/
theorem isomorphismClasses_preimage_image_fixedPoints :
    Quotient.mk (isIsomorphicSetoid C) ⁻¹' (Quotient.mk _ '' fixedPoints G C) =
      fixedPoints G C := by
  refine (subset_preimage_image _ _).antisymm' ?_
  rintro y ⟨x, hx, hxy⟩
  obtain ⟨e⟩ := Quotient.exact hxy
  refine (mem_fixedPoints_iff_forall_nonempty_hom hs).2 fun g ↦ ?_
  obtain ⟨f⟩ := hiso g e.hom
  exact ⟨e.inv ≫ eqToHom (hx g).symm ≫ f⟩

/-- **The fixed classes are closed.** Under the hypotheses of
`TauCeti.isomorphismClasses_preimage_image_fixedPoints`, the classes of the objects fixed by `G`
form a closed subset of the coarse space: their preimage is the closed set of fixed objects. -/
theorem isClosed_isomorphismClasses_image_fixedPoints :
    IsClosed (Quotient.mk (isIsomorphicSetoid C) '' fixedPoints G C) := by
  -- `Quotient.mk'` unfolds to `Quotient.mk (isIsomorphicSetoid C)`, the form used in the statement.
  have hq : IsQuotientMap (Quotient.mk (isIsomorphicSetoid C)) := isQuotientMap_quotient_mk'
  rw [← hq.isClosed_preimage, isomorphismClasses_preimage_image_fixedPoints hs hiso]
  exact isClosed_fixedPoints_of_continuousConstSMul

end FixedPoints

section Groupoid

variable {C : Type*} [Groupoid C]

/-- Fullness of the local isotropy action: if the bisection `W f` of each isotropy arrow `f` is
injective under the source, and `σ g y` is the arrow of `W g` with source `y`, then every arrow
from `y` lying in some bisection is `σ g y` for some `g`. -/
private theorem exists_section_eq {x y : C} {W : (x ⟶ x) → Set (Quiver.Total C)}
    (hinj : ∀ f, InjOn Quiver.Total.left (W f)) {σ : Aut x → C → Quiver.Total C}
    (hσW : ∀ g : Aut x, σ g y ∈ W g.asIso.hom) (hσl : ∀ g : Aut x, (σ g y).left = y)
    {a : Quiver.Total C} (ha : ∃ f, a ∈ W f) (hay : a.left = y) : ∃ g, σ g y = a := by
  obtain ⟨f, hf⟩ := ha
  let g : Aut x := .of ((Groupoid.isoEquivHom x x).symm f)
  exact ⟨g, hinj f (hσW g) hf ((hσl g).trans hay.symm)⟩

/-- Faithfulness of the local isotropy action: sections through pairwise disjoint bisections
take different values at every point where both are defined. -/
private theorem eq_of_section_eq {x y : C} {W : (x ⟶ x) → Set (Quiver.Total C)}
    (hdisj : Pairwise fun f g ↦ Disjoint (W f) (W g)) {σ : Aut x → C → Quiver.Total C}
    {g g' : Aut x} (hg : σ g y ∈ W g.asIso.hom) (hg' : σ g' y ∈ W g'.asIso.hom)
    (h : σ g y = σ g' y) : g = g' := by
  by_contra hne
  exact Set.disjoint_left.mp (hdisj fun h ↦ hne (Aut.ext (Iso.ext h))) hg (h ▸ hg')

variable [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- Near `x`, sections `σ g` of the source through the bisections of the isotropy arrows compose
like the isotropy group: `σ 1` is the unit section and `σ (g * h)` is the composite of `σ h`
followed by `σ g`. -/
private theorem exists_nhds_section_one_mul {x : C} [Finite (Aut x)]
    {W : (x ⟶ x) → Set (Quiver.Total C)}
    (hu : Continuous fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C))
    (hc : Continuous fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property)
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) (hWo : ∀ f, IsOpen (W f))
    (hWx : ∀ f, (⟨x, x, f⟩ : Quiver.Total C) ∈ W f) (hinj : ∀ f, InjOn Quiver.Total.left (W f))
    {σ : Aut x → C → Quiver.Total C} {T : Aut x → Set C} (hT : ∀ g, IsOpen (T g))
    (hxT : ∀ g, x ∈ T g) (hσc : ∀ g, ContinuousOn (σ g) (T g))
    (hσW : ∀ g, ∀ y ∈ T g, σ g y ∈ W g.asIso.hom) (hσl : ∀ g, ∀ y ∈ T g, (σ g y).left = y)
    (hσx : ∀ g, σ g x = ⟨x, x, g.asIso.hom⟩) :
    ∀ᶠ y in 𝓝 x, (∀ g, y ∈ T g) ∧ (∀ g h, (σ h y).right ∈ T g) ∧ σ 1 y = ⟨y, y, 𝟙 y⟩ ∧
      ∀ g h, ∃ hgh, σ (g * h) y = (σ h y).comp (σ g (σ h y).right) hgh := by
  have hσxr (g : Aut x) : (σ g x).right = x := by rw [hσx g]
  have hact (h : Aut x) : ContinuousOn (fun y ↦ (σ h y).right) (T h) :=
    ht.comp_continuousOn (hσc h)
  have hT' : ∀ᶠ y in 𝓝 x, ∀ g, y ∈ T g := Filter.eventually_all.2 fun g ↦
    (hT g).eventually_mem (hxT g)
  have hTT : ∀ᶠ y in 𝓝 x, ∀ g h, (σ h y).right ∈ T g :=
    Filter.eventually_all.2 fun g ↦ Filter.eventually_all.2 fun h ↦
      ((hact h).continuousAt ((hT h).mem_nhds (hxT h))).eventually_mem
        ((hT g).mem_nhds (by rw [hσxr]; exact hxT g))
  have hunit : ∀ᶠ y in 𝓝 x, (⟨y, y, 𝟙 y⟩ : Quiver.Total C) ∈ W (1 : Aut x).asIso.hom :=
    hu.continuousAt.eventually_mem ((hWo _).mem_nhds (hWx _))
  have hcomp : ∀ᶠ y in 𝓝 x, ∀ g h (hgh : (σ h y).right = (σ g (σ h y).right).left),
      (σ h y).comp (σ g (σ h y).right) hgh ∈ W (g * h).asIso.hom := by
    refine Filter.eventually_all.2 fun g ↦ Filter.eventually_all.2 fun h ↦ ?_
    refine eventually_comp_mem hc ht (hσc h) (hσc g) (hT h) (hT g) (hσl g) (hxT h)
      (by rw [hσxr]; exact hxT g) (hWo _) fun hgh ↦ ?_
    -- At `x` the two sections pass through `h` and `g`, which compose to `g * h`.
    have hgx : σ g (σ h x).right = ⟨x, x, g.asIso.hom⟩ := by rw [hσxr]; exact hσx g
    rw [Quiver.Total.comp_congr (hσx h) hgx hgh rfl, Quiver.Total.mk_comp_mk]
    exact hWx _
  filter_upwards [hT', hTT, hunit, hcomp] with y hyT hyTT hyunit hycomp
  exact ⟨hyT, hyTT, hinj _ (hσW 1 y (hyT 1)) hyunit (hσl 1 y (hyT 1)), fun g h ↦
    ⟨(hσl g _ (hyTT g h)).symm, hinj _ (hσW _ y (hyT _)) (hycomp g h _)
      ((hσl _ y (hyT _)).trans ((Quiver.Total.comp_left _ _ _).trans (hσl h y (hyT h))).symm)⟩⟩

/-- A functor from the local isotropy action category that sends the arrow labelled `g` at `a` to
the section `σ g a` through the bisection `W g` is full and faithful, parametrizes each label
openly, and sends the label `g` at `x` to the isotropy arrow `g`. -/
private theorem isotropy_functor_properties {x : C} {U₀ U : Set C}
    {W : (x ⟶ x) → Set (Quiver.Total C)} {σ : Aut x → C → Quiver.Total C}
    (hinj : ∀ f, InjOn Quiver.Total.left (W f))
    (hdisj : Pairwise fun f g ↦ Disjoint (W f) (W g))
    (hcover : ∀ a : Quiver.Total C, a.left ∈ U₀ → a.right ∈ U₀ → ∃! f, a ∈ W f)
    (hUU₀ : ∀ y ∈ U, y ∈ U₀) [MulAction (Aut x) U]
    (hsmul : ∀ (g : Aut x) (y : U), ((g • y : U) : C) = (σ g y).right)
    (hσW : ∀ g : Aut x, ∀ y ∈ U, σ g y ∈ W g.asIso.hom)
    (hσl : ∀ g : Aut x, ∀ y ∈ U, (σ g y).left = y)
    (hσx : ∀ g : Aut x, σ g x = ⟨x, x, g.asIso.hom⟩)
    (hopen : ∀ g : Aut x, IsOpenEmbedding fun y : U ↦ σ g y) (hxU : x ∈ U)
    (F : ActionCategory (Aut x) U ⥤ C) (hFo : ∀ a, F.obj a = (a.back : C))
    (hF : ∀ {a b : ActionCategory (Aut x) U} (f : a ⟶ b),
      (⟨_, _, F.map f⟩ : Quiver.Total C) = σ f.hom a.back) :
    F.Full ∧ F.Faithful ∧
      (∀ g : Aut x, IsOpenEmbedding fun y : U ↦
        (⟨_, _, F.map ((ActionCategory.totalEquiv (Aut x) U).symm (g, y)).hom⟩ :
          Quiver.Total C)) ∧
      ∀ g : Aut x,
        (⟨_, _, F.map ((ActionCategory.totalEquiv (Aut x) U).symm (g, ⟨x, hxU⟩)).hom⟩ :
          Quiver.Total C) = ⟨x, x, g.asIso.hom⟩ := by
  -- `back` is the inverse of `objEquiv`, which the arrow coordinates `totalEquiv` use.
  have hback (y : U) : (ActionCategory.objEquiv (Aut x) U y).back = y :=
    (ActionCategory.objEquiv (Aut x) U).left_inv y
  refine ⟨⟨fun {a b} φ ↦ ?_⟩, ⟨fun {a b} f f' h ↦ Functor.Elements.hom_ext ?_⟩, fun g ↦ ?_,
    fun g ↦ (hF _).trans ?_⟩
  · -- Every arrow between objects of `U` lies in a bisection, so it is the arrow of some label.
    have ha : F.obj a ∈ U := by rw [hFo]; exact a.back.property
    have hb : F.obj b ∈ U := by rw [hFo]; exact b.back.property
    obtain ⟨g, hg⟩ := exists_section_eq hinj (fun g ↦ hσW g _ a.back.property)
        (fun g ↦ hσl g _ a.back.property)
      (hcover ⟨_, _, φ⟩ (hUU₀ _ ha) (hUU₀ _ hb)).exists (hFo a)
    let m : a ⟶ b :=
      Functor.Elements.homMk g
        (Subtype.ext ((hsmul _ _).trans ((congrArg Quiver.Total.right hg).trans (hFo b))))
    exact ⟨m, eq_of_heq (Quiver.Total.mk.inj ((hF m).trans hg)).2.2⟩
  · exact eq_of_section_eq hdisj (hσW _ _ a.back.property) (hσW _ _ a.back.property)
      ((hF f).symm.trans ((congrArg (fun φ ↦ (⟨_, _, φ⟩ : Quiver.Total C)) h).trans (hF f')))
  · simp only [hF, ActionCategory.totalEquiv_symm_apply_hom_hom,
      ActionCategory.totalEquiv_symm_apply_left, hback]
    exact hopen g
  · rw [ActionCategory.totalEquiv_symm_apply_hom_hom, ActionCategory.totalEquiv_symm_apply_left,
      hback]
    exact hσx g

/-- **Local isotropy actions of proper étale groupoids.** Near an object `x` of a Hausdorff
proper étale groupoid with continuous units and composition, the groupoid is the action
groupoid of its isotropy group: there is an open neighbourhood `U` of `x` with a continuous
action of `Aut x`, and a fully faithful functor `Aut x ⋉ U ⥤ C` which is the inclusion on
objects. Hence it identifies the action groupoid with the full subgroupoid on `U`. For each label
`g`, the arrows labelled `g` form an open set of arrows, parametrized homeomorphically by their
sources, and the arrow labelled `g` at `x` is the isotropy arrow `g` itself. Every isotropy arrow
is retained as its own label, even when it acts trivially on `U`. -/
theorem exists_isotropy_action_of_proper_source_target [T2Space (Quiver.Total C)]
    (hp : IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right)))
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C))
    (hu : Continuous fun y : C ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total C))
    (hc : Continuous fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property)
    (x : C) :
    ∃ (U : Set C) (hxU : x ∈ U) (_ : MulAction (Aut x) U) (F : ActionCategory (Aut x) U ⥤ C),
      IsOpen U ∧ (∀ g : Aut x, Continuous fun y : U ↦ g • y) ∧
      (∀ a, F.obj a = (a.back : C)) ∧ F.Full ∧ F.Faithful ∧
      (∀ g : Aut x, IsOpenEmbedding fun y : U ↦
        (⟨_, _, F.map ((ActionCategory.totalEquiv (Aut x) U).symm (g, y)).hom⟩ :
          Quiver.Total C)) ∧
      ∀ g : Aut x,
        (⟨_, _, F.map ((ActionCategory.totalEquiv (Aut x) U).symm (g, ⟨x, hxU⟩)).hom⟩ :
          Quiver.Total C) = ⟨x, x, g.asIso.hom⟩ := by
  -- Outline: take the disjoint bisections `W g` through the isotropy arrows and the inverses
  -- `σ g` of the source on them. Near `x` these compose like `Aut x`. An invariant shrinking `U`
  -- of that neighbourhood carries the action `g • y = (σ g y).right`, and `σ` gives the functor.
  obtain ⟨U₀, W, hU₀, hxU₀, hW, hdisj, hcover⟩ :=
    exists_disjoint_bisections_of_proper_source_target hp hs ht x
  choose hWo hWx hWl _ using hW
  have := finite_aut_of_proper_source_target hp hs x
  have hinj (f : x ⟶ x) : InjOn Quiver.Total.left (W f) := fun b hb b' hb' h ↦
    congrArg Subtype.val (@(hWl f).injective ⟨b, hb⟩ ⟨b', hb'⟩ h)
  -- The source restricted to the bisection of each isotropy arrow `g` is a chart `e g`.
  choose e hes hel using fun g : Aut x ↦
    OpenPartialHomeomorph.exists_source_eq_of_isOpenEmbedding (hWo _) (hWl _) ⟨_, hWx g.asIso.hom⟩
  let σ (g : Aut x) : C → Quiver.Total C := (e g).symm
  let T (g : Aut x) : Set C := (e g).target
  have hσW (g : Aut x) (y : C) (hy : y ∈ T g) : σ g y ∈ W g.asIso.hom :=
    hes g ▸ (e g).map_target hy
  have hσl (g : Aut x) (y : C) (hy : y ∈ T g) : (σ g y).left = y :=
    (hel g ⟨_, hσW g y hy⟩).symm.trans ((e g).right_inv hy)
  have hex (g : Aut x) : e g ⟨x, x, g.asIso.hom⟩ = x := hel g ⟨_, hWx _⟩
  have hxT (g : Aut x) : x ∈ T g := hex g ▸ (e g).map_source (hes g ▸ hWx _)
  have hσx (g : Aut x) : σ g x = ⟨x, x, g.asIso.hom⟩ := by
    have := (e g).left_inv (hes g ▸ hWx _)
    rwa [hex g] at this
  have hact (g : Aut x) : ContinuousOn (fun y ↦ (σ g y).right) (T g) :=
    ht.continuous.comp_continuousOn (e g).continuousOn_symm
  obtain ⟨V, hVE, hV, hxV⟩ := mem_nhds_iff.mp ((hU₀.eventually_mem hxU₀).and
    (exists_nhds_section_one_mul (σ := σ) (T := T) hu hc ht.continuous hWo hWx hinj
      (fun g ↦ (e g).open_target) hxT (fun g ↦ (e g).continuousOn_symm) hσW hσl hσx))
  simp only [Set.subset_ofPred, forall₂_and] at hVE
  obtain ⟨hVU₀, _, hVTT, hone, hmul⟩ := hVE
  choose _ hmul using hmul
  -- Shrink `V` to the neighbourhood `U` which the local action preserves.
  have hmulr (y : C) (hy : y ∈ V) (g h : Aut x) :
      (σ (g * h) y).right = (σ g (σ h y).right).right :=
    (congrArg Quiver.Total.right (hmul y hy g h)).trans (Quiver.Total.comp_right _ _ _)
  obtain ⟨U, hUo, hxU, hUV, hUT, hUσ⟩ := exists_isOpen_forall_mem_of_continuousOn_mul
    (f := fun g y ↦ (σ g y).right) hV hxV (fun g ↦ (e g).open_target) hact hxT
    (fun g ↦ congrArg Quiver.Total.right (hσx g)) hVTT hmulr
  let inst : MulAction (Aut x) U :=
    { smul g y := ⟨(σ g y).right, hUσ y y.property g⟩
      one_smul y := Subtype.ext ((congrArg Quiver.Total.right (hone y (hUV y.property))).trans rfl)
      mul_smul g h y := Subtype.ext (hmulr y (hUV y.property) g h) }
  have hsmul (g : Aut x) (y : U) : ((g • y : U) : C) = (σ g y).right := rfl
  have hUl (g : Aut x) (y : C) (hy : y ∈ U) : (σ g y).left = y := hσl g y (hUT y hy g)
  obtain ⟨F, hFo, hF⟩ := ActionCategory.exists_functor_of_sections (σ := σ) hsmul hUl hUσ
    (fun y (hy : y ∈ U) ↦ hone y (hUV hy)) fun y (hy : y ∈ U) ↦ hmul y (hUV hy)
  -- The arrows of each label are parametrized by their sources, through the chart `e g`.
  have hopen (g : Aut x) : IsOpenEmbedding fun y : U ↦ σ g y :=
    (e g).symm.isOpenEmbedding_restrict.comp
      (.inclusion (fun y hy ↦ hUT y hy g) (hUo.preimage continuous_subtypeVal))
  obtain ⟨hfull, hfaith, hFopen, hFx⟩ := isotropy_functor_properties hinj hdisj hcover
    (fun y hy ↦ hVU₀ y (hUV hy)) hsmul (fun g y hy ↦ hσW g y (hUT y hy g)) hUl hσx hopen hxU
    F hFo hF
  exact ⟨U, hxU, inst, F, hUo, fun g ↦ ((hact g).comp_continuous continuous_subtypeVal
    fun y ↦ hUT _ y.property g).subtype_mk _, hFo, hfull, hfaith, hFopen, hFx⟩

end Groupoid

end TauCeti
