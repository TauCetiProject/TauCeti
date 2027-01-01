/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Functions on an additive circle read on the underlying group

A function `g` on `AddCircle p` gives the function `t ↦ g t` on `𝕜` by composing with the quotient
map `𝕜 → AddCircle p`. This file records that this function is `p`-periodic, and continuous when
`g` is, and that continuous maps on `AddCircle p` agreeing at every element of `𝕜` are equal;
a continuous family of such maps is jointly continuous on the parameter space times `𝕜`.
Conversely, a continuous `p`-periodic function on `𝕜` descends to a continuous map on
`AddCircle p`, a bijection of `𝕜 × Y` commuting with the translation by `p` in the first coordinate
descends to a bijection of `AddCircle p × Y`, a map of `AddCircle p × Y` with a continuous
lift to `𝕜 × Y` is continuous, and a jointly continuous family on `𝕜 × Y`, `p`-periodic in the
first variable, descends to a continuous map on `AddCircle p × Y`, or, curried, to a continuous
path of continuous maps on `AddCircle p`.

When `𝕜` is an archimedean ordered group and `p > 0`, any point of `AddCircle p` is reached from
every point, itself included, by adding an element of `(0, p]`.

## Main results

* `TauCeti.AddCircle.periodic_comp_coe`: `t ↦ g t` is `p`-periodic.
* `TauCeti.AddCircle.continuous_comp_coe`: `t ↦ g t` is continuous for a continuous `g`.
* `TauCeti.AddCircle.continuousMap_ext_coe`: continuous maps on `AddCircle p` are determined by
  their values at elements of `𝕜`.
* `TauCeti.AddCircle.continuous_uncurry_apply_coe`: a continuous family of continuous maps on
  `AddCircle p`, read on `𝕜`, is jointly continuous.
* `AddCircle.prodEquivOfLift`: the bijection of `AddCircle p × Y` induced by a bijection of
  `𝕜 × Y` that commutes with the translation by `p`.
* `AddCircle.continuous_of_lift`: a map between additive circles with a continuous lift
  between the underlying groups is continuous.
* `AddCircle.continuous_prod_of_lift`: a map `AddCircle p × Y → AddCircle p × Y'` with a
  continuous lift `𝕜 × Y → 𝕜 × Y'` is continuous.
* `AddCircle.liftProd`: a jointly continuous family on `𝕜 × Y`, `p`-periodic in the first
  variable, as a continuous map on `AddCircle p × Y`.
* `AddCircle.liftCurry`: a jointly continuous map on `Y × 𝕜`, `p`-periodic in the second
  variable, as a continuous path `Y → C(AddCircle p, Z)` of loops.
* `AddCircle.exists_eq_comp_prodMap_id_coe`: a map on `Y × 𝕜`, `p`-periodic in the second
  variable, factors through `Y × AddCircle p`.
* `AddCircle.exists_mem_Ioc_add_coe_eq`: every point is `x + t` for some `t ∈ (0, p]`.
* `IsOpen.image_sub_coe`: for open `s ⊆ 𝕜`, `{x - t | t ∈ s}` is open in `AddCircle p`.
* `IsOpen.isClosed_setOf_image_sub_coe_subset`: for open `s ⊆ 𝕜` and any `W ⊆ AddCircle p`,
  `{x | {x - t | t ∈ s} ⊆ W}` is closed.
* `Function.Periodic.liftContinuousMap`: a continuous `p`-periodic function on `𝕜`, as a
  continuous map on `AddCircle p`.
-/

public section

namespace TauCeti.AddCircle

variable {𝕜 : Type*} [AddCommGroup 𝕜] {p : 𝕜} {Y : Type*}

/-- A map on `AddCircle p`, regarded as a map on `𝕜`, is `p`-periodic. -/
theorem periodic_comp_coe (g : AddCircle p → Y) : Function.Periodic (fun t : 𝕜 => g t) p :=
  fun t => by simp only [AddCircle.coe_add_period]

variable [TopologicalSpace 𝕜] [TopologicalSpace Y]

/-- A continuous map on `AddCircle p`, regarded as a map on `𝕜`, is continuous. -/
theorem continuous_comp_coe (g : C(AddCircle p, Y)) : Continuous fun t : 𝕜 => g t :=
  g.continuous.comp (AddCircle.continuous_mk' p)

/-- Two continuous maps on `AddCircle p` are equal if they agree at every element of `𝕜`. -/
theorem continuousMap_ext_coe {g g' : C(AddCircle p, Y)} (h : ∀ t : 𝕜, g t = g' t) : g = g' :=
  ContinuousMap.ext <| QuotientAddGroup.mk_surjective.forall.2 h

/-- A continuous family `M` of continuous maps on a locally compact `AddCircle p`, read on `𝕜`, is
jointly continuous in the parameter and the point of `𝕜`. -/
theorem continuous_uncurry_apply_coe [LocallyCompactSpace (AddCircle p)] {X : Type*}
    [TopologicalSpace X] {M : X → C(AddCircle p, Y)} (hM : Continuous M) :
    Continuous (Function.uncurry fun (x : X) (t : 𝕜) ↦ M x t) :=
  continuous_eval.comp ((hM.comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' p).comp continuous_snd))

end TauCeti.AddCircle

namespace AddCircle

variable {𝕜 : Type*} [AddCommGroup 𝕜] {p : 𝕜} {Y : Type*}

/-- The inverse of a bijection `e` of `𝕜 × Y` that commutes with the translation by `p` in the
first coordinate commutes with it as well. -/
private theorem symm_add_period_of_lift (e : 𝕜 × Y ≃ 𝕜 × Y)
    (he : ∀ (x : 𝕜) y, e (x + p, y) = ((e (x, y)).1 + p, (e (x, y)).2)) (x : 𝕜) (y : Y) :
    e.symm (x + p, y) = ((e.symm (x, y)).1 + p, (e.symm (x, y)).2) :=
  e.symm_apply_eq.2 (by rw [he, Prod.mk.eta, e.apply_symm_apply])

/-- If a map `g` of `𝕜 × Y` commutes with the translation by `p` in the first coordinate, then for
each `y` the class of `g (x, y)` in `AddCircle p × Y` is `p`-periodic in `x`. -/
private theorem periodic_prod_of_lift {g : 𝕜 × Y → 𝕜 × Y}
    (hg : ∀ (x : 𝕜) y, g (x + p, y) = ((g (x, y)).1 + p, (g (x, y)).2)) (y : Y) :
    Function.Periodic (fun x : 𝕜 ↦ (((g (x, y)).1 : AddCircle p), (g (x, y)).2)) p := fun x ↦ by
  simp [hg]

/-- A bijection `e` of `𝕜 × Y` that commutes with the translation by `p` in the first coordinate
descends to a bijection of `AddCircle p × Y` (`AddCircle.prodEquivOfLift_coe`). -/
def prodEquivOfLift (e : 𝕜 × Y ≃ 𝕜 × Y)
    (he : ∀ (x : 𝕜) y, e (x + p, y) = ((e (x, y)).1 + p, (e (x, y)).2)) :
    AddCircle p × Y ≃ AddCircle p × Y where
  toFun x := (periodic_prod_of_lift he x.2).lift x.1
  invFun x := (periodic_prod_of_lift (symm_add_period_of_lift e he) x.2).lift x.1
  left_inv := by
    rintro ⟨θ, y⟩
    induction θ using QuotientAddGroup.induction_on with | H s => ?_
    simp
  right_inv := by
    rintro ⟨θ, y⟩
    induction θ using QuotientAddGroup.induction_on with | H s => ?_
    simp

/-- The bijection `prodEquivOfLift e` sends the class of `(x, y)` to the class of `e (x, y)`. -/
@[simp]
theorem prodEquivOfLift_coe (e : 𝕜 × Y ≃ 𝕜 × Y)
    (he : ∀ (x : 𝕜) y, e (x + p, y) = ((e (x, y)).1 + p, (e (x, y)).2)) (x : 𝕜) (y : Y) :
    prodEquivOfLift e he ((x : AddCircle p), y) = (((e (x, y)).1 : AddCircle p), (e (x, y)).2) := by
  simp [prodEquivOfLift]

/-- The inverse of `prodEquivOfLift e` sends the class of `(x, y)` to the class of
`e.symm (x, y)`. -/
@[simp]
theorem prodEquivOfLift_symm_coe (e : 𝕜 × Y ≃ 𝕜 × Y)
    (he : ∀ (x : 𝕜) y, e (x + p, y) = ((e (x, y)).1 + p, (e (x, y)).2)) (x : 𝕜) (y : Y) :
    (prodEquivOfLift e he).symm ((x : AddCircle p), y) =
      (((e.symm (x, y)).1 : AddCircle p), (e.symm (x, y)).2) := by
  simp [prodEquivOfLift]

/-- A map between additive circles is continuous if it lifts to a continuous map between
the underlying groups. -/
theorem continuous_of_lift [TopologicalSpace 𝕜] {𝕜' : Type*} [AddCommGroup 𝕜']
    [TopologicalSpace 𝕜'] {q : 𝕜'} {φ : AddCircle p → AddCircle q}
    {F : 𝕜 → 𝕜'} (hF : Continuous F) (hφ : ∀ x : 𝕜, φ x = F x) : Continuous φ := by
  have hcomp : φ ∘ (↑) = ((↑) : 𝕜' → AddCircle q) ∘ F := funext hφ
  rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff, hcomp]
  exact continuous_quotient_mk'.comp hF

/-- A map `AddCircle p × Y → AddCircle p × Y'` is continuous when it lifts along the projections
from `𝕜 × Y` and `𝕜 × Y'` to a continuous map `𝕜 × Y → 𝕜 × Y'`. -/
theorem continuous_prod_of_lift [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] {Y' : Type*}
    [TopologicalSpace Y] [TopologicalSpace Y'] {ψ : AddCircle p × Y → AddCircle p × Y'}
    {G : 𝕜 × Y → 𝕜 × Y'} (hG : Continuous G)
    (hψ : ∀ (x : 𝕜) y, ψ (x, y) = (((G (x, y)).1 : AddCircle p), (G (x, y)).2)) :
    Continuous ψ := by
  have hq : IsOpenQuotientMap (Prod.map ((↑) : 𝕜 → AddCircle p) (id : Y → Y)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
  rw [← hq.continuous_comp_iff]
  convert (QuotientAddGroup.continuous_mk.prodMap continuous_id).comp hG using 1
  funext ⟨x, y⟩
  exact hψ x y

/-- **A periodic family on the circle.** A jointly continuous family `f x y`, `p`-periodic in `x`,
descends to a continuous map on `AddCircle p × Y` (`AddCircle.liftProd_coe`). -/
def liftProd [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] [TopologicalSpace Y] {Z : Type*}
    [TopologicalSpace Z] (f : 𝕜 → Y → Z) (hf : Continuous (Function.uncurry f))
    (hper : ∀ y, Function.Periodic (f · y) p) : C(AddCircle p × Y, Z) where
  toFun q := (hper q.2).lift q.1
  continuous_toFun := by
    have hq : IsOpenQuotientMap (Prod.map ((↑) : 𝕜 → AddCircle p) (id : Y → Y)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
    exact hq.continuous_comp_iff.1 hf

/-- The descended family `liftProd f` sends the class of `(x, y)` to `f x y`. -/
@[simp]
theorem liftProd_coe [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] [TopologicalSpace Y]
    {Z : Type*} [TopologicalSpace Z] (f : 𝕜 → Y → Z) (hf : Continuous (Function.uncurry f))
    (hper : ∀ y, Function.Periodic (f · y) p) (x : 𝕜) (y : Y) :
    liftProd f hf hper ((x : AddCircle p), y) = f x y :=
  (hper y).lift_coe x

/-- **A periodic family as a path of loops.** A jointly continuous map `g` on `Y × 𝕜`, `p`-periodic
in the second variable, gives the continuous path `y ↦ (x ↦ g (y, x))` of continuous maps on
`AddCircle p` (`AddCircle.liftCurry_apply_coe`). It is `AddCircle.liftProd` with the factors
swapped, curried. -/
def liftCurry [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] [TopologicalSpace Y] {Z : Type*}
    [TopologicalSpace Z] (g : Y × 𝕜 → Z) (hg : Continuous g)
    (hper : ∀ y x, g (y, x + p) = g (y, x)) : C(Y, C(AddCircle p, Z)) :=
  ((liftProd (fun x y ↦ g (y, x)) (hg.comp continuous_swap) hper).comp
    ContinuousMap.prodSwap).curry

/-- The loop `liftCurry g y` sends the class of `x` to `g (y, x)`. -/
@[simp]
theorem liftCurry_apply_coe [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] [TopologicalSpace Y]
    {Z : Type*} [TopologicalSpace Z] (g : Y × 𝕜 → Z) (hg : Continuous g)
    (hper : ∀ y x, g (y, x + p) = g (y, x)) (y : Y) (x : 𝕜) :
    liftCurry g hg hper y (x : AddCircle p) = g (y, x) :=
  liftProd_coe (fun x y ↦ g (y, x)) (hg.comp continuous_swap) hper x y

/-- A map on `Y × 𝕜` which is `p`-periodic in the second variable factors through the quotient map
`Y × 𝕜 → Y × AddCircle p`. -/
theorem exists_eq_comp_prodMap_id_coe {Z : Type*} {g : Y × 𝕜 → Z}
    (hper : ∀ y x, g (y, x + p) = g (y, x)) :
    ∃ f : Y × AddCircle p → Z, g = fun z ↦ f (z.1, z.2) :=
  ⟨fun z ↦ Function.Periodic.lift (f := fun x ↦ g (z.1, x)) (hper z.1) z.2,
    funext fun z ↦ (Function.Periodic.lift_coe (f := fun x ↦ g (z.1, x)) (hper z.1) z.2).symm⟩

/-- Every point `y` of the circle is reached from `x` by adding some `t` in `(0, p]`, that is, by
moving in the positive direction for at most one full turn. The case `x = 0` is
`AddCircle.eq_coe_Ioc`. -/
theorem exists_mem_Ioc_add_coe_eq [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] [Archimedean 𝕜]
    [Fact (0 < p)] (x y : AddCircle p) : ∃ t ∈ Set.Ioc 0 p, x + (t : AddCircle p) = y := by
  obtain ⟨t, ht, hty⟩ := eq_coe_Ioc (y - x)
  exact ⟨t, ht, by rw [hty, add_sub_cancel]⟩

/-- For an open set `s` in a topological additive group `𝕜` and a point `x` of `AddCircle p`,
the translated-reflected image `{x - t | t ∈ s}` is open in `AddCircle p`. -/
theorem _root_.IsOpen.image_sub_coe [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
    {s : Set 𝕜} (hs : IsOpen s) (x : AddCircle p) :
    IsOpen ((fun t : 𝕜 ↦ x - (t : AddCircle p)) '' s) := by
  simpa only [Set.image_image, Function.comp_def, Homeomorph.subLeft_apply] using
    (Homeomorph.subLeft x).isOpenMap _ (QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ hs)

/-- For an open set `s` in a topological additive group `𝕜` and any set `W` in `AddCircle p`,
the set of points `x` whose translate `{x - t | t ∈ s}` is contained in `W` is closed. -/
theorem _root_.IsOpen.isClosed_setOf_image_sub_coe_subset [TopologicalSpace 𝕜]
    [IsTopologicalAddGroup 𝕜] {s : Set 𝕜} (hs : IsOpen s) (W : Set (AddCircle p)) :
    IsClosed {x : AddCircle p | (fun t : 𝕜 ↦ x - (t : AddCircle p)) '' s ⊆ W} := by
  rw [← isOpen_compl_iff]
  have hcompl :
      {x : AddCircle p | (fun t : 𝕜 ↦ x - (t : AddCircle p)) '' s ⊆ W}ᶜ =
        ⋃ w ∈ Wᶜ, (fun t : 𝕜 ↦ w - (t : AddCircle p)) '' (Neg.neg ⁻¹' s) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_subset, Set.mem_iUnion,
      Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w, ⟨t, ht, hwt⟩, hw⟩ ↦ ⟨w, hw, -t, by simpa using ht, by simp [← hwt]⟩,
      fun ⟨w, hw, t, ht, hwt⟩ ↦ ⟨w, ⟨-t, ht, by simp [← hwt]⟩, hw⟩⟩
  rw [hcompl]
  exact isOpen_biUnion fun w _ ↦ (hs.preimage continuous_neg).image_sub_coe w

end AddCircle

namespace Function.Periodic

variable {𝕜 : Type*} [AddCommGroup 𝕜] [TopologicalSpace 𝕜] {p : 𝕜}
  {Z : Type*} [TopologicalSpace Z] {f : 𝕜 → Z}

/-- A continuous `p`-periodic function descends to a continuous map on `AddCircle p`
(`Function.Periodic.liftContinuousMap_apply`). -/
def liftContinuousMap (hper : Function.Periodic f p) (hf : Continuous f) : C(AddCircle p, Z) :=
  ⟨hper.lift, continuous_coinduced_dom.2 hf⟩

/-- The descended map sends the class of `t` to `f t`. -/
@[simp]
theorem liftContinuousMap_apply (hper : Function.Periodic f p) (hf : Continuous f) (t : 𝕜) :
    hper.liftContinuousMap hf t = f t :=
  hper.lift_coe t

end Function.Periodic
