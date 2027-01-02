/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.GroupTheory.GroupAction.Pointwise
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Algebra.ProperAction.Slice
import TauCeti.Topology.Perfect

/-!
# `G`-clean neighbourhoods

Let a group `G` act on a topological space `X`, and let `x ∈ X` have stabiliser `H_x`. An open
neighbourhood `U` of `x` is **`G`-clean** at `x` (`TauCeti.MulAction.IsGClean`) if `h • U = U` for
every `h ∈ H_x` and `U` is disjoint from `g • U` for every `g ∉ H_x`. Equivalently, an element of
`G` carries a point of `U` back into `U` exactly when it fixes `x`
(`TauCeti.MulAction.IsGClean.smul_mem_iff`). Such neighbourhoods are the local charts of the
quotient `X/G` by a finite group: near the orbit of `x`, the quotient by `G` is the quotient of `U`
by the finite group `H_x`.

For a finite group acting by continuous maps on a Hausdorff space, every neighbourhood of every
point contains a `G`-clean one (`TauCeti.MulAction.exists_isGClean`). Hausdorffness cannot be
dropped: on the line with a doubled origin, with `ℤ/2` swapping the two origins, every
neighbourhood of one origin meets its translate. No local compactness is needed, in contrast with
`ProperlyDiscontinuousSMul.exists_nhds_disjoint_image`, which makes the translates by non-stabiliser
elements disjoint but not the neighbourhood stable under the stabiliser.

The **contracted product** `G ×^{H_x} U` (`TauCeti.MulAction.CleanContracted`) is the quotient of
`G × U` identifying `(g, u)` with `(g * h⁻¹, h • u)` for `h ∈ H_x`; it maps to `X` by
`[g, u] ↦ g • u` (`TauCeti.MulAction.cleanContractedMap`), with image `⋃ g, g • U`. An open
neighbourhood of `x` is `G`-clean exactly when it is `H_x`-stable and this map is injective
(`TauCeti.MulAction.isGClean_iff_injective`), so that `[g, u] ↦ g • u` is a bijection from
`G ×^{H_x} U` onto the union of the translates of a clean neighbourhood. Injectivity alone, for any
set `U`, means that `U` is disjoint from its translates by the elements not fixing `x`
(`TauCeti.MulAction.injective_cleanContractedMap_iff`).

## Main definitions

* `TauCeti.MulAction.IsGClean G x U`: `U` is a `G`-clean open neighbourhood of `x`.
* `TauCeti.MulAction.CleanContracted G x U`: the contracted product `G ×^{H_x} U`.
* `TauCeti.MulAction.CleanContracted.lift`, `TauCeti.MulAction.CleanContracted.ind`: maps out of
  the contracted product and induction on it, through the classes `[g, u]`.
* `TauCeti.MulAction.cleanContractedMap G x U`: the map `[g, u] ↦ g • u` from it to `X`.

## Main results

* `TauCeti.MulAction.exists_isGClean`: for a finite group acting by continuous maps on a Hausdorff
  space, every neighbourhood of a point contains a `G`-clean neighbourhood of it.
* `TauCeti.MulAction.exists_isGClean_of_properlyDiscontinuousSMul`: the same for a properly
  discontinuous action on a locally compact Hausdorff space.
* `TauCeti.MulAction.not_eventuallyConst_quotientMk`: the orbit projection of such an action is not
  constant near a point which is not isolated.
* `TauCeti.MulAction.IsGClean.smul_mem_iff`: for `y ∈ U`, `g • y ∈ U` exactly when `g • x = x`.
* `TauCeti.MulAction.IsGClean.inter`, `TauCeti.MulAction.IsGClean.smul`: clean neighbourhoods of
  `x` are closed under intersection, and translating one by `g` gives a clean neighbourhood of
  `g • x`. More generally, intersecting a clean neighbourhood with an open neighbourhood stable
  under the stabiliser keeps it clean (`TauCeti.MulAction.IsGClean.inter_of_isOpen`).
* `TauCeti.MulAction.IsGClean.preimage`: clean neighbourhoods pull back along continuous
  equivariant maps that do not enlarge the stabiliser of `x`.
* `TauCeti.MulAction.IsGClean.preimage_inter`: the intersection of such a preimage with an open
  neighbourhood stable under the stabiliser of `x` is a clean neighbourhood of `x`.
* `TauCeti.MulAction.injective_cleanContractedMap_iff`: `[g, u] ↦ g • u` is injective exactly when
  `U` is disjoint from its translates by the elements not fixing `x`.
* `TauCeti.MulAction.isGClean_iff_injective`: the injectivity criterion through the contracted
  product.

## References

* D. Hansen and C. Johansson, *Perfectoid Shimura varieties and the Calegari–Emerton conjectures*,
  arXiv:2011.03951v2, §5.1: the definition of a `G`-clean neighbourhood before Lemma 5.2, and
  Lemma 5.2, pp. 27–28.
-/

public section

open Function Set Topology MulAction

open scoped Pointwise

namespace TauCeti.MulAction

variable {G X : Type*} [Group G] [MulAction G X] {x y : X} {U V : Set X}

section Clean

variable [TopologicalSpace X]

/-- An open neighbourhood `U` of `x` is *`G`-clean* if it is stable under the stabiliser of `x`
and disjoint from its translates by the other elements of `G` (Hansen–Johansson, the definition
before Lemma 5.2). For a right action, apply it to the left action of the opposite group. -/
structure IsGClean (G : Type*) {X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    (x : X) (U : Set X) : Prop where
  /-- `U` is open. -/
  isOpen : IsOpen U
  /-- `U` contains `x`. -/
  mem : x ∈ U
  /-- `U` is stable under the stabiliser of `x`. -/
  smul_eq : ∀ g : G, g • x = x → g • U = U
  /-- `U` is disjoint from its translates by the elements not fixing `x`. -/
  disjoint_smul : ∀ g : G, g • x ≠ x → Disjoint U (g • U)

namespace IsGClean

/-- A `G`-clean neighbourhood of `x` is a neighbourhood of `x`. -/
theorem mem_nhds (hU : IsGClean G x U) : U ∈ 𝓝 x :=
  hU.isOpen.mem_nhds hU.mem

/-- In a `G`-clean neighbourhood of `x`, an element of `G` carries a point of `U` into `U` exactly
when it fixes `x`. -/
theorem smul_mem_iff (hU : IsGClean G x U) (hy : y ∈ U) {g : G} : g • y ∈ U ↔ g • x = x := by
  refine ⟨fun hgy ↦ ?_, fun hg ↦ hU.smul_eq g hg ▸ smul_mem_smul_set hy⟩
  by_contra hg
  exact Set.disjoint_left.mp (hU.disjoint_smul g hg) hgy (smul_mem_smul_set hy)

/-- The intersection of a `G`-clean neighbourhood of `x` with an open neighbourhood of `x` that is
stable under the stabiliser of `x` is `G`-clean. -/
theorem inter_of_isOpen (hU : IsGClean G x U) (hV : IsOpen V) (hxV : x ∈ V)
    (hVs : ∀ g : G, g • x = x → g • V = V) : IsGClean G x (U ∩ V) where
  isOpen := hU.isOpen.inter hV
  mem := ⟨hU.mem, hxV⟩
  smul_eq g hg := by rw [smul_set_inter, hU.smul_eq g hg, hVs g hg]
  disjoint_smul g hg :=
    (hU.disjoint_smul g hg).mono inter_subset_left (smul_set_mono inter_subset_left)

/-- The intersection of two `G`-clean neighbourhoods of `x` is `G`-clean. -/
theorem inter (hU : IsGClean G x U) (hV : IsGClean G x V) : IsGClean G x (U ∩ V) :=
  hU.inter_of_isOpen hV.isOpen hV.mem hV.smul_eq

/-- Let `f : X → Y` be a continuous equivariant map such that every element of `G` fixing `f x`
fixes `x`, so that `x` and `f x` have the same stabiliser. Then the preimage of a `G`-clean
neighbourhood of `f x` is a `G`-clean neighbourhood of `x`. Without the hypothesis on stabilisers
the preimage can be stable under elements moving `x`, and then it is not clean at `x`. -/
theorem preimage {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {W : Set Y} (f : X →[G] Y)
    (hf : Continuous f) (hstab : ∀ g : G, g • f x = f x → g • x = x)
    (hW : IsGClean G (f x) W) : IsGClean G x (f ⁻¹' W) where
  isOpen := hW.isOpen.preimage hf
  mem := hW.mem
  smul_eq g hg := by
    rw [← Group.preimage_smul_set, hW.smul_eq g (by rw [← map_smul, hg])]
  disjoint_smul g hg := by
    rw [← Group.preimage_smul_set]
    exact (hW.disjoint_smul g (mt (hstab g) hg)).preimage f

/-- Let `f : X → Y` be a continuous equivariant map such that every element of `G` fixing `f x`
fixes `x`, let `W` be a `G`-clean neighbourhood of `f x`, and let `V` be an open neighbourhood of
`x` stable under the stabiliser of `x`. Then `f ⁻¹' W ∩ V` is a `G`-clean neighbourhood of `x`
(Hansen–Johansson, proof of Theorem 5.3, where `f` is the projection to a maximal Hausdorff
quotient). -/
theorem preimage_inter {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {W : Set Y}
    (f : X →[G] Y) (hf : Continuous f) (hstab : ∀ g : G, g • f x = f x → g • x = x)
    (hW : IsGClean G (f x) W) (hV : IsOpen V) (hxV : x ∈ V)
    (hVs : ∀ g : G, g • x = x → g • V = V) : IsGClean G x (f ⁻¹' W ∩ V) :=
  (hW.preimage f hf hstab).inter_of_isOpen hV hxV hVs

/-- Translating a `G`-clean neighbourhood of `x` by `g` gives a `G`-clean neighbourhood of
`g • x`: the stabiliser of `g • x` is the conjugate `g H_x g⁻¹`. -/
theorem smul [ContinuousConstSMul G X] (hU : IsGClean G x U) (g : G) :
    IsGClean G (g • x) (g • U) := by
  have key (k : G) : g • (g⁻¹ * k * g) • U = k • g • U := by
    rw [smul_smul, smul_smul]
    congr 1
    group
  have hconj (k : G) : (g⁻¹ * k * g) • x = x ↔ k • g • x = g • x := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
  exact
    { isOpen := hU.isOpen.smul g
      mem := smul_mem_smul_set hU.mem
      smul_eq k hk := by rw [← key, hU.smul_eq _ ((hconj k).mpr hk)]
      disjoint_smul k hk := by
        rw [← key, disjoint_smul_set]
        exact hU.disjoint_smul _ (mt (hconj k).mp hk) }

end IsGClean

/-- For an action fixing every point, for instance an action of the trivial group, the `G`-clean
neighbourhoods of `x` are exactly its open neighbourhoods. -/
theorem isGClean_iff_of_forall_smul_eq (h : ∀ (g : G) (y : X), g • y = y) :
    IsGClean G x U ↔ IsOpen U ∧ x ∈ U :=
  ⟨fun hU ↦ ⟨hU.isOpen, hU.mem⟩, fun ⟨hUo, hxU⟩ ↦
    { isOpen := hUo
      mem := hxU
      smul_eq g _ := by ext y; rw [mem_smul_set_iff_inv_smul_mem, h]
      disjoint_smul g hg := absurd (h g x) hg }⟩

/-- The singleton `{x}` is `G`-clean at `x` exactly when it is open. -/
theorem isGClean_singleton_iff : IsGClean G x {x} ↔ IsOpen ({x} : Set X) :=
  ⟨fun h ↦ h.isOpen, fun h ↦
    { isOpen := h
      mem := rfl
      smul_eq g hg := by rw [smul_set_singleton, hg]
      disjoint_smul g hg := by rw [smul_set_singleton, disjoint_singleton]; exact hg.symm }⟩

/-- **Clean neighbourhoods exist.** For a finite group acting by continuous maps on a Hausdorff
space, every neighbourhood of a point `x` contains a `G`-clean neighbourhood of `x`
(Hansen–Johansson, Lemma 5.2). -/
theorem exists_isGClean [Finite G] [ContinuousConstSMul G X] [T2Space X] (x : X) (V : Set X)
    (hV : V ∈ 𝓝 x) : ∃ U ⊆ V, IsGClean G x U := by
  -- Separate the finitely many points of the orbit of `x` by pairwise disjoint open sets `W`.
  obtain ⟨W, hW, hWd⟩ := (finite_range fun g : G ↦ g • x).t2_separation
  -- `U` consists of the points `y` with `g • y ∈ W (g • x)` for all `g`, and `h • y` in the
  -- interior of `V` for all `h` fixing `x`.
  let U : Set X := (⋂ g : G, (g • ·) ⁻¹' W (g • x)) ∩
    ⋂ h : stabilizer G x, ((h : G) • ·) ⁻¹' interior V
  -- Both conditions are preserved by the stabiliser, because `g * k` and `g` move `x` alike.
  have hstab : ∀ k : G, k • x = x → k • U ⊆ U := by
    rintro k hk _ ⟨y, ⟨hyW, hyV⟩, rfl⟩
    simp only [U, mem_inter_iff, mem_iInter, mem_preimage, smul_smul] at hyW hyV ⊢
    refine ⟨fun g ↦ ?_, fun h ↦ hyV ⟨h * k, mul_mem h.property hk⟩⟩
    simpa [mul_smul, hk] using hyW (g * k)
  refine ⟨U, fun y hy ↦ interior_subset (by simpa using mem_iInter.mp hy.2 1), ?_⟩
  refine
    { isOpen := (isOpen_iInter_of_finite fun g ↦ (hW _).2.preimage (continuous_const_smul g)).inter
        (isOpen_iInter_of_finite fun h ↦ isOpen_interior.preimage (continuous_const_smul _))
      mem := ⟨mem_iInter.mpr fun g ↦ (hW _).1, mem_iInter.mpr fun h ↦ by
        simpa [mem_stabilizer_iff.mp h.property] using mem_interior_iff_mem_nhds.mpr hV⟩
      smul_eq k hk := (hstab k hk).antisymm fun y hy ↦ ?_
      disjoint_smul g hg := Set.disjoint_left.mpr ?_ }
  · -- `U = k • (k⁻¹ • U) ⊆ k • U`.
    rw [← smul_inv_smul k y]
    exact smul_mem_smul_set (hstab k⁻¹ (by rw [inv_smul_eq_iff, hk]) (smul_mem_smul_set hy))
  · -- A point of `U ∩ g • U` would lie in both `W x` and `W (g • x)`.
    rintro _ hy ⟨z, hz, rfl⟩
    have hdisj := hWd ⟨1, one_smul G x⟩ ⟨g, rfl⟩ (Ne.symm hg)
    exact Set.disjoint_left.mp hdisj (by simpa using mem_iInter.mp hy.1 1)
      (mem_iInter.mp hz.1 g)

/-- **Clean neighbourhoods of properly discontinuous actions.** For a group acting properly
discontinuously by continuous maps on a locally compact Hausdorff space, every neighbourhood of a
point `x` contains a `G`-clean neighbourhood of `x`. -/
theorem exists_isGClean_of_properlyDiscontinuousSMul [ProperlyDiscontinuousSMul G X]
    [ContinuousConstSMul G X] [T2Space X] [LocallyCompactSpace X] (x : X) (V : Set X)
    (hV : V ∈ 𝓝 x) : ∃ U ⊆ V, IsGClean G x U := by
  -- The action is proper for the discrete topology on `G`.
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : ProperSMul G X := properlyDiscontinuousSMul_iff_properSMul.1 inferInstance
  obtain ⟨U, hUV, hUo, hxU, hs, hd⟩ :=
    ProperSMul.exists_isOpen_image_smul_eq_and_disjoint G x hV
  exact ⟨U, hUV, hUo, hxU, hs, fun g hg ↦ (hd g hg).symm⟩

/-- The orbit projection of a properly discontinuous action by continuous maps on a locally compact
Hausdorff space is not constant near a point `x` which is not isolated: no other point of a clean
neighbourhood of `x` lies in the orbit of `x`. -/
theorem not_eventuallyConst_quotientMk [ProperlyDiscontinuousSMul G X] [ContinuousConstSMul G X]
    [T2Space X] [LocallyCompactSpace X] (x : X) [(𝓝[≠] x).NeBot] :
    ¬ Filter.EventuallyConst (Quotient.mk (orbitRel G X)) (𝓝 x) := by
  obtain ⟨W, -, hW⟩ := exists_isGClean_of_properlyDiscontinuousSMul (G := G) x Set.univ
    Filter.univ_mem
  refine not_eventuallyConst_nhds_of_eventually_ne ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hW.mem_nhds] with y hyx hyW h
  obtain ⟨g, rfl⟩ := quotientMk_eq_quotientMk_iff_exists_smul_eq.1 h.symm
  exact hyx ((hW.smul_mem_iff hW.mem).1 hyW)

end Clean

/-! ### The contracted product -/

variable (G) in
/-- The relation on `G × U` identifying `(g, u)` with `(g * h⁻¹, h • u)` for every `h` fixing
`x`; it does not require `U` to be stable under the stabiliser of `x`. -/
def cleanContractedRel (x : X) (U : Set X) : Setoid (G × U) where
  r p q := ∃ h : G, h • x = x ∧ q.1 = p.1 * h⁻¹ ∧ (q.2 : X) = h • (p.2 : X)
  iseqv :=
    { refl p := ⟨1, one_smul G x, by simp, by simp⟩
      symm := by
        rintro p q ⟨h, hx, h₁, h₂⟩
        exact ⟨h⁻¹, by rw [inv_smul_eq_iff, hx], by simp [h₁], by simp [h₂]⟩
      trans := by
        rintro p q r ⟨h, hx, h₁, h₂⟩ ⟨k, kx, k₁, k₂⟩
        exact ⟨k * h, by rw [mul_smul, hx, kx], by simp [k₁, h₁, mul_assoc],
          by rw [k₂, h₂, mul_smul]⟩ }

variable (G) in
/-- The contracted product `G ×^{H_x} U`: the quotient of `G × U` by the relation identifying
`(g, u)` with `(g * h⁻¹, h • u)` for every `h` in the stabiliser `H_x` of `x`. -/
def CleanContracted (x : X) (U : Set X) : Type _ :=
  Quotient (cleanContractedRel G x U)

namespace CleanContracted

/-- The class `[g, u]` of `(g, u)` in the contracted product. -/
def mk (g : G) (u : U) : CleanContracted G x U :=
  Quotient.mk _ (g, u)

theorem mk_surjective : Surjective fun p : G × U ↦ (mk p.1 p.2 : CleanContracted G x U) :=
  Quotient.mk_surjective

/-- Two classes `[g, u]` and `[g', u']` agree exactly when `g' = g * h⁻¹` and `u' = h • u` for some
`h` fixing `x`. -/
theorem mk_eq_mk_iff {g g' : G} {u u' : U} :
    (mk g u : CleanContracted G x U) = mk g' u' ↔
      ∃ h : G, h • x = x ∧ g' = g * h⁻¹ ∧ (u' : X) = h • (u : X) :=
  Quotient.eq

/-- Induction on the contracted product: a property of all classes `[g, u]` holds everywhere. -/
@[elab_as_elim]
theorem ind {motive : CleanContracted G x U → Prop} (mk : ∀ (g : G) (u : U), motive (mk g u))
    (c : CleanContracted G x U) : motive c :=
  Quotient.ind (fun p ↦ mk p.1 p.2) c

/-- The universal property of the contracted product: a function `f g u` that is unchanged when
`(g, u)` is replaced by `(g * h⁻¹, h • u)` for `h` fixing `x` descends to `G ×^{H_x} U`. -/
def lift {α : Sort*} (f : G → U → α)
    (hf : ∀ (g : G) (u : U) (h : G), h • x = x → ∀ u' : U, (u' : X) = h • (u : X) →
      f (g * h⁻¹) u' = f g u) :
    CleanContracted G x U → α :=
  Quotient.lift (fun p : G × U ↦ f p.1 p.2) <| by
    rintro ⟨g, u⟩ ⟨g', u'⟩ ⟨h, hx, h₁, h₂⟩
    exact (h₁ ▸ hf g u h hx u' h₂).symm

@[simp]
theorem lift_mk {α : Sort*} (f : G → U → α)
    (hf : ∀ (g : G) (u : U) (h : G), h • x = x → ∀ u' : U, (u' : X) = h • (u : X) →
      f (g * h⁻¹) u' = f g u) (g : G) (u : U) :
    lift f hf (mk g u) = f g u :=
  (rfl)

end CleanContracted

variable (G) in
/-- The map `G ×^{H_x} U → X`, `[g, u] ↦ g • u`. -/
def cleanContractedMap (x : X) (U : Set X) : CleanContracted G x U → X :=
  CleanContracted.lift (fun g u ↦ g • (u : X)) fun g u h _ u' hu' ↦ by
    rw [hu', mul_smul, inv_smul_smul]

@[simp]
theorem cleanContractedMap_mk (g : G) (u : U) :
    cleanContractedMap G x U (CleanContracted.mk g u) = g • (u : X) :=
  (rfl)

/-- The image of the contracted product in `X` is the union of the translates of `U`. -/
theorem range_cleanContractedMap : range (cleanContractedMap G x U) = ⋃ g : G, g • U := by
  ext y
  simp only [mem_range, mem_iUnion, mem_smul_set]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨⟨g, u⟩, rfl⟩ := CleanContracted.mk_surjective c
    exact ⟨g, u, u.property, rfl⟩
  · rintro ⟨g, u, hu, rfl⟩
    exact ⟨CleanContracted.mk g ⟨u, hu⟩, rfl⟩

/-- The map `[g, u] ↦ g • u` is injective on the contracted product `G ×^{H_x} U` exactly when `U`
is disjoint from its translates by the elements of `G` not fixing `x`. -/
theorem injective_cleanContractedMap_iff :
    Injective (cleanContractedMap G x U) ↔ ∀ g : G, g • x ≠ x → Disjoint U (g • U) := by
  refine ⟨fun hinj g hg ↦ Set.disjoint_left.mpr ?_, fun hd c c' hcc' ↦ ?_⟩
  · -- If `y = g • z` with `y, z ∈ U`, then `[1, y] = [g, z]`, which forces `g` to fix `x`.
    rintro _ hy ⟨z, hz, rfl⟩
    have := hinj (a₁ := CleanContracted.mk 1 ⟨_, hy⟩) (a₂ := CleanContracted.mk g ⟨z, hz⟩)
      (by simp)
    obtain ⟨h, hhx, rfl, -⟩ := CleanContracted.mk_eq_mk_iff.mp this
    exact hg (by rw [one_mul, inv_smul_eq_iff, hhx])
  · -- If `g • u = g' • u'`, then `g'⁻¹ * g` carries `u` to `u'` in `U`, so it fixes `x`.
    obtain ⟨⟨g, u⟩, rfl⟩ := CleanContracted.mk_surjective c
    obtain ⟨⟨g', u'⟩, rfl⟩ := CleanContracted.mk_surjective c'
    simp only [cleanContractedMap_mk] at hcc'
    have hu' : (g'⁻¹ * g) • (u : X) = u' := by rw [mul_smul, hcc', inv_smul_smul]
    refine CleanContracted.mk_eq_mk_iff.mpr ⟨g'⁻¹ * g, ?_, by group, hu'.symm⟩
    by_contra hne
    exact Set.disjoint_left.mp (hd _ hne) (hu' ▸ u'.property) (smul_mem_smul_set u.property)

variable [TopologicalSpace X]

/-- **The injectivity criterion.** An open neighbourhood `U` of `x` is `G`-clean at `x` exactly
when it is stable under the stabiliser of `x` and `[g, u] ↦ g • u` is injective on the contracted
product `G ×^{H_x} U`. -/
theorem isGClean_iff_injective (hU : IsOpen U) (hx : x ∈ U) :
    IsGClean G x U ↔
      (∀ h : G, h • x = x → h • U = U) ∧ Injective (cleanContractedMap G x U) := by
  rw [injective_cleanContractedMap_iff]
  exact ⟨fun hc ↦ ⟨hc.smul_eq, hc.disjoint_smul⟩, fun ⟨hstab, hd⟩ ↦ ⟨hU, hx, hstab, hd⟩⟩

/-! ### Examples -/

-- The empty set is invariant and has disjoint translates, but is never `G`-clean: it is not a
-- neighbourhood of `x`.
example : ¬IsGClean G x ∅ := fun h ↦ h.mem

-- If `g` moves `x` but carries a point `y` of `U` into `U`, then `U` is not `G`-clean at `x`.
example {g : G} (hg : g • x ≠ x) (hy : y ∈ U) (hgy : g • y ∈ U) : ¬IsGClean G x U :=
  fun h ↦ hg ((h.smul_mem_iff hy).mp hgy)

-- For the discrete topology, `{x}` is `G`-clean at `x`.
example [DiscreteTopology X] : IsGClean G x {x} :=
  isGClean_singleton_iff.mpr (isOpen_discrete _)

-- For the trivial group every open neighbourhood of `x` is `G`-clean.
example [Subsingleton G] : IsGClean G x U ↔ IsOpen U ∧ x ∈ U :=
  isGClean_iff_of_forall_smul_eq fun g y ↦ by rw [Subsingleton.elim g 1, one_smul]

-- The contracted product of the empty set is empty.
example : IsEmpty (CleanContracted G x ∅) :=
  ⟨fun c ↦ by
    obtain ⟨⟨_, u⟩, -⟩ := CleanContracted.mk_surjective c
    exact u.property⟩

-- For an action fixing every point, the contracted product of an open neighbourhood `U` of `x`
-- maps injectively onto `U`.
example (h : ∀ (g : G) (y : X), g • y = y) (hU : IsOpen U) (hx : x ∈ U) :
    Injective (cleanContractedMap G x U) ∧ range (cleanContractedMap G x U) = U := by
  refine ⟨((isGClean_iff_injective hU hx).mp
    ((isGClean_iff_of_forall_smul_eq h).mpr ⟨hU, hx⟩)).2, ?_⟩
  rw [range_cleanContractedMap]
  exact iUnion_eq_const fun g ↦ by ext y; rw [mem_smul_set_iff_inv_smul_mem, h]

-- The contracted product of `{x}` maps bijectively onto the orbit of `x`, even when the
-- stabiliser of `x` is nontrivial.
example : Injective (cleanContractedMap G x {x}) ∧
    range (cleanContractedMap G x {x}) = orbit G x := by
  refine ⟨injective_cleanContractedMap_iff.mpr fun g hg ↦ ?_, ?_⟩
  · rw [smul_set_singleton, disjoint_singleton]
    exact hg.symm
  · rw [range_cleanContractedMap]
    ext y
    simp [mem_orbit_iff, eq_comm]

section NegReal

-- For `ℤ/2 = ℤˣ` acting on `ℝ` by negation, `(1/2, 3/2)` is clean at `1`, whose stabiliser is
-- trivial: its translate `(-3/2, -1/2)` is disjoint from it.
example : IsGClean ℤˣ (1 : ℝ) (Ioo (1 / 2) (3 / 2)) where
  isOpen := isOpen_Ioo
  mem := by norm_num
  smul_eq g hg := by
    obtain rfl | rfl := Int.units_eq_one_or g
    · ext y
      rw [mem_smul_set_iff_inv_smul_mem, inv_one, one_smul]
    · norm_num [Units.neg_smul, one_smul] at hg
  disjoint_smul g hg := by
    obtain rfl | rfl := Int.units_eq_one_or g
    · exact absurd (one_smul ℤˣ _) hg
    · refine Set.disjoint_left.mpr ?_
      rintro _ hy ⟨z, hz, rfl⟩
      simp only [Units.neg_smul, one_smul, mem_Ioo] at hy
      linarith [hy.1, hz.1]

-- `(-1, 1)` is clean at `0`, whose stabiliser is all of `ℤˣ`: it is its own translate.
example : IsGClean ℤˣ (0 : ℝ) (Ioo (-1) 1) where
  isOpen := isOpen_Ioo
  mem := by norm_num
  smul_eq g _ := by
    obtain rfl | rfl := Int.units_eq_one_or g
    · ext y
      rw [mem_smul_set_iff_inv_smul_mem, inv_one, one_smul]
    · ext y
      rw [mem_smul_set_iff_inv_smul_mem, Int.units_inv_eq_self, Units.neg_smul, one_smul,
        mem_Ioo, mem_Ioo]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  disjoint_smul g hg := absurd (smul_zero g) hg

-- `(-1/2, 3/2)` is not clean at `1`: it contains both `1/4` and its translate `-1/4`.
example : ¬IsGClean ℤˣ (1 : ℝ) (Ioo (-1 / 2) (3 / 2)) := fun h ↦ by
  have := (h.smul_mem_iff (y := 1 / 4) (g := -1) (by norm_num)).mp
    (by norm_num [Units.neg_smul, one_smul])
  norm_num [Units.neg_smul, one_smul] at this

end NegReal

end TauCeti.MulAction
