/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.LocallyConstant.Algebra
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import TauCeti.Algebra.Group.Indicator

/-!
# Functions given by their values on the connected components of a set

A function `φ` on the connected components of a set `s` defines a function on the ambient space,
`TauCeti.componentFun φ`, equal to `φ c` on the component `c` of `s` and to `0` off `s`. It is
additive and homogeneous in `φ`. When `s` is open in a locally connected space, every component
of `s` is open, so `componentFun φ` is locally constant on `s`.

The same holds for a splitting of `s` into two disjoint open pieces `U` and `V`, without passing
through the components: the function equal to `c` on `U` and to `d` on `V` is locally constant on
`s = U ∪ V`.

On the whole of a locally connected space `X` this is an equivalence: a locally constant function
is constant on each connected component, so precomposition with `ConnectedComponents.mk`
identifies the functions on `ConnectedComponents X` with the locally constant functions on `X`
(`LocallyConstant.connectedComponentsLinearEquiv`). Over a division ring `K`, the locally constant
`K`-valued functions therefore form a space whose dimension is the number of connected components
(`LocallyConstant.finrank_eq_natCard_connectedComponents`); both sides are `0` when there are
infinitely many components.

## Main declarations

* `TauCeti.componentFun`: the function equal to `φ c` on the component `c` of `s` and to `0` off
  `s`.
* `TauCeti.isLocallyConstant_componentFun`: on an open set of a locally connected space,
  `componentFun φ` is locally constant.
* `IsLocallyConstant.apply_eq_of_isPreconnected_of_subset`: a function that is locally constant
  on `s` is constant on every preconnected subset of `s`.
* `TauCeti.isLocallyConstant_domRestrict_indicator_add_indicator`: if `s` is the union of disjoint
  open sets `U` and `V`, the function equal to `c` on `U` and to `d` on `V` is locally constant on
  `s`.
* `isLocallyConstant_connectedComponentsMk`: on a locally connected space, the map to the connected
  components is locally constant.
* `LocallyConstant.exists_eq_comp_connectedComponentsMk`: a locally constant function factors
  through the connected components.
* `LocallyConstant.connectedComponentsLinearEquiv`: on a locally connected space, the functions on
  the connected components are the locally constant functions.
* `LocallyConstant.finrank_eq_natCard_connectedComponents`: on a locally connected space, the
  locally constant `K`-valued functions have dimension the number of connected components.
* `LocallyConstant.instFiniteDimensional`: on a locally connected space with finitely many
  connected components, for instance a compact one, they form a finite-dimensional space.
-/

public section

namespace TauCeti

open Set

variable {X β : Type*} [TopologicalSpace X] {s : Set X}

open scoped Classical in
/-- The function equal to `φ c` on the connected component `c` of `s`, and to `0` off `s`. -/
noncomputable def componentFun [Zero β] (φ : ConnectedComponents s → β) (x : X) : β :=
  if hx : x ∈ s then φ (ConnectedComponents.mk ⟨x, hx⟩) else 0

@[simp]
theorem componentFun_of_mem [Zero β] (φ : ConnectedComponents s → β) {x : X} (hx : x ∈ s) :
    componentFun φ x = φ (ConnectedComponents.mk ⟨x, hx⟩) := by
  simp [componentFun, hx]

@[simp]
theorem componentFun_of_notMem [Zero β] (φ : ConnectedComponents s → β) {x : X} (hx : x ∉ s) :
    componentFun φ x = 0 := by
  simp [componentFun, hx]

@[simp]
theorem componentFun_zero [Zero β] : componentFun (0 : ConnectedComponents s → β) = 0 := by
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

@[simp]
theorem componentFun_add [AddZeroClass β] (φ ψ : ConnectedComponents s → β) :
    componentFun (φ + ψ) = componentFun φ + componentFun ψ := by
  funext x
  by_cases hx : x ∈ s <;> simp [componentFun, hx]

@[simp]
theorem componentFun_smul {R : Type*} [Zero β] [SMulZeroClass R β] (c : R)
    (φ : ConnectedComponents s → β) :
    componentFun (c • φ) = c • componentFun φ := by
  funext x
  by_cases hx : x ∈ s <;> simp [componentFun, hx]

/-- On an open set `s` of a locally connected space, whose components are open,
`componentFun φ` is locally constant on `s`. -/
theorem isLocallyConstant_componentFun [LocallyConnectedSpace X] [Zero β] (hs : IsOpen s)
    (φ : ConnectedComponents s → β) : IsLocallyConstant (s.domRestrict (componentFun φ)) := by
  have := hs.locallyConnectedSpace
  refine IsLocallyConstant.of_constant_on_connected_components fun x y hy => ?_
  simp only [domRestrict_apply, componentFun_of_mem φ x.property, componentFun_of_mem φ y.property]
  exact congrArg φ (ConnectedComponents.coe_eq_coe'.2 hy)

/-- A function `g` that is locally constant on `s`, in the sense that `s.domRestrict g` is locally
constant, is constant on every preconnected subset `t` of `s`. -/
theorem _root_.IsLocallyConstant.apply_eq_of_isPreconnected_of_subset {g : X → β}
    (hg : IsLocallyConstant (s.domRestrict g)) {t : Set X} (ht : IsPreconnected t) (hts : t ⊆ s)
    {y z : X} (hy : y ∈ t) (hz : z ∈ t) : g y = g z := by
  have hpre : IsPreconnected (((↑) : s → X) ⁻¹' t) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ hts)]
  exact hg.apply_eq_of_isPreconnected hpre (x := ⟨y, hts hy⟩) (y := ⟨z, hts hz⟩) hy hz

/-- If `s` is the union of disjoint open sets `U` and `V`, the function equal to `c` on `U` and to
`d` on `V` is locally constant on `s`. -/
theorem isLocallyConstant_domRestrict_indicator_add_indicator [AddZeroClass β] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) (hUV : s = U ∪ V) (c d : β) :
    IsLocallyConstant (s.domRestrict (U.indicator (fun _ => c) + V.indicator (fun _ => d))) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  rcases (hUV ▸ z.property : (z : X) ∈ U ∪ V) with hz | hz
  · filter_upwards [(hU.preimage continuous_subtypeVal).mem_nhds hz] with w hw
    simp only [domRestrict_apply, hd.indicator_add_indicator_apply_of_mem_left _ _ hw,
      hd.indicator_add_indicator_apply_of_mem_left _ _ hz]
  · filter_upwards [(hV.preimage continuous_subtypeVal).mem_nhds hz] with w hw
    simp only [domRestrict_apply, hd.indicator_add_indicator_apply_of_mem_right _ _ hw,
      hd.indicator_add_indicator_apply_of_mem_right _ _ hz]

end TauCeti

/-- On a locally connected space, whose connected components are open, the map sending a point to
its connected component is locally constant. -/
theorem isLocallyConstant_connectedComponentsMk {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] :
    IsLocallyConstant (ConnectedComponents.mk : X → ConnectedComponents X) :=
  (IsLocallyConstant.iff_continuous _).2 ConnectedComponents.continuous_coe

namespace LocallyConstant

variable {X Y : Type*} [TopologicalSpace X]

/-- A locally constant function factors through the connected components: it is constant on each
of them. -/
theorem exists_eq_comp_connectedComponentsMk (f : LocallyConstant X Y) :
    ∃ g : ConnectedComponents X → Y, ⇑f = g ∘ ConnectedComponents.mk := by
  refine ⟨fun C ↦ f C.out, funext fun x ↦ ?_⟩
  -- The chosen representative of the component of `x` lies in the component of `x`.
  have hx : (ConnectedComponents.mk x).out ∈ connectedComponent x :=
    ConnectedComponents.coe_eq_coe'.1 (ConnectedComponents.mk x).out_eq
  exact f.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    mem_connectedComponent hx

variable [LocallyConnectedSpace X] (A M : Type*) [Semiring A] [AddCommMonoid M] [Module A M]

/-- On a locally connected space, whose connected components are open, precomposition with
`ConnectedComponents.mk` identifies the functions on the connected components with the locally
constant functions. -/
noncomputable def connectedComponentsLinearEquiv :
    (ConnectedComponents X → M) ≃ₗ[A] LocallyConstant X M :=
  LinearEquiv.ofBijective
    (isLocallyConstant_connectedComponentsMk.funLeft A M)
    ⟨IsLocallyConstant.funLeft_injective _ ConnectedComponents.surjective_coe A M, fun f ↦
      (exists_eq_comp_connectedComponentsMk f).imp fun _ hg ↦ ext fun x ↦ by
        rw [IsLocallyConstant.coe_funLeft]
        exact (congrFun hg x).symm⟩

@[simp]
theorem coe_connectedComponentsLinearEquiv (g : ConnectedComponents X → M) :
    ⇑(connectedComponentsLinearEquiv A M g) = g ∘ ConnectedComponents.mk := by
  rw [connectedComponentsLinearEquiv]
  exact IsLocallyConstant.coe_funLeft _ A M g

@[simp]
theorem connectedComponentsLinearEquiv_symm_apply_mk (f : LocallyConstant X M) (x : X) :
    (connectedComponentsLinearEquiv A M).symm f (ConnectedComponents.mk x) = f x := by
  have h := DFunLike.congr_fun ((connectedComponentsLinearEquiv A M).apply_symm_apply f) x
  rwa [coe_connectedComponentsLinearEquiv] at h

variable (X) in
/-- **Locally constant functions count connected components.** On a locally connected space, the
locally constant `K`-valued functions form a space whose dimension is the number of connected
components. When there are infinitely many components both sides are `0`. -/
theorem finrank_eq_natCard_connectedComponents (K : Type*) [DivisionRing K] :
    Module.finrank K (LocallyConstant X K) = Nat.card (ConnectedComponents X) := by
  rw [← (connectedComponentsLinearEquiv K K).finrank_eq]
  rcases finite_or_infinite (ConnectedComponents X) with hC | hC
  · have : Fintype (ConnectedComponents X) := Fintype.ofFinite _
    rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  · rw [Nat.card_eq_zero_of_infinite, Module.finrank, rank_fun_infinite]
    exact Cardinal.toNat_apply_of_aleph0_le (Cardinal.infinite_iff.mp inferInstance)

/-- **Locally constant functions on a locally connected space with finitely many connected
components form a finite-dimensional space**, for instance on a compact locally connected space. -/
instance instFiniteDimensional [Finite (ConnectedComponents X)] (K : Type*) [DivisionRing K] :
    FiniteDimensional K (LocallyConstant X K) :=
  (connectedComponentsLinearEquiv K K).finiteDimensional

end LocallyConstant
