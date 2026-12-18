/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.AutomorphyBundle
public import TauCeti.Topology.VectorBundle.FiniteRank.Monoidal

/-!
# Vector bundles associated with representations of a deck group

Let `p : E → X` present `X` as the quotient of `E` by a group `G` in the sense of Mathlib's
`IsQuotientCoveringMap p G`, and let `ρ : G →* (F →L[𝕜] F)ˣ` be a representation of `G` on a
normed space `F`. The associated vector bundle `E ×_G F` over `X` is the quotient of `E × F` by
`g • (y, v) = (g • y, ρ g v)`. Rather than forming that quotient, this file builds the bundle
from its transition functions, as a Mathlib `VectorBundleCore`,
`IsQuotientCoveringMap.associatedCore`, and then identifies its total space with the quotient.

The charts are indexed by the points of `E`. The chart through `e : E` lives over the domain of
the local section `IsLocalHomeomorph.localInverseAt` of `p` through `e`. Over a point `x` where
the local sections through `e` and `e'` are both defined, they differ by a unique deck
transformation `IsQuotientCoveringMap.deckChange e e' x` from
`TauCeti.Topology.Covering.DeckChange`. As `x` varies this group element is
locally constant (`IsQuotientCoveringMap.eventually_deckChange_eq`), and it satisfies the cocycle
identity `deckChange e' e'' x * deckChange e e' x = deckChange e e'' x`. The transition from the
chart through `e` to the chart through `e'` is `ρ (deckChange e e' x)`. Being locally constant,
these transitions are smooth, even analytic, for any manifold structure on `X`; the manifold
consequences are in `TauCeti.Geometry.Manifold.Quotient.AssociatedBundle`.

Sections of the associated bundle are the same as `ρ`-equivariant functions `f : E → F`, those
with `f (g • y) = ρ g (f y)` (`IsQuotientCoveringMap.associatedSectionEquiv`). The value of `f`
at `y` is the coordinate of the section at `p y` in the chart through `y`, and over the domain of
the chart through `y` the section reads `x ↦ f (localInverseAt y x)`
(`IsQuotientCoveringMap.localTriv_associatedCore_apply_snd`).

Choosing a preimage over each base point presents the associated bundle for a finite-rank
representation `ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ` as a point-indexed core
`IsQuotientCoveringMap.associatedFiniteRankCore ρ` in `TauCeti.FiniteRankBundleCore`. For a
character `χ : G →* 𝕜ˣ` the associated bundle is the line bundle
`IsQuotientCoveringMap.characterCore χ`, whose transitions multiply by `χ (deckChange e e' x)`,
and its point-indexed rank-one specialization `IsQuotientCoveringMap.characterFiniteRankCore χ` is
homeomorphic on total spaces via `IsQuotientCoveringMap.characterFiniteRankCoreHomeomorph` and
compatible with the monoidal tensor product and `TauCeti.tensorPow`:
* `IsQuotientCoveringMap.characterFiniteRankCoreOneIso`: `L_1 ≅ 𝟙_`;
* `IsQuotientCoveringMap.characterFiniteRankCoreMulIso`: `L_χ ⊗ L_ψ ≅ L_{χ * ψ}`;
* `IsQuotientCoveringMap.characterFiniteRankCoreTensorPowerIso`: `L_χ^{\otimes m} ≅ L_{χ ^ m}`.

The pair `(y, v) ∈ E × F` represents the point over `p y` whose coordinate in the chart through
`y` is `v` (`IsQuotientCoveringMap.associatedMk`). Two pairs represent the same point exactly when
they lie in one orbit of `g • (y, v) = (g • y, ρ g v)`
(`IsQuotientCoveringMap.associatedMk_eq_associatedMk_iff`). Near `(e, v)` the map
`E × F → E ×_G F` is `p × id` read in the chart through `e`, because over the image of the local
section of `p` through `e` the deck transformation between the local sections through `y` and `e`
is trivial (`IsQuotientCoveringMap.deckChange_eq_one_of_mem_target`). So it is a local
homeomorphism (`IsQuotientCoveringMap.isLocalHomeomorph_associatedMk`) and an open quotient map
(`IsQuotientCoveringMap.isOpenQuotientMap_associatedMk`): the total space of the bundle built from
transition functions is homeomorphic to the quotient of `E × F` by the orbit relation
(`IsQuotientCoveringMap.associatedQuotientHomeomorph`). This quotient API follows the one for the
bundle `P ×_G F` associated with a principal bundle `P` in
`TauCeti.Topology.FiberBundle.Associated.Basic`: its orbit relation
`TauCeti.AssociatedBundle.orbitRel`, the open quotient map
`TauCeti.AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk`, and the homeomorphism
`TauCeti.AssociatedBundle.quotientHomeomorph` built from `Topology.IsQuotientMap.homeomorph`.

## Main definitions

* `IsQuotientCoveringMap.associatedCore`: the vector bundle associated with a representation.
* `IsQuotientCoveringMap.characterCore`: the line bundle associated with a character.
* `IsQuotientCoveringMap.associatedSectionEquiv`: sections of the associated bundle are
  equivariant functions upstairs.
* `IsQuotientCoveringMap.associatedMk`: the point of the associated bundle represented by a pair
  in `E × F`.
* `IsQuotientCoveringMap.associatedFiniteRankCore`: point-indexed finite-rank core of a
  representation on `Fin r → 𝕜`.
* `IsQuotientCoveringMap.characterFiniteRankCore`: point-indexed rank-one core of a character,
  together with its monoidal multiplicativity and tensor-power isomorphisms.

## Main results

* `IsQuotientCoveringMap.associatedMk_eq_associatedMk_iff`: the fibres of `E × F → E ×_G F` are
  the orbits of the diagonal action.
* `IsQuotientCoveringMap.isOpenQuotientMap_associatedMk`: the total space of `E ×_G F` is the
  quotient of `E × F`.
* `IsQuotientCoveringMap.associatedQuotientHomeomorph`: the homeomorphism from the quotient of
  `E × F` by the orbit relation `TauCeti.associatedOrbitRel` to the total space.

## References

* Norman Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, Part I,
  §§2–3 and §8 (bundles from coordinate transformations, associated bundles).
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Section 2.2
  (holomorphic line bundles from cocycles).
-/

public section

open Bundle Filter Set Topology
open TauCeti.AutomorphicBundles (AutomorphyFactor)

/-- A constant automorphy factor depends continuously on the base point. -/
theorem TauCeti.AutomorphicBundles.AutomorphyFactor.continuous_ofMonoidHom
    {E G 𝕜 F : Type*} [TopologicalSpace E] [Monoid G] [MulAction G E]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (ρ : G →* (F →L[𝕜] F)ˣ) (g : G) :
    Continuous fun y : E ↦ (AutomorphyFactor.ofMonoidHom ρ g y).val := by
  simp only [ofMonoidHom_apply]
  exact continuous_const

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)

section AssociatedCore

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (ρ : G →* (F →L[𝕜] F)ˣ) {y : E}

/-- The vector bundle associated with a representation of the deck group, viewed as an automorphy
factor constant in the base variable. -/
noncomputable def associatedCore : VectorBundleCore 𝕜 X F E :=
  hp.automorphyCore (AutomorphyFactor.ofMonoidHom ρ) (AutomorphyFactor.continuous_ofMonoidHom ρ)

/-- The core of an associated bundle is the core of the constant automorphy factor. -/
theorem associatedCore_eq_automorphyCore :
    hp.associatedCore ρ = hp.automorphyCore (AutomorphyFactor.ofMonoidHom ρ)
      (AutomorphyFactor.continuous_ofMonoidHom ρ) := (rfl)

/-- The chart through `e` lives over the domain of the local section of `p` through `e`. -/
theorem associatedCore_baseSet (e : E) :
    (hp.associatedCore ρ).baseSet e = (hp.isLocalHomeomorph.localInverseAt e).source := by
  rw [associatedCore_eq_automorphyCore, automorphyCore_baseSet]

/-- The chart through `e` lives over the domain of the local section of `p` through `e`. -/
@[simp]
theorem associatedCore_localTriv_baseSet (e : E) :
    ((hp.associatedCore ρ).localTriv e).baseSet =
      (hp.isLocalHomeomorph.localInverseAt e).source := by
  rw [associatedCore_eq_automorphyCore, automorphyCore_localTriv_baseSet]

/-- The chart through `y` is defined at `p y`. -/
theorem mem_associatedCore_baseSet_self (y : E) : p y ∈ (hp.associatedCore ρ).baseSet y := by
  rw [associatedCore_baseSet]
  exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source

/-- The preferred chart at `x` is the chart through a chosen point over `x`. -/
theorem associatedCore_indexAt (x : X) :
    (hp.associatedCore ρ).indexAt x = Function.surjInv hp.surjective x := by
  rw [associatedCore_eq_automorphyCore, automorphyCore_indexAt]

/-- The transitions of the associated bundle apply `ρ` to the deck transformations between local
sections. -/
@[simp]
theorem associatedCore_coordChange (e e' : E) (x : X) :
    (hp.associatedCore ρ).coordChange e e' x = ρ (hp.deckChange e e' x) := by
  rw [associatedCore_eq_automorphyCore, automorphyCore_coordChange,
    AutomorphyFactor.ofMonoidHom_apply]

/-- The transitions of the associated bundle are locally constant. -/
theorem eventually_associatedCore_coordChange_eq {e e' : E} {x : X}
    (hx : x ∈ (hp.associatedCore ρ).baseSet e ∩ (hp.associatedCore ρ).baseSet e') :
    ∀ᶠ x' in 𝓝 x,
      (hp.associatedCore ρ).coordChange e e' x' = (hp.associatedCore ρ).coordChange e e' x := by
  rw [associatedCore_baseSet, associatedCore_baseSet] at hx
  filter_upwards [hp.eventually_deckChange_eq hx] with x' hx'
  rw [associatedCore_coordChange, associatedCore_coordChange, hx']

/-! ### The line bundle of a character -/

/-- The line bundle over `X` associated with a character `χ` of the deck group: the transition
from the chart through `e` to the chart through `e'` multiplies by `χ (deckChange e e' x)`. -/
noncomputable def characterCore (χ : G →* 𝕜ˣ) : VectorBundleCore 𝕜 X 𝕜 E :=
  hp.associatedCore ((Units.map (algebraMap 𝕜 (𝕜 →L[𝕜] 𝕜)).toMonoidHom).comp χ)

/-- The line bundle of a character is the bundle associated with the character, acting on `𝕜` by
multiplication. -/
theorem characterCore_def (χ : G →* 𝕜ˣ) :
    hp.characterCore χ =
      hp.associatedCore ((Units.map (algebraMap 𝕜 (𝕜 →L[𝕜] 𝕜)).toMonoidHom).comp χ) :=
  (rfl)

/-- The transitions of the line bundle of `χ` multiply by the values of `χ`. -/
@[simp]
theorem characterCore_coordChange_apply (χ : G →* 𝕜ˣ) (e e' : E) (x : X) (v : 𝕜) :
    (hp.characterCore χ).coordChange e e' x v = χ (hp.deckChange e e' x) * v := by
  simp [characterCore_def, ContinuousLinearMap.algebraMap_apply, smul_eq_mul]

/-- The trivial character gives the identity transitions. -/
@[simp]
theorem characterCore_one_coordChange (e e' : E) (x : X) :
    (hp.characterCore (1 : G →* 𝕜ˣ)).coordChange e e' x = ContinuousLinearMap.id 𝕜 𝕜 := by
  ext
  simp

/-! ### Sections as equivariant functions -/

/-- Sections of the bundle associated with `ρ` are the same as `ρ`-equivariant functions on `E`.
The function attached to a section `σ` sends `y` to the coordinate of `σ (p y)` in the chart
through `y`. -/
noncomputable def associatedSectionEquiv :
    (∀ x, (hp.associatedCore ρ).Fiber x) ≃
      {f : E → F // ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y)} :=
  (hp.automorphySectionEquiv (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ)).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ by
        rw [AutomorphyFactor.mem_sections_iff]
        simp only [AutomorphyFactor.ofMonoidHom_apply]
        exact Iff.rfl)

/-- The function upstairs is the automorphy section of the constant factor. -/
theorem associatedSectionEquiv_coe (σ : ∀ x, (hp.associatedCore ρ).Fiber x) :
    (hp.associatedSectionEquiv ρ σ : E → F) =
      (hp.automorphySectionEquiv (AutomorphyFactor.ofMonoidHom ρ)
        (AutomorphyFactor.continuous_ofMonoidHom ρ) σ : E → F) := (rfl)

/-- The equivariant function attached to a section sends `y` to the coordinate of the section at
`p y` in the chart through `y`. -/
@[simp]
theorem associatedSectionEquiv_apply_coe (σ : ∀ x, (hp.associatedCore ρ).Fiber x) (y : E) :
    (hp.associatedSectionEquiv ρ σ : E → F) y =
      ((hp.associatedCore ρ).localTriv y ⟨p y, σ (p y)⟩).2 := by
  rw [hp.associatedSectionEquiv_coe ρ σ]
  exact hp.automorphySectionEquiv_apply_coe (AutomorphyFactor.ofMonoidHom ρ)
      (AutomorphyFactor.continuous_ofMonoidHom ρ) σ y

/-- Inverting the section correspondence amounts to using the constant automorphy factor. -/
@[simp]
theorem associatedSectionEquiv_symm
    (f : {f : E → F // ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y)}) :
    (hp.associatedSectionEquiv ρ).symm f =
      (hp.automorphySectionEquiv (AutomorphyFactor.ofMonoidHom ρ)
        (AutomorphyFactor.continuous_ofMonoidHom ρ)).symm
          ⟨f.val, by
            rw [AutomorphyFactor.mem_sections_iff]
            simp only [AutomorphyFactor.ofMonoidHom_apply]
            exact f.property⟩ := (rfl)

/-- The section attached to an equivariant function `f` takes at `x` the value of `f` at the
point chosen over `x`, read in the preferred chart at `x`. -/
@[simp]
theorem associatedSectionEquiv_symm_apply
    (f : {f : E → F // ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y)}) (x : X) :
    (hp.associatedSectionEquiv ρ).symm f x = (f : E → F) ((hp.associatedCore ρ).indexAt x) := by
    rw [associatedSectionEquiv_symm]
    exact hp.automorphySectionEquiv_symm_apply (AutomorphyFactor.ofMonoidHom ρ)
      (AutomorphyFactor.continuous_ofMonoidHom ρ) _ x

/-- Over the domain of the chart through `y`, a section reads, in that chart, as the
corresponding equivariant function composed with the local section of `p` through `y`. -/
theorem localTriv_associatedCore_apply_snd (σ : ∀ x, (hp.associatedCore ρ).Fiber x) {y : E}
    {x : X} (hx : x ∈ (hp.isLocalHomeomorph.localInverseAt y).source) :
    ((hp.associatedCore ρ).localTriv y ⟨x, σ x⟩).2 =
      (hp.associatedSectionEquiv ρ σ : E → F) (hp.isLocalHomeomorph.localInverseAt y x) := by
  rw [hp.associatedSectionEquiv_coe ρ σ]
  exact hp.localTriv_automorphyCore_apply_snd (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) σ hx

/-- Near `y`, the coordinates in the chart through `y`, pulled back along `p`, agree with
the equivariant function of the section. -/
theorem eventuallyEq_localTriv_associatedSectionEquiv
    (σ : ∀ x, (hp.associatedCore ρ).Fiber x) (y : E) :
    ((fun x ↦ ((hp.associatedCore ρ).localTriv y ⟨x, σ x⟩).2) ∘ p) =ᶠ[𝓝 y]
      (hp.associatedSectionEquiv ρ σ : E → F) := by
  rw [hp.associatedSectionEquiv_coe ρ σ]
  exact hp.eventuallyEq_localTriv_automorphySectionEquiv (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) σ y

/-- The section attached to an equivariant function `f` reads as `x ↦ f (localInverseAt y x)` in
the chart through `y`. -/
theorem localTriv_associatedSectionEquiv_symm_apply_snd
    (f : {f : E → F // ∀ (g : G) (y : E), f (g • y) = (ρ g : F →L[𝕜] F) (f y)}) {y : E} {x : X}
    (hx : x ∈ (hp.isLocalHomeomorph.localInverseAt y).source) :
    ((hp.associatedCore ρ).localTriv y ⟨x, (hp.associatedSectionEquiv ρ).symm f x⟩).2 =
      (f : E → F) (hp.isLocalHomeomorph.localInverseAt y x) := by
  rw [associatedSectionEquiv_symm]
  exact hp.localTriv_automorphySectionEquiv_symm_apply_snd (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) _ hx

/-- The equivariant function attached to a section vanishes at `y` exactly when the section
vanishes at `p y`. -/
theorem associatedSectionEquiv_apply_eq_zero_iff (σ : ∀ x, (hp.associatedCore ρ).Fiber x)
    (y : E) : (hp.associatedSectionEquiv ρ σ : E → F) y = 0 ↔ σ (p y) = 0 := by
  rw [hp.associatedSectionEquiv_coe ρ σ]
  exact hp.automorphySectionEquiv_apply_eq_zero_iff (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) σ y

/-! ### The total space as a quotient of `E × F` -/

/-- The point of the associated bundle `E ×_G F` represented by `(y, v) ∈ E × F`: the point over
`p y` whose coordinate in the chart through `y` is `v`
(`IsQuotientCoveringMap.localTriv_associatedMk_self`). Two pairs represent the same point exactly
when they lie in one orbit of `g • (y, v) = (g • y, ρ g v)`
(`IsQuotientCoveringMap.associatedMk_eq_associatedMk_iff`), and this map is an open quotient map
(`IsQuotientCoveringMap.isOpenQuotientMap_associatedMk`), so the total space is the quotient of
`E × F` by that action. -/
noncomputable def associatedMk (q : E × F) : (hp.associatedCore ρ).TotalSpace :=
  hp.automorphyMk (AutomorphyFactor.ofMonoidHom ρ) (AutomorphyFactor.continuous_ofMonoidHom ρ) q

/-- The point represented by `(y, v)` lies over `p y`. -/
@[simp]
theorem associatedMk_proj (q : E × F) : (hp.associatedMk ρ q).proj = p q.1 :=
  hp.automorphyMk_proj (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) q

/-- The point represented by `(y, v)` is the point with coordinates `(p y, v)` in the chart
through `y`. -/
theorem associatedMk_eq_localTriv_symm (y : E) (v : F) :
    hp.associatedMk ρ (y, v) =
      ((hp.associatedCore ρ).localTriv y).toOpenPartialHomeomorph.symm (p y, v) :=
  hp.automorphyMk_eq_localTriv_symm (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) y v

/-- In the chart through `e`, the point represented by `(y, v)` has coordinate
`coordChange y e (p y) v`. -/
theorem localTriv_associatedMk {e y : E} (he : p y ∈ (hp.associatedCore ρ).baseSet e) (v : F) :
    (hp.associatedCore ρ).localTriv e (hp.associatedMk ρ (y, v)) =
      (p y, (hp.associatedCore ρ).coordChange y e (p y) v) :=
  hp.localTriv_automorphyMk (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) he v

/-- In the chart through `y`, the point represented by `(y, v)` has coordinate `v`. -/
theorem localTriv_associatedMk_self (y : E) (v : F) :
    (hp.associatedCore ρ).localTriv y (hp.associatedMk ρ (y, v)) = (p y, v) :=
  hp.localTriv_automorphyMk_self (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) y v

/-- Near `e`, along the local section of `p` through `e`, the chart through `e` reads the point
represented by `(y, v)` as `(p y, v)`. -/
theorem localTriv_associatedMk_of_mem_target {e y : E}
    (hy : y ∈ (hp.isLocalHomeomorph.localInverseAt e).target) (v : F) :
    (hp.associatedCore ρ).localTriv e (hp.associatedMk ρ (y, v)) = (p y, v) :=
  hp.localTriv_automorphyMk_of_mem_target (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) hy v

/-- Two pairs with the same first component represent the same point only if they are equal. -/
@[simp]
theorem associatedMk_right_inj {y : E} {v v' : F} :
    hp.associatedMk ρ (y, v) = hp.associatedMk ρ (y, v') ↔ v = v' :=
  hp.automorphyMk_right_inj (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ)

/-- The pairs `(y, v)` and `g • (y, v) = (g • y, ρ g v)` represent the same point. -/
@[simp]
theorem associatedMk_smul (g : G) (y : E) (v : F) :
    hp.associatedMk ρ (g • y, (ρ g : F →L[𝕜] F) v) = hp.associatedMk ρ (y, v) := by
  simpa only [AutomorphyFactor.ofMonoidHom_apply] using!
    hp.automorphyMk_smul (AutomorphyFactor.ofMonoidHom ρ)
      (AutomorphyFactor.continuous_ofMonoidHom ρ) g y v

/-- **The fibres of `E × F → E ×_G F` are the orbits** of `g • (y, v) = (g • y, ρ g v)`. -/
theorem associatedMk_eq_associatedMk_iff {y y' : E} {v v' : F} :
    hp.associatedMk ρ (y, v) = hp.associatedMk ρ (y', v') ↔
      ∃ g : G, g • y = y' ∧ (ρ g : F →L[𝕜] F) v = v' := by
  simpa only [AutomorphyFactor.ofMonoidHom_apply] using!
    hp.automorphyMk_eq_automorphyMk_iff (AutomorphyFactor.ofMonoidHom ρ)
      (AutomorphyFactor.continuous_ofMonoidHom ρ)

/-- Every point of the associated bundle is represented by a pair in `E × F`. -/
theorem associatedMk_surjective : Function.Surjective (hp.associatedMk ρ) :=
  hp.automorphyMk_surjective (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ)

/-- The pair `(y, f y)`, for the equivariant function `f` attached to a section `σ`, represents
the value of `σ` at `p y`. -/
theorem associatedMk_associatedSectionEquiv (σ : ∀ x, (hp.associatedCore ρ).Fiber x) (y : E) :
    hp.associatedMk ρ (y, (hp.associatedSectionEquiv ρ σ : E → F) y) = ⟨p y, σ (p y)⟩ := by
  rw [hp.associatedSectionEquiv_coe ρ σ]
  exact hp.automorphyMk_automorphySectionEquiv (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) σ y

/-- **The map `E × F → E ×_G F` is a local homeomorphism.** Near `(e, v)`, it is the inverse of
the chart through `e` composed with `p × id`, restricted to the image of the local section of `p`
through `e`. -/
theorem isLocalHomeomorph_associatedMk : IsLocalHomeomorph (hp.associatedMk ρ) :=
  hp.isLocalHomeomorph_automorphyMk (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ)

/-- **The total space of `E ×_G F` is the quotient of `E × F`** by `g • (y, v) = (g • y, ρ g v)`:
the map `E × F → E ×_G F` is an open quotient map, whose fibres are the orbits by
`IsQuotientCoveringMap.associatedMk_eq_associatedMk_iff`. -/
theorem isOpenQuotientMap_associatedMk : IsOpenQuotientMap (hp.associatedMk ρ) :=
  hp.isOpenQuotientMap_automorphyMk (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ)

omit [TopologicalSpace E] in
variable (E) in
/-- The relation on `E × F` identifying `(y, v)` with `(g • y, ρ g v)` for every `g : G`. For a
quotient covering `p : E → X`, its quotient is the total space of the associated bundle
(`IsQuotientCoveringMap.associatedQuotientHomeomorph`). -/
def _root_.TauCeti.associatedOrbitRel : Setoid (E × F) :=
  TauCeti.automorphyOrbitRel E (AutomorphyFactor.ofMonoidHom ρ)

omit [TopologicalSpace E] in
/-- Two pairs are related by `TauCeti.associatedOrbitRel` when they differ by the action of an
element of `G`. -/
theorem _root_.TauCeti.associatedOrbitRel_iff {q q' : E × F} :
    TauCeti.associatedOrbitRel E ρ q q' ↔
      ∃ g : G, g • q.1 = q'.1 ∧ (ρ g : F →L[𝕜] F) q.2 = q'.2 := by
  simpa only [AutomorphyFactor.ofMonoidHom_apply] using!
    TauCeti.automorphyOrbitRel_iff (AutomorphyFactor.ofMonoidHom ρ)

/-- The orbit relation is the kernel of `E × F → E ×_G F`. -/
theorem associatedOrbitRel_eq_ker :
    TauCeti.associatedOrbitRel E ρ = Setoid.ker (hp.associatedMk ρ) :=
  hp.automorphyOrbitRel_eq_ker (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ)

/-- The total space of the associated bundle is homeomorphic to the quotient of `E × F` by the
orbit relation `(y, v) ∼ (g • y, ρ g v)`; the homeomorphism sends the class of `(y, v)` to the
point it represents (`IsQuotientCoveringMap.associatedQuotientHomeomorph_mk`). -/
noncomputable def associatedQuotientHomeomorph :
    Quotient (TauCeti.associatedOrbitRel E ρ) ≃ₜ (hp.associatedCore ρ).TotalSpace :=
  hp.automorphyQuotientHomeomorph (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ)

/-- The homeomorphism `associatedQuotientHomeomorph` sends the class of `(y, v)` to the point it
represents. -/
@[simp]
theorem associatedQuotientHomeomorph_mk (q : E × F) :
    hp.associatedQuotientHomeomorph ρ (Quotient.mk _ q) = hp.associatedMk ρ q :=
  hp.automorphyQuotientHomeomorph_mk (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) q

end AssociatedCore

/-! ### Point-indexed finite-rank cores of representations and tensor multiplicativity -/

section CharacterFiniteRank

open CategoryTheory MonoidalCategory TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The point-indexed finite-rank vector-bundle core over `X` associated with a representation
`ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ` of the deck group. Its chart at `x : X` is the chart
of `hp.associatedCore ρ` through `Function.surjInv hp.surjective x`. -/
-- Exposed so the rank `r` and coordinate model fibre `Fin r → 𝕜` reduce definitionally in
-- dependent fibre statements.
@[expose]
noncomputable def associatedFiniteRankCore {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) : FiniteRankBundleCore 𝕜 X :=
  hp.automorphyFiniteRankCore (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ)

@[simp] theorem rank_associatedFiniteRankCore {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) :
    (hp.associatedFiniteRankCore ρ).rank = r := (rfl)

theorem associatedFiniteRankCore_baseSet {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) (x : X) :
    (hp.associatedFiniteRankCore ρ).core.baseSet x =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source :=
  hp.automorphyFiniteRankCore_baseSet (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) x

@[simp] theorem associatedFiniteRankCore_localTriv_baseSet {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) (x : X) :
    ((hp.associatedFiniteRankCore ρ).core.localTriv x).baseSet =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source :=
  hp.automorphyFiniteRankCore_localTriv_baseSet (AutomorphyFactor.ofMonoidHom ρ)
    (AutomorphyFactor.continuous_ofMonoidHom ρ) x

@[simp] theorem associatedFiniteRankCore_coordChange {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) (i j x : X) :
    (hp.associatedFiniteRankCore ρ).core.coordChange i j x =
      (ρ (hp.deckChange (Function.surjInv hp.surjective i)
        (Function.surjInv hp.surjective j) x) : (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜)) := by
  simpa only [AutomorphyFactor.ofMonoidHom_apply] using!
    hp.automorphyFiniteRankCore_coordChange (AutomorphyFactor.ofMonoidHom ρ)
      (AutomorphyFactor.continuous_ofMonoidHom ρ) i j x

/-- The transition functions of `hp.associatedFiniteRankCore ρ` are locally constant on chart
overlaps. -/
theorem eventually_associatedFiniteRankCore_coordChange_eq {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) {i j x : X}
    (hx : x ∈ (hp.associatedFiniteRankCore ρ).core.baseSet i ∩
      (hp.associatedFiniteRankCore ρ).core.baseSet j) :
    ∀ᶠ x' in 𝓝 x, (hp.associatedFiniteRankCore ρ).core.coordChange i j x' =
      (hp.associatedFiniteRankCore ρ).core.coordChange i j x := by
  rw [associatedFiniteRankCore_baseSet, associatedFiniteRankCore_baseSet] at hx
  filter_upwards [hp.eventually_deckChange_eq hx] with x' hx'
  rw [associatedFiniteRankCore_coordChange, associatedFiniteRankCore_coordChange, hx']

/-- The point-indexed rank-one vector-bundle core over `X` associated with a character
`χ : G →* 𝕜ˣ` of the deck group. Its chart at `x : X` is the chart of `hp.characterCore χ`
through `Function.surjInv hp.surjective x`, with model fibre `Fin 1 → 𝕜`. -/
-- Exposed so the rank `1` and coordinate model fibre `Fin 1 → 𝕜` reduce definitionally in
-- dependent fibre statements.
@[expose]
noncomputable def characterFiniteRankCore (χ : G →* 𝕜ˣ) : FiniteRankBundleCore 𝕜 X :=
  hp.associatedFiniteRankCore
    ((Units.map (algebraMap 𝕜 ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜))).toMonoidHom).comp χ)

/-- The point-indexed core of a character is the point-indexed associated core for scalar
multiplication on `Fin 1 → 𝕜`. -/
theorem characterFiniteRankCore_def (χ : G →* 𝕜ˣ) :
    hp.characterFiniteRankCore χ =
      hp.associatedFiniteRankCore
        ((Units.map (algebraMap 𝕜 ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜))).toMonoidHom).comp χ) :=
  (rfl)

@[simp] theorem rank_characterFiniteRankCore (χ : G →* 𝕜ˣ) :
    (hp.characterFiniteRankCore χ).rank = 1 := (rfl)

theorem characterFiniteRankCore_baseSet (χ : G →* 𝕜ˣ) (x : X) :
    (hp.characterFiniteRankCore χ).core.baseSet x =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source := by
  rw [characterFiniteRankCore_def, associatedFiniteRankCore_baseSet]

@[simp] theorem characterFiniteRankCore_localTriv_baseSet (χ : G →* 𝕜ˣ) (x : X) :
    ((hp.characterFiniteRankCore χ).core.localTriv x).baseSet =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source := by
  rw [characterFiniteRankCore_def, associatedFiniteRankCore_localTriv_baseSet]

@[simp] theorem characterFiniteRankCore_coordChange (χ : G →* 𝕜ˣ) (i j x : X) :
    (hp.characterFiniteRankCore χ).core.coordChange i j x =
      (χ (hp.deckChange (Function.surjInv hp.surjective i)
        (Function.surjInv hp.surjective j) x) : 𝕜) •
        ContinuousLinearMap.id 𝕜 (Fin (hp.characterFiniteRankCore χ).rank → 𝕜) := by
  rw [characterFiniteRankCore_def, associatedFiniteRankCore_coordChange]
  simp only [MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
  rfl

/-- The transition functions of `hp.characterFiniteRankCore χ` are locally constant on chart
overlaps. -/
theorem eventually_characterFiniteRankCore_coordChange_eq (χ : G →* 𝕜ˣ) {i j x : X}
    (hx : x ∈ (hp.characterFiniteRankCore χ).core.baseSet i ∩
      (hp.characterFiniteRankCore χ).core.baseSet j) :
    ∀ᶠ x' in 𝓝 x, (hp.characterFiniteRankCore χ).core.coordChange i j x' =
      (hp.characterFiniteRankCore χ).core.coordChange i j x :=
  hp.eventually_associatedFiniteRankCore_coordChange_eq _ hx

/-- In preferred charts at `b : X`, evaluating a fibre vector of `hp.characterFiniteRankCore χ` at
its unique coordinate gives the fibre coordinate in `hp.characterCore χ`. -/
theorem trivializationAt_characterCore_snd (χ : G →* 𝕜ˣ) (b : X)
    (p₀ : (hp.characterFiniteRankCore χ).core.TotalSpace) :
    (trivializationAt 𝕜 (hp.characterCore χ).Fiber b
      ⟨p₀.proj, (p₀.snd : Fin (hp.characterFiniteRankCore χ).rank → 𝕜) ⟨0, by simp⟩⟩).2 =
      (trivializationAt (Fin (hp.characterFiniteRankCore χ).rank → 𝕜)
        (hp.characterFiniteRankCore χ).core.Fiber b p₀).2 ⟨0, by simp⟩ := by
  rw [(hp.characterCore χ).trivializationAt, ← (hp.characterCore χ).localTrivAt_def,
    (hp.characterFiniteRankCore χ).trivializationAt_core, VectorBundleCore.localTriv_apply,
    VectorBundleCore.localTriv_apply, (hp.characterFiniteRankCore χ).indexAt_eq,
    characterCore_coordChange_apply, characterFiniteRankCore_coordChange, characterCore_def,
    associatedCore_indexAt, associatedCore_indexAt]
  -- Reconcile `Fiber p₀.1` with the model fibre `Fin 1 → 𝕜` under scalar multiplication.
  rfl

/-- In preferred charts at `b : X`, the constant coordinate vector of `q.2` in
`hp.characterFiniteRankCore χ` agrees in every coordinate with `q` in `hp.characterCore χ`. -/
theorem trivializationAt_characterFiniteRankCore_snd (χ : G →* 𝕜ˣ) (b : X)
    (q : (hp.characterCore χ).TotalSpace) (k : Fin (hp.characterFiniteRankCore χ).rank) :
    (trivializationAt (Fin (hp.characterFiniteRankCore χ).rank → 𝕜)
      (hp.characterFiniteRankCore χ).core.Fiber b
        ⟨q.proj, (fun _ ↦ (q.snd : 𝕜) : Fin (hp.characterFiniteRankCore χ).rank → 𝕜)⟩).2 k =
      (trivializationAt 𝕜 (hp.characterCore χ).Fiber b q).2 := by
  rcases q with ⟨x, c⟩
  obtain rfl : k = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
  exact (hp.trivializationAt_characterCore_snd χ b ⟨x, fun _ ↦ (c : 𝕜)⟩).symm

/-- Total-space homeomorphism identifying `hp.characterFiniteRankCore χ` with
`hp.characterCore χ` over `X` by evaluating `Fin 1 → 𝕜` at its unique coordinate. -/
noncomputable def characterFiniteRankCoreHomeomorph (χ : G →* 𝕜ˣ) :
    (hp.characterFiniteRankCore χ).core.TotalSpace ≃ₜ (hp.characterCore χ).TotalSpace where
  toFun p₀ := ⟨p₀.proj, (p₀.snd : Fin (hp.characterFiniteRankCore χ).rank → 𝕜) ⟨0, by simp⟩⟩
  invFun q := ⟨q.proj, (fun _ ↦ (q.snd : 𝕜) : Fin (hp.characterFiniteRankCore χ).rank → 𝕜)⟩
  left_inv p₀ := by
    rcases p₀ with ⟨x, v⟩
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    exact funext fun k ↦ by
      obtain rfl : k = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  continuous_toFun := continuous_iff_continuousAt.2 fun p₀ ↦ by
    let k₀ : Fin (hp.characterFiniteRankCore χ).rank := ⟨0, by simp⟩
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(FiberBundle.continuous_proj _ _).continuousAt,
      ((continuous_apply k₀).continuousAt.comp
        (((FiberBundle.continuousAt_totalSpace _ id).1 continuousAt_id).2)).congr
        (Eventually.of_forall fun z ↦ (hp.trivializationAt_characterCore_snd χ p₀.proj z).symm)⟩
  continuous_invFun := continuous_iff_continuousAt.2 fun q ↦ by
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(FiberBundle.continuous_proj _ _).continuousAt, continuousAt_pi.2 fun k ↦
      (((FiberBundle.continuousAt_totalSpace _ id).1 continuousAt_id).2).congr
        (Eventually.of_forall fun z ↦
          (hp.trivializationAt_characterFiniteRankCore_snd χ q.proj z k).symm)⟩

@[simp] theorem characterFiniteRankCoreHomeomorph_apply (χ : G →* 𝕜ˣ)
    (p₀ : (hp.characterFiniteRankCore χ).core.TotalSpace) :
    hp.characterFiniteRankCoreHomeomorph χ p₀ =
      ⟨p₀.proj, (p₀.snd : Fin (hp.characterFiniteRankCore χ).rank → 𝕜) ⟨0, by simp⟩⟩ := (rfl)

@[simp] theorem characterFiniteRankCoreHomeomorph_symm_apply (χ : G →* 𝕜ˣ)
    (q : (hp.characterCore χ).TotalSpace) :
    (hp.characterFiniteRankCoreHomeomorph χ).symm q =
      ⟨q.proj, (fun _ ↦ (q.snd : 𝕜) : Fin (hp.characterFiniteRankCore χ).rank → 𝕜)⟩ := (rfl)

/-- Equality of characters induces a canonical isomorphism between their point-indexed cores. -/
noncomputable def characterFiniteRankCoreCongr {χ ψ : G →* 𝕜ˣ} (h : χ = ψ) :
    hp.characterFiniteRankCore χ ≅ hp.characterFiniteRankCore ψ :=
  eqToIso (congrArg hp.characterFiniteRankCore h)

theorem characterFiniteRankCoreCongr_def {χ ψ : G →* 𝕜ˣ} (h : χ = ψ) :
    hp.characterFiniteRankCoreCongr h = eqToIso (congrArg hp.characterFiniteRankCore h) := (rfl)

@[simp] theorem characterFiniteRankCoreCongr_refl (χ : G →* 𝕜ˣ) :
    hp.characterFiniteRankCoreCongr (rfl : χ = χ) = Iso.refl _ := (rfl)

/-- The point-indexed core of the trivial character `1 : G →* 𝕜ˣ` is canonically isomorphic in
`FiniteRankBundleCore 𝕜 X` to the monoidal unit. -/
noncomputable def characterFiniteRankCoreOneIso :
    hp.characterFiniteRankCore (1 : G →* 𝕜ˣ) ≅ 𝟙_ (FiniteRankBundleCore 𝕜 X) :=
  FiniteRankBundleCore.isoTrivialOfCoordChangeEqId (hp.characterFiniteRankCore 1)
    (ContinuousLinearEquiv.refl 𝕜 (Fin 1 → 𝕜)) fun i j x _ _ ↦ by
      rw [characterFiniteRankCore_coordChange, MonoidHom.one_apply, Units.val_one, one_smul]

@[simp] theorem fiberMap_characterFiniteRankCoreOneIso_hom (x : X) :
    hp.characterFiniteRankCoreOneIso.hom.fiberMap x =
      ContinuousLinearMap.id 𝕜 (Fin (hp.characterFiniteRankCore (1 : G →* 𝕜ˣ)).rank → 𝕜) :=
  FiniteRankBundleCore.fiberMap_isoTrivialOfCoordChangeEqId_hom _ _ _ x

@[simp] theorem fiberMap_characterFiniteRankCoreOneIso_inv (x : X) :
    hp.characterFiniteRankCoreOneIso.inv.fiberMap x =
      ContinuousLinearMap.id 𝕜 (Fin (𝟙_ (FiniteRankBundleCore 𝕜 X)).rank → 𝕜) :=
  FiniteRankBundleCore.fiberMap_isoTrivialOfCoordChangeEqId_inv _ _ _ x

/-- Coordinate identification between the tensor-product fibre of `L_χ ⊗ L_ψ` and that of
`L_{χ * ψ}`. -/
noncomputable abbrev characterMulFiberEquiv (χ ψ : G →* 𝕜ˣ) :
    (Fin ((hp.characterFiniteRankCore χ).rank * (hp.characterFiniteRankCore ψ).rank) → 𝕜) ≃L[𝕜]
      (Fin (hp.characterFiniteRankCore (χ * ψ)).rank → 𝕜) :=
  ContinuousLinearEquiv.piCongrLeft 𝕜
    (fun _ : Fin (hp.characterFiniteRankCore (χ * ψ)).rank ↦ 𝕜) (finCongr rfl)

/-- Coordinate reindexing intertwines the Kronecker product of transitions of `L_χ` and `L_ψ`
with the transitions of `L_{χ * ψ}`. -/
theorem characterFiniteRankCore_mul_intertwine (χ ψ : G →* 𝕜ˣ) (i j x : X) :
    (hp.characterMulFiberEquiv χ ψ).toContinuousLinearMap.comp
      (((hp.characterFiniteRankCore χ).core.coordChange i j x).kronecker
        ((hp.characterFiniteRankCore ψ).core.coordChange i j x)) =
    ((hp.characterFiniteRankCore (χ * ψ)).core.coordChange i j x).comp
      (hp.characterMulFiberEquiv χ ψ).toContinuousLinearMap := by
  have hχ := hp.characterFiniteRankCore_coordChange χ i j x
  have hψ := hp.characterFiniteRankCore_coordChange ψ i j x
  have hχψ := hp.characterFiniteRankCore_coordChange (χ * ψ) i j x
  rw [MonoidHom.mul_apply, Units.val_mul] at hχψ
  rw [hχ, hψ, hχψ, ContinuousLinearMap.smul_kronecker, ContinuousLinearMap.kronecker_smul,
    smul_smul, ContinuousLinearMap.id_kronecker_id, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

private theorem characterMul_baseSet (χ ψ : G →* 𝕜ˣ) (x : X) :
    (hp.characterFiniteRankCore χ ⊗ hp.characterFiniteRankCore ψ).core.baseSet x ⊆
      (hp.characterFiniteRankCore (χ * ψ)).core.baseSet x := by
  rw [VectorBundleCore.baseSet_at, FiniteRankBundleCore.localTriv_baseSet_tensorObj]
  simp only [characterFiniteRankCore_baseSet, Set.inter_self, Set.Subset.rfl]

/-- **Tensor multiplicativity of character line bundles.** For characters `χ, ψ : G →* 𝕜ˣ` of the
deck group, `L_χ ⊗ L_ψ` is canonically isomorphic in `FiniteRankBundleCore 𝕜 X` to `L_{χ * ψ}`. -/
noncomputable def characterFiniteRankCoreMulIso (χ ψ : G →* 𝕜ˣ) :
    hp.characterFiniteRankCore χ ⊗ hp.characterFiniteRankCore ψ ≅
      hp.characterFiniteRankCore (χ * ψ) :=
  FiniteRankBundleCore.constIso (hp.characterMul_baseSet χ ψ)
    (hp.characterMulFiberEquiv χ ψ)
    fun i j x _ _ ↦ hp.characterFiniteRankCore_mul_intertwine χ ψ i j x

@[simp] theorem fiberMap_characterFiniteRankCoreMulIso_hom (χ ψ : G →* 𝕜ˣ) (x : X) :
    (hp.characterFiniteRankCoreMulIso χ ψ).hom.fiberMap x =
      (hp.characterMulFiberEquiv χ ψ).toContinuousLinearMap := by
  exact FiniteRankBundleCore.fiberMap_constIso_hom (hp.characterMul_baseSet χ ψ)
    (hp.characterMulFiberEquiv χ ψ) (fun i j z _ _ ↦
      hp.characterFiniteRankCore_mul_intertwine χ ψ i j z) x

@[simp] theorem fiberMap_characterFiniteRankCoreMulIso_inv (χ ψ : G →* 𝕜ˣ) (x : X) :
    (hp.characterFiniteRankCoreMulIso χ ψ).inv.fiberMap x =
      (hp.characterMulFiberEquiv χ ψ).symm.toContinuousLinearMap := by
  exact FiniteRankBundleCore.fiberMap_constIso_inv (hp.characterMul_baseSet χ ψ)
    (hp.characterMulFiberEquiv χ ψ) (fun i j z _ _ ↦
      hp.characterFiniteRankCore_mul_intertwine χ ψ i j z) x

/-- **Tensor powers of a character line bundle.** For every `m : ℕ`, the `m`-th tensor power of
`hp.characterFiniteRankCore χ` is canonically isomorphic to `hp.characterFiniteRankCore (χ ^ m)`. -/
noncomputable def characterFiniteRankCoreTensorPowerIso (χ : G →* 𝕜ˣ) :
    ∀ m : ℕ, tensorPow (hp.characterFiniteRankCore χ) m ≅
      hp.characterFiniteRankCore (χ ^ m)
  | 0 => hp.characterFiniteRankCoreOneIso.symm ≪≫
      hp.characterFiniteRankCoreCongr (pow_zero χ).symm
  | m + 1 => (Iso.refl (hp.characterFiniteRankCore χ) ⊗ᵢ
        characterFiniteRankCoreTensorPowerIso χ m) ≪≫
      hp.characterFiniteRankCoreMulIso χ (χ ^ m) ≪≫
      hp.characterFiniteRankCoreCongr (pow_succ' χ m).symm

@[simp] theorem characterFiniteRankCoreTensorPowerIso_zero (χ : G →* 𝕜ˣ) :
    hp.characterFiniteRankCoreTensorPowerIso χ 0 =
      hp.characterFiniteRankCoreOneIso.symm ≪≫
        hp.characterFiniteRankCoreCongr (pow_zero χ).symm := (rfl)

theorem characterFiniteRankCoreTensorPowerIso_succ (χ : G →* 𝕜ˣ) (m : ℕ) :
    hp.characterFiniteRankCoreTensorPowerIso χ (m + 1) =
      (Iso.refl (hp.characterFiniteRankCore χ) ⊗ᵢ
        hp.characterFiniteRankCoreTensorPowerIso χ m) ≪≫
        hp.characterFiniteRankCoreMulIso χ (χ ^ m) ≪≫
        hp.characterFiniteRankCoreCongr (pow_succ' χ m).symm := (rfl)

end CharacterFiniteRank

end IsQuotientCoveringMap
