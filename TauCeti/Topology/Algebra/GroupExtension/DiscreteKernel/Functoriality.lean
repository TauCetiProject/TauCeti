/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupExtension.DiscreteKernel

/-!
# Pushout and pullback of extensions of topological groups with discrete kernel

For a nonarchimedean group `G` acting continuously on a discrete module `M`, the class map
`TauCeti.TopologicalGroupExtension.contCohomologyClass` identifies extensions of topological groups
of `G` by `M`, up to continuous equivalence, with the explicit continuous cohomology `H²(G, M)`.
This file proves that the identification is natural in both variables.

* **Pushout along the kernel.** An equivariant homomorphism `f : M → N` to a second discrete
  module pushes an extension `X` of `G` by `M` out to an extension `X.map f` of `G` by `N`, whose
  class is the image of the class of `X` under the coefficient map of `f`. The pushout receives a
  continuous homomorphism from `X.E` that covers the identity of `G` and restricts to `f` on the
  kernels, and an extension `Y` of `G` by `N` receives such a homomorphism exactly when it has the
  class of the pushout.
* **Pullback along the quotient.** A continuous homomorphism `φ : H → G` from a second
  nonarchimedean group, compatible with the actions on `M`, pulls `X` back to an extension
  `X.comap φ hφ` of `H` by `M`, whose class is the image of the class of `X` under the
  restriction map of `φ`. The pullback has a continuous homomorphism to `X.E` that covers `φ` and
  is the identity on the kernels, and an extension `Y` of `H` by `M` has such a homomorphism
  exactly when it has the class of the pullback. In particular `φ` lifts to a continuous
  homomorphism `H → X.E` exactly when the class of `X` restricts to zero along `φ`.

Both constructions are twisted products: the pushout is built from the pushforward along `f`, and
the pullback from the pullback along `φ`, of the factor set of the chosen continuous normalized
section of `X`. Being twisted products, they live in the universe that
`TauCeti.TopologicalGroupExtension` prescribes even when `H` and `G` live in different universes,
where the fibre product `H ×_G X.E` would not.

## Main definitions

* `TauCeti.TopologicalGroupExtension.map`: the pushout of an extension along an equivariant
  homomorphism of discrete coefficient modules.
* `TauCeti.TopologicalGroupExtension.mapHom`: the canonical continuous homomorphism from an
  extension to its pushout.
* `TauCeti.TopologicalGroupExtension.comap`: the pullback of an extension along a continuous
  homomorphism of nonarchimedean groups.
* `TauCeti.TopologicalGroupExtension.comapHom`: the canonical continuous homomorphism from the
  pullback to the extension.

## Main results

* `TauCeti.TopologicalGroupExtension.contCohomologyClass_map`: **the class of the pushout is the
  coefficient image of the class.**
* `TauCeti.TopologicalGroupExtension.exists_continuous_monoidHom_iff_contCohomologyClass_map_eq`:
  a coefficient map extends to a continuous homomorphism of extensions over the identity of `G`
  exactly when it carries the one class to the other.
* `TauCeti.TopologicalGroupExtension.contCohomologyClass_comap`: **the class of the pullback is the
  restriction of the class.**
* `TauCeti.TopologicalGroupExtension.exists_continuous_monoidHom_iff_contCohomologyClass_comap_eq`:
  an extension of `H` has a continuous homomorphism to `X.E` over `φ` that is the identity on the
  kernels exactly when its class is the restriction of the class of `X`.
* `TauCeti.TopologicalGroupExtension.exists_continuous_lift_iff_explicitMap2_eq_zero`:
  **`φ` lifts to a continuous homomorphism `H → X.E` exactly when the class of `X` restricts to
  zero along `φ`.**

## References

* C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publ. Math. IHÉS 35 (1968),
  §10, where the comparison of topological extensions with discrete kernel and continuous
  cohomology is used together with its naturality in the kernel and the quotient.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §2 and §5
  Exercise 4, for the functoriality of the correspondence between extensions and `2`-cocycles.
-/

public section

namespace TauCeti

open ContCohomology

universe u u' v w

namespace TopologicalGroupExtension

variable {G : Type u} {M : Type v} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [CommGroup M] [TopologicalSpace M] [DiscreteTopology M] [MulDistribMulAction G M]
  (X : TopologicalGroupExtension G M)

/-- The continuous normalized section chosen for `X` has a continuous factor set. -/
private theorem continuous_factorSet_continuousSection :
    Continuous ⇑(GroupExtension.factorSet X.continuousSection X.continuousSection_one
      X.inducesAction) :=
  GroupExtension.continuous_factorSet X.isEmbedding_inl X.continuous_continuousSection
    X.continuousSection_one X.inducesAction

/-! ### Pushout along the kernel -/

section Map

variable {N : Type w} [CommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [MulDistribMulAction G N] [ContinuousSMul G N] (f : M →*[G] N)

/-- **The pushout of an extension along an equivariant homomorphism `f : M → N` of discrete
coefficient modules**: the twisted product of the pushforward along `f` of the factor set of the
chosen continuous normalized section `TauCeti.TopologicalGroupExtension.continuousSection` of `X`.
Its class is the image of the class of `X` under the coefficient map of `f`
(`TauCeti.TopologicalGroupExtension.contCohomologyClass_map`), which determines it up to
continuous equivalence, and `X` maps to it by the continuous homomorphism
`TauCeti.TopologicalGroupExtension.mapHom` over the identity of `G`. -/
noncomputable def map : TopologicalGroupExtension G N :=
  ofFactorSet
    ((GroupExtension.factorSet X.continuousSection X.continuousSection_one X.inducesAction).map f)
    (FactorSet.continuous_map _ f continuous_of_discreteTopology
      X.continuous_factorSet_continuousSection)

/-- **The canonical homomorphism from an extension to its pushout**, `X.E → (X.map f).E`: identify
`X.E` with the twisted product of the factor set of its chosen section, by the inverse of
`TauCeti.GroupExtension.factorSetToGroupExtensionEquiv`, and apply `f` to the `M`-coordinate
(`TauCeti.FactorSet.mapExtension`). It is continuous
(`TauCeti.TopologicalGroupExtension.continuous_mapHom`), covers the identity of `G`
(`TauCeti.TopologicalGroupExtension.rightHom_mapHom`) and restricts to `f` on the kernels
(`TauCeti.TopologicalGroupExtension.mapHom_inl`). -/
noncomputable def mapHom : X.E →* (X.map f).E :=
  ((GroupExtension.factorSet X.continuousSection X.continuousSection_one
      X.inducesAction).mapExtension f).comp
    (GroupExtension.factorSetToGroupExtensionEquiv X.continuousSection X.continuousSection_one
      X.inducesAction).symm.toMulEquiv.toMonoidHom

-- The bodies of `map` and `mapHom` are visible only inside this module, so the two unfolding
-- lemmas that the properties of `mapHom` rewrite with are private to it.

private theorem map_toGroupExtension :
    (X.map f).toGroupExtension =
      ((GroupExtension.factorSet X.continuousSection X.continuousSection_one
        X.inducesAction).map f).groupExtension :=
  (rfl)

private theorem mapHom_apply (x : X.E) :
    X.mapHom f x = (GroupExtension.factorSet X.continuousSection X.continuousSection_one
      X.inducesAction).mapExtension f
        ((GroupExtension.factorSetToGroupExtensionEquiv X.continuousSection
          X.continuousSection_one X.inducesAction).symm x) :=
  (rfl)

theorem continuous_mapHom : Continuous (X.mapHom f) :=
  (FactorSet.continuous_mapExtension _ f continuous_of_discreteTopology).comp
    (GroupExtension.continuous_factorSetToGroupExtensionEquiv_symm X.isEmbedding_inl
      X.continuous_rightHom X.continuous_continuousSection X.continuousSection_one
      X.inducesAction)

/-- The canonical homomorphism to the pushout restricts to `f` on the kernels. -/
@[simp]
theorem mapHom_inl (m : M) :
    X.mapHom f (X.toGroupExtension.inl m) = (X.map f).toGroupExtension.inl (f m) := by
  rw [mapHom_apply, GroupExtension.Equiv.map_inl, map_toGroupExtension,
    FactorSet.groupExtension_inl, FactorSet.groupExtension_inl]
  exact DFunLike.congr_fun (FactorSet.mapExtension_comp_inl _ f) m

/-- The canonical homomorphism to the pushout covers the identity of `G`. -/
@[simp]
theorem rightHom_mapHom (x : X.E) :
    (X.map f).toGroupExtension.rightHom (X.mapHom f x) = X.toGroupExtension.rightHom x := by
  rw [mapHom_apply, map_toGroupExtension, ← GroupExtension.Equiv.rightHom_map
    (GroupExtension.factorSetToGroupExtensionEquiv X.continuousSection X.continuousSection_one
      X.inducesAction).symm x, FactorSet.groupExtension_rightHom, FactorSet.groupExtension_rightHom]
  exact DFunLike.congr_fun (FactorSet.rightHom_comp_mapExtension _ f) _

theorem mapHom_comp_inl :
    (X.mapHom f).comp X.toGroupExtension.inl = (X.map f).toGroupExtension.inl.comp f.toMonoidHom :=
  MonoidHom.ext fun m => X.mapHom_inl f m

theorem rightHom_comp_mapHom :
    (X.map f).toGroupExtension.rightHom.comp (X.mapHom f) = X.toGroupExtension.rightHom :=
  MonoidHom.ext fun x => X.rightHom_mapHom f x

/-- **Lifting a coefficient map along the class.** Let `X` be an extension of topological groups
of `G` by `M` and `Y` one by `N`. The equivariant `f : M → N` is the restriction to the kernels of
a continuous homomorphism `X.E → Y.E` over the identity of `G` exactly when it carries the class
of `X` to the class of `Y`. Such a homomorphism is surjective when `f` is, by
`GroupExtension.surjective_of_comp_inl_eq`. -/
theorem exists_continuous_monoidHom_iff_contCohomologyClass_map_eq
    (Y : TopologicalGroupExtension G N) :
    (∃ ψ : X.E →* Y.E, Continuous ψ ∧
      ψ.comp X.toGroupExtension.inl = Y.toGroupExtension.inl.comp f.toMonoidHom ∧
      Y.toGroupExtension.rightHom.comp ψ = X.toGroupExtension.rightHom) ↔
      (X.map f).contCohomologyClass = Y.contCohomologyClass := by
  constructor
  · -- `ψ` transports the chosen continuous normalized section of `X` to a continuous normalized
    -- section of `Y` whose factor set is the pushforward along `f` of the factor set of `X`
    -- (`GroupExtension.factorSet_monoidHomComp`); both classes are then read off that factor set.
    rintro ⟨ψ, hψ, hinl, hright⟩
    have hσ' : X.continuousSection.monoidHomComp ψ hright 1 = 1 := by
      simp
    have hσ'c : Continuous ⇑(X.continuousSection.monoidHomComp ψ hright) :=
      (hψ.comp X.continuous_continuousSection).congr fun g =>
        (GroupExtension.Section.monoidHomComp_apply X.continuousSection ψ hright g).symm
    rw [map, contCohomologyClass_ofFactorSet, contCohomologyClass_eq Y hσ'c hσ']
    exact (FactorSet.contCohomologyClass_congr (GroupExtension.factorSet_monoidHomComp
      X.continuousSection X.continuousSection_one X.inducesAction Y.inducesAction f ψ hinl
      hright) _).symm
  · -- The pushout has the class of `Y`, so the classification gives a continuous equivalence `e`
    -- of it with `Y`; the homomorphism is `e` composed with the canonical `X.mapHom f`.
    intro h
    obtain ⟨e, he⟩ := (exists_equiv_continuous_iff_contCohomologyClass_eq (X.map f) Y).2 h
    refine ⟨e.toMulEquiv.toMonoidHom.comp (X.mapHom f), he.comp (X.continuous_mapHom f), ?_, ?_⟩
    · ext m
      simp
    · ext x
      simp

variable [ContinuousSMul G M]

/-- **The class of the pushout is the image of the class under the coefficient map**
`TauCeti.ContCohomology.explicitCoeff2` of `f`, read additively. -/
@[simp]
theorem contCohomologyClass_map :
    (X.map f).contCohomologyClass =
      explicitCoeff2 G (Additive M) f.toAdditive
        (f.continuous_toAdditive continuous_of_discreteTopology) X.contCohomologyClass := by
  rw [map, contCohomologyClass_ofFactorSet, FactorSet.contCohomologyClass_map _ f
    continuous_of_discreteTopology, contCohomologyClass_eq X X.continuous_continuousSection
      X.continuousSection_one]

/-- Pushout respects continuous equivalence, so it descends to the quotient by
`TauCeti.TopologicalGroupExtension.continuousEquivSetoid`. -/
theorem continuousEquivSetoid_map (Y : TopologicalGroupExtension G M)
    (h : continuousEquivSetoid G M X Y) : continuousEquivSetoid G N (X.map f) (Y.map f) := by
  rw [continuousEquivSetoid_apply, exists_equiv_continuous_iff_contCohomologyClass_eq,
    contCohomologyClass_map, contCohomologyClass_map,
    (exists_equiv_continuous_iff_contCohomologyClass_eq X Y).1
      ((continuousEquivSetoid_apply X Y).1 h)]

/-- **The classification is natural in the coefficient module**: the bijection
`TauCeti.TopologicalGroupExtension.contCohomologyClassEquiv` commutes with pushout along `f` on
the extensions and with the coefficient map of `f` on `H²`. -/
theorem _root_.MulDistribMulActionHom.topologicalGroupExtensionContCohomologyClassEquiv_map
    (f : M →*[G] N) (q : Quotient (continuousEquivSetoid G M)) :
    contCohomologyClassEquiv G N
        (Quotient.map' (fun X => X.map f) (fun X Y => X.continuousEquivSetoid_map f Y) q) =
      explicitCoeff2 G (Additive M) f.toAdditive
        (f.continuous_toAdditive continuous_of_discreteTopology)
        (contCohomologyClassEquiv G M q) :=
  Quotient.inductionOn q fun X => by
    simpa only [Quotient.map'_mk'', contCohomologyClassEquiv_apply_mk] using
      X.contCohomologyClass_map f

end Map

/-! ### Pullback along the quotient -/

section Comap

variable {H : Type u'} [Group H] [TopologicalSpace H] (φ : H →ₜ* G)

/-- A continuous map `ℓ : H → X.E` over `φ` differs from the chosen section of `X` read along `φ`
by a continuous function to the kernel: `ℓ h = inl (b h) * σ (φ h)`, with `b 1 = 1` when
`ℓ 1 = 1`. -/
private theorem exists_continuous_inl_eq (ℓ : H → X.E) (hℓ : Continuous ℓ) (hℓ1 : ℓ 1 = 1)
    (hright : ∀ h, X.toGroupExtension.rightHom (ℓ h) = φ h) :
    ∃ b : H → M, Continuous b ∧ b 1 = 1 ∧
      ∀ h, X.toGroupExtension.inl (b h) = ℓ h * (X.continuousSection (φ h))⁻¹ := by
  have hmem (h : H) : ℓ h * (X.continuousSection (φ h))⁻¹ ∈ X.toGroupExtension.inl.range := by
    rw [X.toGroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
      hright, X.continuousSection.rightHom_section, mul_inv_cancel]
  choose b hb using hmem
  refine ⟨b, X.isEmbedding_inl.continuous_iff.2 <|
    (hℓ.mul (X.continuous_continuousSection.comp φ.continuous).inv).congr fun h => (hb h).symm,
    X.toGroupExtension.inl_injective ?_, hb⟩
  rw [hb, hℓ1, map_one, X.continuousSection_one, inv_one, mul_one, map_one]

variable [NonarchimedeanGroup H] [MulDistribMulAction H M]

/-- A continuous homomorphism `ψ : Y.E → X.E` over `φ` that is the identity on the kernels carries
some continuous normalized section of `Y` to the chosen section of `X` read along `φ`: correct the
chosen section `τ` of `Y` by the continuous function `b : H → M` with
`ψ (τ h) = inl (b h) * σ (φ h)`. -/
private theorem exists_section_of_continuous_monoidHom (Y : TopologicalGroupExtension H M)
    (ψ : Y.E →* X.E) (hψ : Continuous ψ)
    (hinl : ψ.comp Y.toGroupExtension.inl = X.toGroupExtension.inl)
    (hright : X.toGroupExtension.rightHom.comp ψ = (φ : H →* G).comp Y.toGroupExtension.rightHom) :
    ∃ τ : Y.toGroupExtension.Section, Continuous ⇑τ ∧ τ 1 = 1 ∧
      ∀ h, ψ (τ h) = X.continuousSection (φ h) := by
  set τ := Y.continuousSection
  obtain ⟨b, hbc, hb1, hb⟩ := X.exists_continuous_inl_eq φ (fun h => ψ (τ h))
    (hψ.comp Y.continuous_continuousSection) (by simp [τ]) fun h => by
      simpa [τ] using DFunLike.congr_fun hright (τ h)
  let τ' : Y.toGroupExtension.Section :=
    { toFun h := Y.toGroupExtension.inl (b h)⁻¹ * τ h
      rightInverse_rightHom h := by
        rw [map_mul, GroupExtension.rightHom_inl, one_mul, τ.rightHom_section] }
  refine ⟨τ', (Y.isEmbedding_inl.continuous.comp hbc.inv).mul Y.continuous_continuousSection,
    ?_, fun h => ?_⟩
  · change Y.toGroupExtension.inl (b 1)⁻¹ * τ 1 = 1
    rw [hb1, inv_one, map_one, one_mul, Y.continuousSection_one]
  · change ψ (Y.toGroupExtension.inl (b h)⁻¹ * τ h) = X.continuousSection (φ h)
    rw [map_mul, ← MonoidHom.comp_apply ψ, hinl, map_inv, hb, mul_inv_rev, inv_inv,
      inv_mul_cancel_right]

variable [ContinuousSMul H M] (hφ : ∀ (h : H) (m : M), h • m = φ h • m)

/-- **The pullback of an extension along a continuous homomorphism `φ : H → G`** of
nonarchimedean groups, compatible with the actions on `M`: the twisted product of the pullback
along `φ` of the factor set of the chosen continuous normalized section
`TauCeti.TopologicalGroupExtension.continuousSection` of `X`. Its class is the restriction of the
class of `X` along `φ` (`TauCeti.TopologicalGroupExtension.contCohomologyClass_comap`), which
determines it up to continuous equivalence, and it maps to `X.E` by the continuous homomorphism
`TauCeti.TopologicalGroupExtension.comapHom` over `φ`. -/
noncomputable def comap : TopologicalGroupExtension H M :=
  ofFactorSet
    ((GroupExtension.factorSet X.continuousSection X.continuousSection_one
      X.inducesAction).comap (φ : H →* G) hφ)
    (FactorSet.continuous_comap _ φ hφ X.continuous_factorSet_continuousSection)

/-- **The canonical homomorphism from the pullback to the extension**, `(X.comap φ hφ).E → X.E`:
the homomorphism of twisted products `TauCeti.FactorSet.comapExtension` over `φ`, followed by the
identification `TauCeti.GroupExtension.factorSetToGroupExtensionEquiv` of the twisted product of
the factor set of the chosen section with `X.E`. It is continuous
(`TauCeti.TopologicalGroupExtension.continuous_comapHom`), covers `φ`
(`TauCeti.TopologicalGroupExtension.rightHom_comapHom`) and is the identity on the kernels
(`TauCeti.TopologicalGroupExtension.comapHom_inl`). -/
noncomputable def comapHom : (X.comap φ hφ).E →* X.E :=
  (GroupExtension.factorSetToGroupExtensionEquiv X.continuousSection X.continuousSection_one
      X.inducesAction).toMulEquiv.toMonoidHom.comp
    ((GroupExtension.factorSet X.continuousSection X.continuousSection_one
      X.inducesAction).comapExtension (φ : H →* G) hφ)

-- As for `map` and `mapHom`, the bodies of `comap` and `comapHom` are visible only inside this
-- module, so the two unfolding lemmas used below are private to it.

private theorem comap_toGroupExtension :
    (X.comap φ hφ).toGroupExtension =
      ((GroupExtension.factorSet X.continuousSection X.continuousSection_one
        X.inducesAction).comap (φ : H →* G) hφ).groupExtension :=
  (rfl)

private theorem comapHom_apply (x : (X.comap φ hφ).E) :
    X.comapHom φ hφ x = GroupExtension.factorSetToGroupExtensionEquiv X.continuousSection
      X.continuousSection_one X.inducesAction
        ((GroupExtension.factorSet X.continuousSection X.continuousSection_one
          X.inducesAction).comapExtension (φ : H →* G) hφ x) :=
  (rfl)

theorem continuous_comapHom : Continuous (X.comapHom φ hφ) :=
  (GroupExtension.continuous_factorSetToGroupExtensionEquiv X.isEmbedding_inl.continuous
    X.continuous_continuousSection X.continuousSection_one X.inducesAction).comp
    (FactorSet.continuous_comapExtension _ φ hφ)

/-- The canonical homomorphism from the pullback is the identity on the kernels. -/
@[simp]
theorem comapHom_inl (m : M) :
    X.comapHom φ hφ ((X.comap φ hφ).toGroupExtension.inl m) = X.toGroupExtension.inl m := by
  have h := DFunLike.congr_fun (FactorSet.comapExtension_comp_inl
    (GroupExtension.factorSet X.continuousSection X.continuousSection_one X.inducesAction)
    (φ : H →* G) hφ) m
  rw [MonoidHom.comp_apply] at h
  rw [comapHom_apply, comap_toGroupExtension, FactorSet.groupExtension_inl]
  refine (congrArg (GroupExtension.factorSetToGroupExtensionEquiv X.continuousSection
    X.continuousSection_one X.inducesAction) h).trans ?_
  rw [← FactorSet.groupExtension_inl, GroupExtension.Equiv.map_inl]

/-- The canonical homomorphism from the pullback covers `φ`. -/
@[simp]
theorem rightHom_comapHom (x : (X.comap φ hφ).E) :
    X.toGroupExtension.rightHom (X.comapHom φ hφ x) =
      φ ((X.comap φ hφ).toGroupExtension.rightHom x) := by
  rw [comapHom_apply, GroupExtension.Equiv.rightHom_map, comap_toGroupExtension,
    FactorSet.groupExtension_rightHom, FactorSet.groupExtension_rightHom]
  exact DFunLike.congr_fun (FactorSet.rightHom_comp_comapExtension _ (φ : H →* G) hφ) x

theorem comapHom_comp_inl :
    (X.comapHom φ hφ).comp (X.comap φ hφ).toGroupExtension.inl = X.toGroupExtension.inl :=
  MonoidHom.ext fun m => X.comapHom_inl φ hφ m

theorem rightHom_comp_comapHom :
    X.toGroupExtension.rightHom.comp (X.comapHom φ hφ) =
      (φ : H →* G).comp (X.comap φ hφ).toGroupExtension.rightHom :=
  MonoidHom.ext fun x => X.rightHom_comapHom φ hφ x

/-- **Lifting a homomorphism along the class.** Let `X` be an extension of topological groups of
`G` by `M` and `Y` one of `H` by `M`. There is a continuous homomorphism `Y.E → X.E` covering `φ`
and restricting to the identity on the kernels exactly when the class of `Y` is the restriction
along `φ` of the class of `X`. -/
theorem exists_continuous_monoidHom_iff_contCohomologyClass_comap_eq
    (Y : TopologicalGroupExtension H M) :
    (∃ ψ : Y.E →* X.E, Continuous ψ ∧
      ψ.comp Y.toGroupExtension.inl = X.toGroupExtension.inl ∧
      X.toGroupExtension.rightHom.comp ψ = (φ : H →* G).comp Y.toGroupExtension.rightHom) ↔
      (X.comap φ hφ).contCohomologyClass = Y.contCohomologyClass := by
  constructor
  · -- Read the class of `Y` off a section `τ` carried by `ψ` to the chosen section `σ` of `X`
    -- along `φ`: since `ψ` is injective on the kernels, the factor set of `τ` is the pullback of
    -- the factor set of `σ`, whose twisted product is the pullback of `X`.
    rintro ⟨ψ, hψ, hinl, hright⟩
    obtain ⟨τ, hτc, hτ1, hτ⟩ := X.exists_section_of_continuous_monoidHom φ Y ψ hψ hinl hright
    rw [comap, contCohomologyClass_ofFactorSet, contCohomologyClass_eq Y hτc hτ1]
    refine FactorSet.contCohomologyClass_congr (FactorSet.ext fun p => ?_) _
    refine X.toGroupExtension.inl_injective ?_
    rw [FactorSet.comap_apply, GroupExtension.inl_factorSet, ← hinl, MonoidHom.comp_apply,
      GroupExtension.inl_factorSet]
    simp [hτ]
  · -- The pullback has the class of `Y`, so the classification gives a continuous equivalence `e`
    -- of `Y` with it; the homomorphism is the canonical `X.comapHom φ hφ` composed with `e`.
    intro h
    obtain ⟨e, he⟩ := (exists_equiv_continuous_iff_contCohomologyClass_eq Y (X.comap φ hφ)).2 h.symm
    refine ⟨(X.comapHom φ hφ).comp e.toMulEquiv.toMonoidHom, (X.continuous_comapHom φ hφ).comp he,
      ?_, ?_⟩
    · ext m
      simp
    · ext y
      simp

variable [ContinuousSMul G M]

/-- **The class of the pullback is the restriction of the class**: its image under the pullback
map `TauCeti.ContCohomology.explicitMap2` of `φ`, with the identity of the coefficients read
additively. -/
@[simp]
theorem contCohomologyClass_comap :
    (X.comap φ hφ).contCohomologyClass =
      explicitMap2 G (Additive M) H (Additive M) φ (AddMonoidHom.id _) continuous_id
        (fun h m => by simpa using congrArg (@Additive.ofMul M) (hφ h m.toMul).symm)
        X.contCohomologyClass := by
  rw [comap, contCohomologyClass_ofFactorSet, FactorSet.contCohomologyClass_comap,
    contCohomologyClass_eq X X.continuous_continuousSection X.continuousSection_one]

/-- Pullback respects continuous equivalence, so it descends to the quotient by
`TauCeti.TopologicalGroupExtension.continuousEquivSetoid`. -/
theorem continuousEquivSetoid_comap (Y : TopologicalGroupExtension G M)
    (h : continuousEquivSetoid G M X Y) :
    continuousEquivSetoid H M (X.comap φ hφ) (Y.comap φ hφ) := by
  rw [continuousEquivSetoid_apply, exists_equiv_continuous_iff_contCohomologyClass_eq,
    contCohomologyClass_comap, contCohomologyClass_comap,
    (exists_equiv_continuous_iff_contCohomologyClass_eq X Y).1
      ((continuousEquivSetoid_apply X Y).1 h)]

/-- **The classification is natural in the group**: the bijection
`TauCeti.TopologicalGroupExtension.contCohomologyClassEquiv` commutes with pullback along `φ` on
the extensions and with the pullback map of `φ` on `H²`. -/
theorem _root_.ContinuousMonoidHom.topologicalGroupExtensionContCohomologyClassEquiv_comap
    (φ : H →ₜ* G) (hφ : ∀ (h : H) (m : M), h • m = φ h • m)
    (q : Quotient (continuousEquivSetoid G M)) :
    contCohomologyClassEquiv H M
        (Quotient.map' (fun X => X.comap φ hφ) (fun X Y => X.continuousEquivSetoid_comap φ hφ Y)
          q) =
      explicitMap2 G (Additive M) H (Additive M) φ (AddMonoidHom.id _) continuous_id
        (fun h m => by simpa using congrArg (@Additive.ofMul M) (hφ h m.toMul).symm)
        (contCohomologyClassEquiv G M q) :=
  Quotient.inductionOn q fun X => by
    simpa only [Quotient.map'_mk'', contCohomologyClassEquiv_apply_mk] using
      X.contCohomologyClass_comap φ hφ

/-- **`φ` lifts to a continuous homomorphism `H → X.E` exactly when the class of `X` restricts to
zero along `φ`.** A lift `ℓ` with `rightHom ∘ ℓ = φ` is a continuous splitting of the pullback
`X.comap φ hφ`, read through the canonical homomorphism
`TauCeti.TopologicalGroupExtension.comapHom`. -/
theorem exists_continuous_lift_iff_explicitMap2_eq_zero :
    (∃ ℓ : H →* X.E, Continuous ℓ ∧ X.toGroupExtension.rightHom.comp ℓ = φ) ↔
      explicitMap2 G (Additive M) H (Additive M) φ (AddMonoidHom.id _) continuous_id
        (fun h m => by simpa using congrArg (@Additive.ofMul M) (hφ h m.toMul).symm)
        X.contCohomologyClass = 0 := by
  rw [← contCohomologyClass_comap X φ hφ]
  constructor
  · -- Write `ℓ h = inl (b h) * σ (φ h)` for the chosen section `σ` of `X`. Multiplicativity of `ℓ`
    -- says `b (g * h) = b g * (g • b h) * α (φ g, φ h)` for the factor set `α` of `σ`, so the
    -- pullback of `α` is the coboundary of the continuous `b⁻¹`.
    rintro ⟨ℓ, hℓ, hright⟩
    obtain ⟨b, hbc, -, hb⟩ := X.exists_continuous_inl_eq φ ℓ hℓ (map_one ℓ) fun h =>
      DFunLike.congr_fun hright h
    have hkey (g h : H) : b g * (g • b h) * GroupExtension.factorSet X.continuousSection
        X.continuousSection_one X.inducesAction (φ g, φ h) = b (g * h) := by
      refine X.toGroupExtension.inl_injective ?_
      rw [map_mul, map_mul, hφ, X.continuousSection.inl_smul X.inducesAction,
        GroupExtension.inl_factorSet, hb, hb, hb, map_mul ℓ, map_mul φ]
      group
    rw [comap, contCohomologyClass_ofFactorSet, FactorSet.contCohomologyClass_eq_zero_iff]
    refine ⟨fun h => (b h)⁻¹, hbc.inv, fun g h => ?_⟩
    simp only [FactorSet.comap_apply, MonoidHom.coe_ofClass]
    rw [← hkey, smul_inv', div_eq_mul_inv, inv_inv]
    simp [mul_comm, mul_assoc, mul_left_comm]
  · -- A continuous splitting of the pullback, followed by the canonical homomorphism to `X.E`.
    rw [← exists_splitting_continuous_iff_contCohomologyClass_eq_zero]
    rintro ⟨s, hs⟩
    refine ⟨(X.comapHom φ hφ).comp s.toMonoidHom, (X.continuous_comapHom φ hφ).comp hs, ?_⟩
    ext h
    simp only [MonoidHom.comp_apply, rightHom_comapHom, MonoidHom.coe_ofClass]
    exact congrArg φ (s.rightHom_splitting h)

end Comap

end TopologicalGroupExtension

end TauCeti
