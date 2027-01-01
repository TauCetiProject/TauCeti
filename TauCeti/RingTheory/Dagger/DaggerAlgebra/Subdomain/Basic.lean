/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.SupSeminorm
public import TauCeti.RingTheory.Spectrum.Maximal.Subdomain

/-!
# Affinoid subdomains of dagger algebras

Let `K` be a complete nontrivially normed ultrametric field and `A` a `K`-dagger algebra, with
classical spectrum `Sp A = MaximalSpectrum A`. A `K`-algebra map `φ : A → B` into a dagger algebra
*represents* a set `U ⊆ Sp A` as an affinoid subdomain (`TauCeti.Dagger.IsDaggerSubdomainMap φ U`)
if the induced map `Sp B → Sp A` takes values in `U`, and every `K`-algebra map `ψ : A → C` into a
dagger algebra for which `Sp C → Sp A` takes values in `U` factors uniquely through `φ`. This is the
affinoid subdomain of rigid geometry with the universal property taken among dagger algebras
instead of affinoid algebras. The predicate is algebraic: no norm on `A`, `B` or the test algebras
`C` is chosen. The test algebras range over the universe of `A` and `B`.

An algebra map `φ : A → B` into a dagger algebra contracts maximal ideals to maximal ideals, since
the residue fields of `B` are algebraic over `K`; this gives the map
`AlgHom.maximalSpectrumComap φ : Sp B → Sp A`, which preserves absolute values at points
(`TauCeti.pointNorm_maximalSpectrumComap`).

The universal property alone determines the points and the infinitesimal neighbourhoods of `U`.
Quotients of dagger algebras are dagger algebras, so the universal property applies to the test
algebras `A ⧸ I`.

* If every maximal ideal containing an ideal `I` of `A` lies in `U`, then `A ⧸ I → B ⧸ I B` is an
  isomorphism. In particular `A ⧸ 𝔪ₓⁿ ≃ B ⧸ 𝔪ₓⁿ B` for every `x ∈ U` and every `n`.
* The maximal ideals of `B` are exactly the extensions `𝔪ₓ B` for `x ∈ U`, so `Sp B → Sp A` is a
  bijection onto `U`. In particular the represented set is determined by `φ`.

The representing map is unique up to unique isomorphism, and stays representing after composing
with an isomorphism. The identity represents `Sp A`, the zero quotient represents the empty set, and
representing maps compose: if `φ` represents `U` and `φ' : B → C` represents `V ⊆ Sp B`, then
`φ' ∘ φ` represents the image of `V` in `Sp A`. Conversely, if `φ` and `χ ∘ φ` are representing
maps, then so is `χ`.

## Main definitions

* `TauCeti.Dagger.IsDaggerSubdomainMap φ U`: `φ : A → B` represents `U` as an affinoid subdomain
  among dagger algebras.
* `TauCeti.Dagger.IsDaggerSubdomainMap.lift`: the factorisation through `φ` of a map whose classical
  points lie over `U`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.quotientAlgEquiv`: the isomorphism `A ⧸ I ≃ B ⧸ I B`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.maximalSpectrumEquiv`: the bijection `Sp B ≃ U`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.algEquiv`: the isomorphism between two representing
  algebras.

## Main results

* `TauCeti.Dagger.IsDaggerSubdomainMap.algHom_ext`: maps out of `B` into dagger algebras are
  determined on `A`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.isMaximal_map`: `𝔪ₓ B` is maximal for `x ∈ U`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.map_maximalSpectrumComap_asIdeal`: every maximal ideal of
  `B` is the extension of the point of `U` below it.
* `TauCeti.Dagger.IsDaggerSubdomainMap.range_maximalSpectrumComap`: the image of `Sp B → Sp A` is
  `U`, and `TauCeti.Dagger.IsDaggerSubdomainMap.maximalSpectrumComap_injective`: `Sp B → Sp A` is
  injective.
* `TauCeti.Dagger.IsDaggerSubdomainMap.of_algEquiv`: composing with an isomorphism preserves
  representing maps.
* `TauCeti.Dagger.IsDaggerSubdomainMap.comp`: transitivity of affinoid subdomains, and
  `TauCeti.Dagger.IsDaggerSubdomainMap.of_comp`: its converse for the second map.

Rational domains are affinoid subdomains, represented by the rational localisation
(`TauCeti.Dagger.RationalLocalization.isDaggerSubdomainMap`).

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §2.1.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §7.2.2 (the
  affinoid statements).

The predicate is `TauCeti.IsSubdomainMap` of `TauCeti.RingTheory.Spectrum.Maximal.Subdomain`, for
the class of dagger algebras. The arguments for the points, uniqueness and transitivity are proved
there once, for dagger algebras and for the affinoid subdomains `TauCeti.IsAffinoidSubdomainMap`.
This file specialises them, finding the membership in the class of test algebras by instance search.
-/

public section

namespace TauCeti.Dagger

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

variable {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [IsDaggerAlgebra K B]

/-- **Affinoid subdomains of dagger algebras.** The `K`-algebra map `φ : A → B` into a dagger
algebra represents the set `U` of classical points of `A` as an affinoid subdomain: every classical
point of `B` lies over a point of `U`, and every `K`-algebra map `ψ : A → C` into a dagger algebra
whose classical points all lie over `U` factors uniquely through `φ`. The test algebras `C` carry no
chosen norm and range over the universe of `A` and `B`. -/
abbrev IsDaggerSubdomainMap (φ : A →ₐ[K] B) (U : Set (MaximalSpectrum A)) : Prop :=
  IsSubdomainMap (fun C _ _ ↦ IsDaggerAlgebra K C) φ U

namespace IsDaggerSubdomainMap

variable {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} (h : IsDaggerSubdomainMap φ U)
  {C : Type u} [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]

section UniversalProperty

include h in
/-- The classical points of a dagger algebra receiving a map from `B` lie over `U`. -/
theorem range_maximalSpectrumComap_comp_subset (χ : B →ₐ[K] C) :
    Set.range (χ.comp φ).maximalSpectrumComap ⊆ U :=
  IsSubdomainMap.range_maximalSpectrumComap_comp_subset h χ

include h in
/-- `K`-algebra maps from the representing algebra into a dagger algebra are determined by their
restrictions to `A`. -/
theorem algHom_ext {χ₁ χ₂ : B →ₐ[K] C} (hχ : χ₁.comp φ = χ₂.comp φ) : χ₁ = χ₂ :=
  IsSubdomainMap.algHom_ext h inferInstance hχ

variable (ψ : A →ₐ[K] C) (hψ : Set.range ψ.maximalSpectrumComap ⊆ U)

/-- The factorisation through the representing algebra of a `K`-algebra map `ψ : A → C` into a
dagger algebra whose classical points lie over `U`. -/
noncomputable def lift : B →ₐ[K] C :=
  IsSubdomainMap.lift h inferInstance ψ hψ

@[simp]
theorem lift_comp : (h.lift ψ hψ).comp φ = ψ :=
  IsSubdomainMap.lift_comp h inferInstance ψ hψ

@[simp]
theorem lift_apply (a : A) : h.lift ψ hψ (φ a) = ψ a :=
  DFunLike.congr_fun (h.lift_comp ψ hψ) a

/-- Every factorisation of `ψ` through `φ` is `IsDaggerSubdomainMap.lift`. -/
theorem eq_lift {χ : B →ₐ[K] C} (hχ : χ.comp φ = ψ) : χ = h.lift ψ hψ :=
  h.algHom_ext (hχ.trans (h.lift_comp ψ hψ).symm)

end UniversalProperty

section Points

variable [IsDaggerAlgebra K A]

/-- **Infinitesimal neighbourhoods of an affinoid subdomain.** If every maximal ideal of `A`
containing the ideal `I` is a point of `U`, then `φ` induces an isomorphism `A ⧸ I ≃ B ⧸ I B`. -/
noncomputable def quotientAlgEquiv {I : Ideal A}
    (hI : ∀ x : MaximalSpectrum A, I ≤ x.asIdeal → x ∈ U) :
    (A ⧸ I) ≃ₐ[K] B ⧸ I.map (φ : A →+* B) :=
  IsSubdomainMap.quotientAlgEquiv h (fun _ _ ↦ inferInstance) inferInstance hI

@[simp]
theorem quotientAlgEquiv_mk {I : Ideal A} (hI : ∀ x : MaximalSpectrum A, I ≤ x.asIdeal → x ∈ U)
    (a : A) :
    h.quotientAlgEquiv hI (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (I.map (φ : A →+* B)) (φ a) :=
  IsSubdomainMap.quotientAlgEquiv_mk h (fun _ _ ↦ inferInstance) inferInstance hI a

/-- **Infinitesimal neighbourhoods of a point of an affinoid subdomain.** For `x ∈ U` and every
`n`, the representing map induces an isomorphism `A ⧸ 𝔪ₓⁿ ≃ B ⧸ 𝔪ₓⁿ B`. -/
noncomputable def quotientPowAlgEquiv {x : MaximalSpectrum A} (hx : x ∈ U) (n : ℕ) :
    (A ⧸ x.asIdeal ^ n) ≃ₐ[K] B ⧸ (x.asIdeal ^ n).map (φ : A →+* B) :=
  IsSubdomainMap.quotientPowAlgEquiv h (fun _ _ ↦ inferInstance) inferInstance hx n

@[simp]
theorem quotientPowAlgEquiv_mk {x : MaximalSpectrum A} (hx : x ∈ U) (n : ℕ) (a : A) :
    h.quotientPowAlgEquiv hx n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (φ a) :=
  IsSubdomainMap.quotientPowAlgEquiv_mk h (fun _ _ ↦ inferInstance) inferInstance hx n a

include h in
/-- The extension `𝔪ₓ B` of the maximal ideal of a point `x ∈ U` is a maximal ideal of `B`. -/
theorem isMaximal_map {x : MaximalSpectrum A} (hx : x ∈ U) :
    (x.asIdeal.map (φ : A →+* B)).IsMaximal :=
  IsSubdomainMap.isMaximal_map h (fun _ _ ↦ inferInstance) inferInstance hx

include h in
/-- The extension `𝔪ₓ B` of the maximal ideal of a point `x ∈ U` contracts to `𝔪ₓ`. -/
theorem comap_map_of_mem {x : MaximalSpectrum A} (hx : x ∈ U) :
    (x.asIdeal.map (φ : A →+* B)).comap (φ : A →+* B) = x.asIdeal :=
  IsSubdomainMap.comap_map_of_mem h (fun _ _ ↦ inferInstance) inferInstance hx

include h in
/-- **Classical points of an affinoid subdomain.** Every maximal ideal of the representing algebra
`B` is the extension `𝔪ₓ B` of the point `x ∈ U` below it. -/
theorem map_maximalSpectrumComap_asIdeal (y : MaximalSpectrum B) :
    (φ.maximalSpectrumComap y).asIdeal.map (φ : A →+* B) = y.asIdeal :=
  IsSubdomainMap.map_maximalSpectrumComap_asIdeal h (fun _ _ ↦ inferInstance) inferInstance y

include h in
/-- The map `Sp B → Sp A` induced by a representing map is injective. -/
theorem maximalSpectrumComap_injective : Function.Injective φ.maximalSpectrumComap :=
  IsSubdomainMap.maximalSpectrumComap_injective h (fun _ _ ↦ inferInstance) inferInstance

include h in
/-- The image of the map `Sp B → Sp A` induced by a representing map is the represented set. In
particular a representing map represents only one set. -/
theorem range_maximalSpectrumComap : Set.range φ.maximalSpectrumComap = U :=
  IsSubdomainMap.range_maximalSpectrumComap h (fun _ _ ↦ inferInstance) inferInstance

/-- **The classical points of an affinoid subdomain**: the contraction of maximal ideals along a
representing map `φ : A → B` is a bijection `Sp B ≃ U`. -/
noncomputable def maximalSpectrumEquiv : MaximalSpectrum B ≃ U :=
  IsSubdomainMap.maximalSpectrumEquiv h (fun _ _ ↦ inferInstance) inferInstance

@[simp]
theorem coe_maximalSpectrumEquiv (y : MaximalSpectrum B) :
    (h.maximalSpectrumEquiv y : MaximalSpectrum A) = φ.maximalSpectrumComap y :=
  IsSubdomainMap.coe_maximalSpectrumEquiv h (fun _ _ ↦ inferInstance) inferInstance y

@[simp]
theorem maximalSpectrumEquiv_symm_apply_asIdeal (x : U) :
    (h.maximalSpectrumEquiv.symm x).asIdeal =
      (x : MaximalSpectrum A).asIdeal.map (φ : A →+* B) :=
  IsSubdomainMap.maximalSpectrumEquiv_symm_apply_asIdeal h (fun _ _ ↦ inferInstance) inferInstance x

include h in
/-- **An affinoid subdomain is nonempty exactly when its representing algebra is nonzero**, since
`Sp B ≃ U` and a ring has a maximal ideal exactly when it is nontrivial. -/
theorem nonempty_iff_nontrivial : U.Nonempty ↔ Nontrivial B :=
  IsSubdomainMap.nonempty_iff_nontrivial h (fun _ _ ↦ inferInstance) inferInstance

end Points

section Uniqueness

variable {B' : Type u} [CommRing B'] [Algebra K B'] [IsDaggerAlgebra K B'] {φ' : A →ₐ[K] B'}
  (h' : IsDaggerSubdomainMap φ' U)

/-- **Uniqueness of representing algebras.** Two representing algebras of the same set are
isomorphic, compatibly with the maps from `A`; by `IsDaggerSubdomainMap.algHom_ext`, the
isomorphism is unique. -/
noncomputable def algEquiv : B ≃ₐ[K] B' :=
  IsSubdomainMap.algEquiv h h'

@[simp]
theorem algEquiv_apply (a : A) : h.algEquiv h' (φ a) = φ' a :=
  IsSubdomainMap.algEquiv_apply h h' a

include h in
/-- Composing a representing map with an isomorphism of its coordinate algebra gives a
representing map of the same set. -/
theorem of_algEquiv (σ : B ≃ₐ[K] B') : IsDaggerSubdomainMap ((σ : B →ₐ[K] B').comp φ) U :=
  IsSubdomainMap.of_algEquiv h inferInstance σ

end Uniqueness

/-- The identity represents the whole classical spectrum of a dagger algebra. -/
protected theorem id : IsDaggerSubdomainMap (AlgHom.id K B) Set.univ :=
  IsSubdomainMap.id inferInstance

/-- The quotient by the unit ideal, the zero algebra, represents the empty set of classical points.
-/
theorem empty : IsDaggerSubdomainMap (Ideal.Quotient.mkₐ K (⊤ : Ideal B)) ∅ :=
  have : Subsingleton (B ⧸ (⊤ : Ideal B)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  IsSubdomainMap.empty (P := fun C _ _ ↦ IsDaggerAlgebra K C) inferInstance _

include h in
/-- **Transitivity of affinoid subdomains.** If `φ : A → B` represents `U ⊆ Sp A` and
`φ' : B → C` represents `V ⊆ Sp B`, then `φ' ∘ φ` represents the image of `V` in `Sp A`. -/
theorem comp [IsDaggerAlgebra K A] {φ' : B →ₐ[K] C} {V : Set (MaximalSpectrum B)}
    (h' : IsDaggerSubdomainMap φ' V) :
    IsDaggerSubdomainMap (φ'.comp φ) (φ.maximalSpectrumComap '' V) :=
  IsSubdomainMap.comp h (fun _ _ ↦ inferInstance) inferInstance h'

include h in
/-- If both a map and its composite represent affinoid subdomains, the second map represents
an affinoid subdomain of the first coordinate algebra, with the expected underlying set. -/
theorem of_comp {χ : B →ₐ[K] C} {V : Set (MaximalSpectrum A)}
    (hχ : IsDaggerSubdomainMap (χ.comp φ) V) :
    IsDaggerSubdomainMap χ (φ.maximalSpectrumComap ⁻¹' V) :=
  IsSubdomainMap.of_comp h hχ

end IsDaggerSubdomainMap

end TauCeti.Dagger
