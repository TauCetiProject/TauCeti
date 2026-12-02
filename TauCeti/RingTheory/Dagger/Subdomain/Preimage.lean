/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.DaggerAlgebra.TensorProduct
public import TauCeti.RingTheory.Dagger.Subdomain.Basic

/-!
# Inverse images and intersections of affinoid subdomains of dagger algebras

Let `A` be a dagger algebra over a complete nonarchimedean field `K`, and let `φ : A → B`
represent a set `U ⊆ Sp A` of classical points as an affinoid subdomain
(`TauCeti.Dagger.IsAffinoidSubdomainMap`). This file shows that affinoid subdomains are stable
under inverse images along morphisms of dagger algebras and under finite intersections, with
representing algebras given by dagger tensor products.

* **Inverse images.** For a `K`-algebra map `ψ : A → C` into a dagger algebra, the inverse image of
  `U` under `Sp C → Sp A` is an affinoid subdomain of `Sp C`, represented by the second inclusion
  `C → B ⊗†_A C` into the dagger tensor product.
* **Intersections.** If `φ' : A → C` represents `V`, then `U ∩ V` is an affinoid subdomain of
  `Sp A`, represented by `A → B ⊗†_A C`.

The inverse-image statement only uses the universal property of a pushout among dagger algebras:
for any commutative square `χ ∘ φ = θ ∘ ψ` whose corner `D` is a pushout of `B` and `C` over `A`
for maps into dagger algebras, `θ : C → D` represents the inverse image of `U`
(`TauCeti.Dagger.IsAffinoidSubdomainMap.preimage`). A map `γ : C → E` whose classical points lie
over `U` gives a map `B → E` by the universal property of `U`, and the pushout combines the two.
The dagger tensor product `TauCeti.Dagger.DaggerTensorProduct` is such a pushout, with no
continuity imposed on the maps. It lives in the universe of `K`, so the statements about it take
`K`, `A`, `B` and `C` in one universe, the universe of the test algebras.

## Main results

* `TauCeti.Dagger.IsAffinoidSubdomainMap.preimage`: the corner of a pushout square represents the
  inverse image of an affinoid subdomain.
* `TauCeti.Dagger.IsAffinoidSubdomainMap.preimage_inr`: the inverse image of an affinoid subdomain
  `U` with algebra `B` under `Sp C → Sp A` is represented by `C → B ⊗†_A C`.
* `TauCeti.Dagger.IsAffinoidSubdomainMap.inter`: the intersection of affinoid subdomains with
  algebras `B` and `C` is represented by `A → B ⊗†_A C`.

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §2, 2.1.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §7.2.2, for the
  same arguments over affinoid algebras.
-/

public section

namespace TauCeti.Dagger

universe u

namespace IsAffinoidSubdomainMap

section Pushout

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C D : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]
  [CommRing C] [Algebra K C] [IsDaggerAlgebra K C] [CommRing D] [Algebra K D] [IsDaggerAlgebra K D]

/-- **Inverse images of affinoid subdomains along a pushout square.** Let `φ : A → B` represent
`U ⊆ Sp A`, and let `χ ∘ φ = θ ∘ ψ` be a commutative square of `K`-algebra maps into dagger
algebras, which is a pushout for maps into dagger algebras: two maps `β : B → E` and `γ : C → E`
into a dagger algebra with `β ∘ φ = γ ∘ ψ` factor through exactly one map `D → E`. Then
`θ : C → D` represents the inverse image of `U` under `Sp C → Sp A`. -/
theorem preimage {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} (h : IsAffinoidSubdomainMap φ U)
    {ψ : A →ₐ[K] C} {χ : B →ₐ[K] D} {θ : C →ₐ[K] D} (hsq : χ.comp φ = θ.comp ψ)
    (hpush : ∀ {E : Type u} [CommRing E] [Algebra K E] [IsDaggerAlgebra K E]
      (β : B →ₐ[K] E) (γ : C →ₐ[K] E), β.comp φ = γ.comp ψ →
        ∃! δ : D →ₐ[K] E, δ.comp χ = β ∧ δ.comp θ = γ) :
    IsAffinoidSubdomainMap θ (ψ.daggerMaximalSpectrumComap ⁻¹' U) where
  range_daggerMaximalSpectrumComap_subset := by
    rintro _ ⟨z, rfl⟩
    have hz := h.range_daggerMaximalSpectrumComap_comp_subset χ ⟨z, rfl⟩
    rwa [hsq, AlgHom.daggerMaximalSpectrumComap_comp] at hz
  existsUnique_algHom {E} _ _ _ γ hγ := by
    -- The classical points of `E` lie over `U`, so `γ ∘ ψ` factors through `φ`.
    have hγU : Set.range (γ.comp ψ).daggerMaximalSpectrumComap ⊆ U := by
      rw [AlgHom.daggerMaximalSpectrumComap_comp, Set.range_comp]
      exact Set.image_subset_iff.mpr hγ
    obtain ⟨δ, ⟨-, hδθ⟩, huniq⟩ := hpush (h.lift (γ.comp ψ) hγU) γ (h.lift_comp (γ.comp ψ) hγU)
    -- A map `δ' : D → E` with `δ' ∘ θ = γ` restricts along `χ` to the factorisation of `γ ∘ ψ`.
    refine ⟨δ, hδθ, fun δ' hδ' ↦ huniq δ' ⟨h.eq_lift (γ.comp ψ) hγU ?_, hδ'⟩⟩
    rw [AlgHom.comp_assoc, hsq, ← AlgHom.comp_assoc, hδ']

end Pushout

section DaggerTensorProduct

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]
  [CommRing C] [Algebra K C] [IsDaggerAlgebra K C] [Algebra A B] [Algebra A C]
  [IsScalarTower K A B] [IsScalarTower K A C] {U : Set (MaximalSpectrum A)}

/-- **Inverse images of affinoid subdomains.** If the structure map `A → B` represents `U ⊆ Sp A`
as an affinoid subdomain and `C` is a dagger algebra over `A`, then the inverse image of `U` under
`Sp C → Sp A` is an affinoid subdomain of `Sp C`, represented by the second inclusion
`C → B ⊗†_A C` into the dagger tensor product. -/
theorem preimage_inr (h : IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) U) :
    IsAffinoidSubdomainMap (DaggerTensorProduct.inr K A B C)
      ((IsScalarTower.toAlgHom K A C).daggerMaximalSpectrumComap ⁻¹' U) :=
  h.preimage (AlgHom.ext DaggerTensorProduct.inl_algebraMap) fun β γ hβγ ↦
    ⟨DaggerTensorProduct.lift β γ (AlgHom.congr_fun hβγ),
      ⟨DaggerTensorProduct.lift_comp_inl .., DaggerTensorProduct.lift_comp_inr ..⟩,
      fun δ ⟨h₁, h₂⟩ ↦ DaggerTensorProduct.lift_unique δ h₁ h₂⟩

/-- **Intersections of affinoid subdomains.** If the structure maps `A → B` and `A → C` represent
`U` and `V` as affinoid subdomains of `Sp A`, then `U ∩ V` is an affinoid subdomain, represented
by the map `A → B ⊗†_A C` into the dagger tensor product. -/
theorem inter [IsDaggerAlgebra K A] (h : IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) U)
    {V : Set (MaximalSpectrum A)} (h' : IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A C) V) :
    IsAffinoidSubdomainMap
      ((DaggerTensorProduct.inr K A B C).comp (IsScalarTower.toAlgHom K A C)) (U ∩ V) := by
  -- The image in `Sp A` of the inverse image of `U` in `Sp C ≃ V` is `U ∩ V`.
  have := h'.comp h.preimage_inr
  rwa [Set.image_preimage_eq_inter_range, h'.range_daggerMaximalSpectrumComap] at this

end DaggerTensorProduct

end IsAffinoidSubdomainMap

end TauCeti.Dagger
