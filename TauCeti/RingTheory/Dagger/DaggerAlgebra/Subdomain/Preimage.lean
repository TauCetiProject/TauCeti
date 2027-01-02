/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.DaggerAlgebra.Subdomain.Basic
public import TauCeti.RingTheory.Dagger.DaggerAlgebra.TensorProduct
import TauCeti.Algebra.Algebra.Hom

/-!
# Inverse images and intersections of affinoid subdomains of dagger algebras

Let `K` be a complete nontrivially normed ultrametric field, `A` a `K`-algebra and `φ : A → B` a map
into a dagger algebra representing a set `U ⊆ Sp A` of classical points as an affinoid subdomain
(`TauCeti.Dagger.IsDaggerSubdomainMap`). This file shows that affinoid subdomains of dagger
algebras are stable under inverse images along morphisms of classical spectra and under finite
intersections, with the dagger tensor product `TauCeti.Dagger.DaggerTensorProduct` as the
representing algebra.

* **Inverse images.** For a dagger algebra `C` over `A`, the inverse image of `U` under
  `Sp C → Sp A` is represented by `C → B ⊗†_A C`.
* **Intersections.** If `C` represents `V ⊆ Sp A`, then `U ∩ V` is represented by
  `A → C → B ⊗†_A C`: the coordinate algebra of `U ∩ V` is `B ⊗†_A C`.

The inverse-image statement only uses that the dagger tensor product is the pushout in dagger
algebras (`TauCeti.Dagger.DaggerTensorProduct.lift`). The general form, for any commutative
square whose corner is a pushout for maps into dagger algebras, is
`TauCeti.Dagger.IsDaggerSubdomainMap.preimage`, the dagger case of
`TauCeti.IsSubdomainMap.preimage`. The intersection is the inverse image of `U` in `Sp C ≃ V`,
carried back to `Sp A` by transitivity (`TauCeti.Dagger.IsDaggerSubdomainMap.comp`).

The statements with the dagger tensor product use the `A`-algebra structures of `B` and `C`, the
setting of `TauCeti.Dagger.DaggerTensorProduct`. For arbitrary `K`-algebra maps `φ` and `ψ`,
`TauCeti.Dagger.IsDaggerSubdomainMap.exists_preimage` and
`TauCeti.Dagger.IsDaggerSubdomainMap.exists_inter` give the existence of representing maps.

The dagger tensor product lives in the universe of `K`, and the test algebras of an affinoid
subdomain range over the universe of `A` and `B`, so these statements take `K`, `A`, `B` and `C`
in one universe.

## Main results

* `TauCeti.Dagger.IsDaggerSubdomainMap.preimage`: the corner of a pushout square represents the
  inverse image of an affinoid subdomain.
* `TauCeti.Dagger.IsDaggerSubdomainMap.preimage_inr`: `C → B ⊗†_A C` represents the inverse image
  of `U` in `Sp C`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.inter`: `A → B ⊗†_A C` represents `U ∩ V`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.exists_preimage`,
  `TauCeti.Dagger.IsDaggerSubdomainMap.exists_inter`: inverse images and intersections of affinoid
  subdomains are affinoid subdomains.

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §1.16 and §2.1.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §7.2.2 (the
  affinoid statements).
-/

public section

namespace TauCeti.Dagger.IsDaggerSubdomainMap

universe u v

/-- For the `A`-algebra structure on `B` induced by an `R`-algebra map `f : A → B`, the structure
map `A → B` is `f`. -/
private theorem toAlgHom_toAlgebra {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    letI := f.toAlgebra
    haveI := IsScalarTower.of_algHom f
    IsScalarTower.toAlgHom R A B = f :=
  AlgHom.ext fun a ↦ by rw [IsScalarTower.toAlgHom_apply, AlgHom.algebraMap_toAlgebra_apply]

section Pushout

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C D : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]
  [CommRing C] [Algebra K C] [∀ z : MaximalSpectrum C, Algebra.IsAlgebraic K (C ⧸ z.asIdeal)]
  [CommRing D] [Algebra K D] [IsDaggerAlgebra K D]

/-- **Inverse images of affinoid subdomains along a pushout square.** Let `φ : A → B` represent
`U ⊆ Sp A`, and let `χ ∘ φ = θ ∘ ψ` be a commutative square of `K`-algebra maps into dagger algebras
`B` and `D`, which is a pushout for maps into dagger algebras: two maps `β : B → E` and `γ : C → E`
into a dagger algebra with `β ∘ φ = γ ∘ ψ` factor through exactly one map `D → E`. Then `θ : C → D`
represents the inverse image of `U` under `Sp C → Sp A`. -/
theorem preimage {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} (h : IsDaggerSubdomainMap φ U)
    {ψ : A →ₐ[K] C} {χ : B →ₐ[K] D} {θ : C →ₐ[K] D} (hsq : χ.comp φ = θ.comp ψ)
    (hpush : ∀ {E : Type u} [CommRing E] [Algebra K E] [IsDaggerAlgebra K E]
      (β : B →ₐ[K] E) (γ : C →ₐ[K] E), β.comp φ = γ.comp ψ →
        ∃! δ : D →ₐ[K] E, δ.comp χ = β ∧ δ.comp θ = γ) :
    IsDaggerSubdomainMap θ (ψ.maximalSpectrumComap ⁻¹' U) :=
  IsSubdomainMap.preimage h inferInstance hsq fun hE β γ hβγ ↦
    have := hE
    hpush β γ hβγ

end Pushout

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]
  [CommRing C] [Algebra K C] [IsDaggerAlgebra K C] {U V : Set (MaximalSpectrum A)}

section TensorProduct

variable [Algebra A B] [IsScalarTower K A B] [Algebra A C] [IsScalarTower K A C]

/-- **Inverse images of affinoid subdomains.** If the structure map `A → B` represents
`U ⊆ Sp A` as an affinoid subdomain and `C` is a dagger algebra over `A`, then
`C → B ⊗†_A C` represents the inverse image of `U` under `Sp C → Sp A`. -/
theorem preimage_inr (h : IsDaggerSubdomainMap (IsScalarTower.toAlgHom K A B) U) :
    IsDaggerSubdomainMap (DaggerTensorProduct.inr K A B C)
      ((IsScalarTower.toAlgHom K A C).maximalSpectrumComap ⁻¹' U) :=
  h.preimage (χ := DaggerTensorProduct.inl K A B C)
    (AlgHom.ext fun a ↦ DaggerTensorProduct.inl_algebraMap a) fun β γ hβγ ↦
      ⟨DaggerTensorProduct.lift β γ fun a ↦ AlgHom.congr_fun hβγ a,
        ⟨DaggerTensorProduct.lift_comp_inl .., DaggerTensorProduct.lift_comp_inr ..⟩,
        fun δ ⟨hl, hr⟩ ↦ DaggerTensorProduct.lift_unique δ hl hr⟩

/-- **Intersections of affinoid subdomains.** If the structure maps `A → B` and `A → C` represent
`U` and `V ⊆ Sp A` as affinoid subdomains of the dagger algebra `A`, then `A → B ⊗†_A C`
represents `U ∩ V`. -/
theorem inter [IsDaggerAlgebra K A] (h : IsDaggerSubdomainMap (IsScalarTower.toAlgHom K A B) U)
    (h' : IsDaggerSubdomainMap (IsScalarTower.toAlgHom K A C) V) :
    IsDaggerSubdomainMap
      ((DaggerTensorProduct.inr K A B C).comp (IsScalarTower.toAlgHom K A C)) (U ∩ V) := by
  -- The image in `Sp A` of the inverse image of `U` in `Sp C ≃ V` is `U ∩ V`.
  have := h'.comp (h.preimage_inr (C := C))
  rwa [Set.image_preimage_eq_inter_range, h'.range_maximalSpectrumComap] at this

end TensorProduct

variable {φ : A →ₐ[K] B}

/-- **Inverse images of affinoid subdomains.** If `φ : A → B` represents `U ⊆ Sp A` as an affinoid
subdomain and `ψ : A → C` is a `K`-algebra map into a dagger algebra, then the inverse image of `U`
under `Sp C → Sp A` is an affinoid subdomain of `Sp C`: some `K`-algebra map `θ : C → D` into a
dagger algebra represents it, namely `C → B ⊗†_A C` (`IsDaggerSubdomainMap.preimage_inr`). -/
theorem exists_preimage (h : IsDaggerSubdomainMap φ U) (ψ : A →ₐ[K] C) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra K D) (_ : IsDaggerAlgebra K D) (θ : C →ₐ[K] D),
      IsDaggerSubdomainMap θ (ψ.maximalSpectrumComap ⁻¹' U) := by
  -- Make `B` and `C` into `A`-algebras through `φ` and `ψ`; their structure maps are `φ`, `ψ`.
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  have := IsScalarTower.of_algHom φ
  have := IsScalarTower.of_algHom ψ
  have hφ : IsScalarTower.toAlgHom K A B = φ := toAlgHom_toAlgebra φ
  have hψ : IsScalarTower.toAlgHom K A C = ψ := toAlgHom_toAlgebra ψ
  have := preimage_inr (C := C) (hφ ▸ h)
  rw [hψ] at this
  exact ⟨_, _, _, _, _, this⟩

/-- **Intersections of affinoid subdomains.** If `φ : A → B` represents `U ⊆ Sp A` and
`φ' : A → C` represents `V ⊆ Sp A` as affinoid subdomains of the dagger algebra `A`, then `U ∩ V`
is an affinoid subdomain of `Sp A`: some `K`-algebra map `θ : A → D` into a dagger algebra
represents it, namely `A → B ⊗†_A C` (`IsDaggerSubdomainMap.inter`). -/
theorem exists_inter [IsDaggerAlgebra K A] (h : IsDaggerSubdomainMap φ U) {φ' : A →ₐ[K] C}
    (h' : IsDaggerSubdomainMap φ' V) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra K D) (_ : IsDaggerAlgebra K D) (θ : A →ₐ[K] D),
      IsDaggerSubdomainMap θ (U ∩ V) := by
  -- Make `B` and `C` into `A`-algebras through `φ` and `φ'`; their structure maps are `φ`, `φ'`.
  let _ := φ.toAlgebra
  let _ := φ'.toAlgebra
  have := IsScalarTower.of_algHom φ
  have := IsScalarTower.of_algHom φ'
  have hφ : IsScalarTower.toAlgHom K A B = φ := toAlgHom_toAlgebra φ
  have hφ' : IsScalarTower.toAlgHom K A C = φ' := toAlgHom_toAlgebra φ'
  exact ⟨_, _, _, _, _, inter (hφ ▸ h) (hφ' ▸ h')⟩

end TauCeti.Dagger.IsDaggerSubdomainMap
