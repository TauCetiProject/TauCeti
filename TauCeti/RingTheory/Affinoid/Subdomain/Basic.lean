/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.MaximalSpectrum
public import TauCeti.RingTheory.Spectrum.Maximal.Subdomain
public import TauCeti.RingTheory.Spectrum.Maximal.Topology

/-!
# Affinoid subdomains

Let `A` be an affinoid algebra over a complete nonarchimedean field `K`, with classical spectrum
`Sp A = MaximalSpectrum A`. A `K`-algebra map `φ : A → B` *represents* a set `U ⊆ Sp A` as an
affinoid subdomain (`TauCeti.IsAffinoidSubdomainMap φ U`) if `B` is affinoid, the induced map
`Sp B → Sp A` takes values in `U`, and every `K`-algebra map `ψ : A → C` into an affinoid algebra
for which `Sp C → Sp A` takes values in `U` factors uniquely through `φ`. The predicate is
algebraic: no norm on `A`, `B` or the test algebras `C` is chosen. The test algebras range over the
universe of `A` and `B`.

The universal property alone determines the points and the infinitesimal neighbourhoods of `U`.

* If every maximal ideal containing an ideal `I` of `A` lies in `U`, then `A ⧸ I → B ⧸ I B` is an
  isomorphism. In particular `A ⧸ 𝔪ₓⁿ ≃ B ⧸ 𝔪ₓⁿ B` for every `x ∈ U` and every `n`.
* The maximal ideals of `B` are exactly the extensions `𝔪ₓ B` for `x ∈ U`, so `Sp B → Sp A` is a
  bijection onto `U`. In particular the represented set is determined by `φ`.

The representing map is unique up to unique isomorphism, the identity represents `Sp A`, the zero
quotient represents the empty set, for every idempotent `e ∈ A` the quotient `A ⧸ (1 - e)`
represents the clopen Zariski subset `D(e)`, and representing maps compose: if `φ` represents `U`
and `φ' : B → C` represents `V ⊆ Sp B`, then `φ' ∘ φ` represents the image of `V` in `Sp A`.

The result for `D(e)` is proved here, for affinoid algebras only. The other formal consequences are
proved for an arbitrary class `P` of test algebras, as statements about `TauCeti.IsSubdomainMap` in
`TauCeti.RingTheory.Spectrum.Maximal.Subdomain`, and are specialised here to affinoid algebras
through `TauCeti.isAffinoidSubdomainMap_iff`. In that generality, the statements about points and
infinitesimal neighbourhoods, and transitivity, assume that `P` passes to quotients and that `A`
satisfies `P`.

## Main definitions

* `TauCeti.IsAffinoidSubdomainMap φ U`: `φ : A → B` represents `U` as an affinoid subdomain.
* `TauCeti.IsAffinoidSubdomainMap.lift`: the factorisation through `φ` of a map whose classical
  points lie over `U`.
* `TauCeti.IsAffinoidSubdomainMap.quotientAlgEquiv`: the isomorphism `A ⧸ I ≃ B ⧸ I B`.
* `TauCeti.IsAffinoidSubdomainMap.maximalSpectrumEquiv`: the bijection `Sp B ≃ U`.
* `TauCeti.IsAffinoidSubdomainMap.algEquiv`: the isomorphism between two representing algebras.

## Main results

* `TauCeti.isAffinoidSubdomainMap_iff`: affinoid subdomains are the subdomains for the class of
  affinoid algebras.
* `TauCeti.IsAffinoidSubdomainMap.algHom_ext`: maps out of `B` are determined on `A`.
* `TauCeti.IsAffinoidSubdomainMap.isMaximal_map`: `𝔪ₓ B` is maximal for `x ∈ U`.
* `TauCeti.IsAffinoidSubdomainMap.map_maximalSpectrumComap_asIdeal`: every maximal ideal of `B` is
  the extension of the point of `U` below it.
* `TauCeti.IsAffinoidSubdomainMap.range_maximalSpectrumComap`: the image of `Sp B → Sp A` is `U`.
* `TauCeti.IsAffinoidSubdomainMap.maximalSpectrumComap_injective`: `Sp B → Sp A` is injective.
* `TauCeti.IsAffinoidSubdomainMap.quotient_one_sub_of_isIdempotentElem`: for an idempotent `e`,
  `A ⧸ (1 - e)` represents `D(e)`.
* `TauCeti.IsAffinoidSubdomainMap.comp`: transitivity of affinoid subdomains.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §7.2.2.
-/

public section

namespace TauCeti

universe u

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- **Affinoid subdomains.** The `K`-algebra map `φ : A → B` represents the set `U` of classical
points of `A` as an affinoid subdomain: `B` is affinoid, every classical point of `B` lies over a
point of `U`, and every `K`-algebra map `ψ : A → C` into an affinoid algebra whose classical points
all lie over `U` factors uniquely through `φ`. The test algebras `C` carry no chosen norm and range
over the universe of `A` and `B`. -/
structure IsAffinoidSubdomainMap (φ : A →ₐ[K] B) (U : Set (MaximalSpectrum A)) : Prop where
  /-- The representing algebra is affinoid. -/
  isAffinoidAlgebra : IsAffinoidAlgebra K B
  /-- Every classical point of the representing algebra lies over a point of `U`. -/
  range_maximalSpectrumComap_subset : Set.range (isAffinoidAlgebra.maximalSpectrumComap φ) ⊆ U
  /-- The universal property: maps whose classical points lie over `U` factor uniquely. -/
  existsUnique_algHom {C : Type u} [CommRing C] [Algebra K C] (hC : IsAffinoidAlgebra K C)
    (ψ : A →ₐ[K] C) (hψ : Set.range (hC.maximalSpectrumComap ψ) ⊆ U) :
    ∃! χ : B →ₐ[K] C, χ.comp φ = ψ

/-- Affinoid subdomains are the subdomains of maximal spectra for the class of affinoid algebras. -/
theorem isAffinoidSubdomainMap_iff (hB : IsAffinoidAlgebra K B) {φ : A →ₐ[K] B}
    {U : Set (MaximalSpectrum A)} :
    IsAffinoidSubdomainMap φ U ↔
      (have := hB.isAlgebraic_quotient
      IsSubdomainMap (fun C _ _ ↦ IsAffinoidAlgebra K C) φ U) := by
  have := hB.isAlgebraic_quotient
  refine ⟨fun h ↦ ⟨hB, ?_, fun hC ψ hψ ↦ h.existsUnique_algHom hC ψ ?_⟩,
    fun h ↦ ⟨hB, ?_, fun hC ψ hψ ↦ ?_⟩⟩
  · simpa only [hB.maximalSpectrumComap_eq] using h.range_maximalSpectrumComap_subset
  · simpa only [hC.maximalSpectrumComap_eq] using hψ
  · simpa only [hB.maximalSpectrumComap_eq] using h.range_maximalSpectrumComap_subset
  · have := hC.isAlgebraic_quotient
    exact h.existsUnique_algHom hC ψ (by simpa only [hC.maximalSpectrumComap_eq] using hψ)

namespace IsAffinoidSubdomainMap

variable {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} (h : IsAffinoidSubdomainMap φ U)
  {C : Type u} [CommRing C] [Algebra K C] (hC : IsAffinoidAlgebra K C)

include h in
/-- An affinoid subdomain is a subdomain for the class of affinoid algebras. -/
theorem isSubdomainMap :
    have := h.isAffinoidAlgebra.isAlgebraic_quotient
    IsSubdomainMap (fun C _ _ ↦ IsAffinoidAlgebra K C) φ U :=
  (isAffinoidSubdomainMap_iff h.isAffinoidAlgebra).mp h

section UniversalProperty

include h in
/-- The classical points of an affinoid algebra receiving a map from `B` lie over `U`. -/
theorem range_maximalSpectrumComap_comp_subset (χ : B →ₐ[K] C) :
    Set.range (hC.maximalSpectrumComap (χ.comp φ)) ⊆ U := by
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hC.isAlgebraic_quotient
  rw [hC.maximalSpectrumComap_eq]
  exact h.isSubdomainMap.range_maximalSpectrumComap_comp_subset χ

include h hC in
/-- `K`-algebra maps from the representing algebra into an affinoid algebra are determined by their
restrictions to `A`. -/
theorem algHom_ext {χ₁ χ₂ : B →ₐ[K] C} (hχ : χ₁.comp φ = χ₂.comp φ) : χ₁ = χ₂ :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hC.isAlgebraic_quotient
  h.isSubdomainMap.algHom_ext hC hχ

variable (ψ : A →ₐ[K] C) (hψ : Set.range (hC.maximalSpectrumComap ψ) ⊆ U)

/-- The factorisation through the representing algebra of a `K`-algebra map `ψ : A → C` into an
affinoid algebra whose classical points lie over `U`. -/
noncomputable def lift : B →ₐ[K] C :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hC.isAlgebraic_quotient
  h.isSubdomainMap.lift hC ψ (hC.maximalSpectrumComap_eq ψ ▸ hψ)

@[simp]
theorem lift_comp : (h.lift hC ψ hψ).comp φ = ψ :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hC.isAlgebraic_quotient
  h.isSubdomainMap.lift_comp hC ψ _

@[simp]
theorem lift_apply (a : A) : h.lift hC ψ hψ (φ a) = ψ a :=
  DFunLike.congr_fun (h.lift_comp hC ψ hψ) a

/-- Every factorisation of `ψ` through `φ` is `IsAffinoidSubdomainMap.lift`. -/
theorem eq_lift {χ : B →ₐ[K] C} (hχ : χ.comp φ = ψ) : χ = h.lift hC ψ hψ :=
  h.algHom_ext hC (hχ.trans (h.lift_comp hC ψ hψ).symm)

end UniversalProperty

section Points

variable (hA : IsAffinoidAlgebra K A)

/-- **Infinitesimal neighbourhoods of an affinoid subdomain.** If every maximal ideal of `A`
containing the ideal `I` is a point of `U`, then `φ` induces an isomorphism `A ⧸ I ≃ B ⧸ I B`. -/
noncomputable def quotientAlgEquiv {I : Ideal A}
    (hI : ∀ x : MaximalSpectrum A, I ≤ x.asIdeal → x ∈ U) : (A ⧸ I) ≃ₐ[K] B ⧸ I.map (φ : A →+* B) :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  h.isSubdomainMap.quotientAlgEquiv (fun I hC ↦ hC.quotient I) hA hI

@[simp]
theorem quotientAlgEquiv_mk {I : Ideal A} (hI : ∀ x : MaximalSpectrum A, I ≤ x.asIdeal → x ∈ U)
    (a : A) :
    h.quotientAlgEquiv hA hI (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (I.map (φ : A →+* B)) (φ a) :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  h.isSubdomainMap.quotientAlgEquiv_mk (fun I hC ↦ hC.quotient I) hA hI a

/-- **Infinitesimal neighbourhoods of a point of an affinoid subdomain.** For `x ∈ U` and every
`n`, the representing map induces an isomorphism `A ⧸ 𝔪ₓⁿ ≃ B ⧸ 𝔪ₓⁿ B`. -/
noncomputable def quotientPowAlgEquiv {x : MaximalSpectrum A} (hx : x ∈ U) (n : ℕ) :
    (A ⧸ x.asIdeal ^ n) ≃ₐ[K] B ⧸ (x.asIdeal ^ n).map (φ : A →+* B) :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  h.isSubdomainMap.quotientPowAlgEquiv (fun I hC ↦ hC.quotient I) hA hx n

@[simp]
theorem quotientPowAlgEquiv_mk {x : MaximalSpectrum A} (hx : x ∈ U) (n : ℕ) (a : A) :
    h.quotientPowAlgEquiv hA hx n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (φ a) :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  h.isSubdomainMap.quotientPowAlgEquiv_mk (fun I hC ↦ hC.quotient I) hA hx n a

include h hA in
/-- The extension `𝔪ₓ B` of the maximal ideal of a point `x ∈ U` is a maximal ideal of `B`. -/
theorem isMaximal_map {x : MaximalSpectrum A} (hx : x ∈ U) :
    (x.asIdeal.map (φ : A →+* B)).IsMaximal :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  h.isSubdomainMap.isMaximal_map (fun I hC ↦ hC.quotient I) hA hx

include h hA in
/-- The extension `𝔪ₓ B` of the maximal ideal of a point `x ∈ U` contracts to `𝔪ₓ`. -/
theorem comap_map_of_mem {x : MaximalSpectrum A} (hx : x ∈ U) :
    (x.asIdeal.map (φ : A →+* B)).comap (φ : A →+* B) = x.asIdeal :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  h.isSubdomainMap.comap_map_of_mem (fun I hC ↦ hC.quotient I) hA hx

include h hA in
/-- **Classical points of an affinoid subdomain.** Every maximal ideal of the representing algebra
`B` is the extension `𝔪ₓ B` of the point `x ∈ U` below it. -/
theorem map_maximalSpectrumComap_asIdeal (y : MaximalSpectrum B) :
    (h.isAffinoidAlgebra.maximalSpectrumComap φ y).asIdeal.map (φ : A →+* B) = y.asIdeal := by
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  rw [h.isAffinoidAlgebra.maximalSpectrumComap_eq]
  exact h.isSubdomainMap.map_maximalSpectrumComap_asIdeal (fun I hC ↦ hC.quotient I) hA y

include h hA in
/-- The map `Sp B → Sp A` induced by a representing map is injective. -/
theorem maximalSpectrumComap_injective :
    Function.Injective (h.isAffinoidAlgebra.maximalSpectrumComap φ) := by
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  rw [h.isAffinoidAlgebra.maximalSpectrumComap_eq]
  exact h.isSubdomainMap.maximalSpectrumComap_injective (fun I hC ↦ hC.quotient I) hA

include h hA in
/-- The image of the map `Sp B → Sp A` induced by a representing map is the represented set. In
particular a representing map represents only one set. -/
theorem range_maximalSpectrumComap :
    Set.range (h.isAffinoidAlgebra.maximalSpectrumComap φ) = U := by
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  rw [h.isAffinoidAlgebra.maximalSpectrumComap_eq]
  exact h.isSubdomainMap.range_maximalSpectrumComap (fun I hC ↦ hC.quotient I) hA

/-- **The classical points of an affinoid subdomain**: the contraction of maximal ideals along a
representing map `φ : A → B` is a bijection `Sp B ≃ U`. -/
noncomputable def maximalSpectrumEquiv : MaximalSpectrum B ≃ U :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  h.isSubdomainMap.maximalSpectrumEquiv (fun I hC ↦ hC.quotient I) hA

@[simp]
theorem coe_maximalSpectrumEquiv (y : MaximalSpectrum B) :
    (h.maximalSpectrumEquiv hA y : MaximalSpectrum A) =
      h.isAffinoidAlgebra.maximalSpectrumComap φ y := by
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  rw [h.isAffinoidAlgebra.maximalSpectrumComap_eq]
  exact h.isSubdomainMap.coe_maximalSpectrumEquiv (fun I hC ↦ hC.quotient I) hA y

@[simp]
theorem maximalSpectrumEquiv_symm_apply_asIdeal (x : U) :
    ((h.maximalSpectrumEquiv hA).symm x).asIdeal =
      (x : MaximalSpectrum A).asIdeal.map (φ : A →+* B) :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  h.isSubdomainMap.maximalSpectrumEquiv_symm_apply_asIdeal (fun I hC ↦ hC.quotient I) hA x

include h hA in
/-- **An affinoid subdomain is nonempty exactly when its representing algebra is nonzero**, since
`Sp B ≃ U` and a ring has a maximal ideal exactly when it is nontrivial. -/
theorem nonempty_iff_nontrivial : U.Nonempty ↔ Nontrivial B :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  h.isSubdomainMap.nonempty_iff_nontrivial (fun I hC ↦ hC.quotient I) hA

end Points

section Uniqueness

variable {B' : Type u} [CommRing B'] [Algebra K B'] {φ' : A →ₐ[K] B'}
  (h' : IsAffinoidSubdomainMap φ' U)

/-- **Uniqueness of representing algebras.** Two representing algebras of the same set are
isomorphic, compatibly with the maps from `A`; by `IsAffinoidSubdomainMap.algHom_ext`, the
isomorphism is unique. -/
noncomputable def algEquiv : B ≃ₐ[K] B' :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := h'.isAffinoidAlgebra.isAlgebraic_quotient
  h.isSubdomainMap.algEquiv h'.isSubdomainMap

@[simp]
theorem algEquiv_apply (a : A) : h.algEquiv h' (φ a) = φ' a :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := h'.isAffinoidAlgebra.isAlgebraic_quotient
  h.isSubdomainMap.algEquiv_apply h'.isSubdomainMap a

include h in
/-- Composing a representing map with an isomorphism of its coordinate algebra gives a
representing map of the same set. -/
theorem of_algEquiv (σ : B ≃ₐ[K] B') : IsAffinoidSubdomainMap ((σ : B →ₐ[K] B').comp φ) U :=
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have hB' : IsAffinoidAlgebra K B' := h.isAffinoidAlgebra.of_surjective σ σ.surjective
  have := hB'.isAlgebraic_quotient
  (isAffinoidSubdomainMap_iff hB').mpr (h.isSubdomainMap.of_algEquiv hB' σ)

end Uniqueness

/-- The identity represents the whole classical spectrum of an affinoid algebra. -/
protected theorem id (hA : IsAffinoidAlgebra K A) :
    IsAffinoidSubdomainMap (AlgHom.id K A) Set.univ :=
  have := hA.isAlgebraic_quotient
  (isAffinoidSubdomainMap_iff hA).mpr (.id hA)

/-- The quotient by the unit ideal, the zero algebra, represents the empty set of classical points
of an affinoid algebra. -/
theorem empty (hA : IsAffinoidAlgebra K A) :
    IsAffinoidSubdomainMap (Ideal.Quotient.mkₐ K (⊤ : Ideal A)) ∅ :=
  have := (hA.quotient ⊤).isAlgebraic_quotient
  have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  (isAffinoidSubdomainMap_iff (hA.quotient ⊤)).mpr (.empty (hA.quotient ⊤) _)

/-- For an idempotent `e ∈ A`, the quotient map `A →ₐ[K] A ⧸ Ideal.span {1 - e}` represents the
clopen Zariski subset `MaximalSpectrum.basicOpen e` as an affinoid subdomain. -/
theorem quotient_one_sub_of_isIdempotentElem
    (hA : IsAffinoidAlgebra K A) {e : A} (he : IsIdempotentElem e) :
    IsAffinoidSubdomainMap (Ideal.Quotient.mkₐ K (Ideal.span {1 - e}))
      (MaximalSpectrum.basicOpen e : Set (MaximalSpectrum A)) where
  isAffinoidAlgebra := hA.quotient _
  range_maximalSpectrumComap_subset := by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, MaximalSpectrum.mem_basicOpen,
      IsAffinoidAlgebra.maximalSpectrumComap_asIdeal]
    intro he_mem
    have h1_sub : 1 - e ∈ Ideal.comap (Ideal.Quotient.mkₐ K (Ideal.span {1 - e})) y.asIdeal := by
      rw [Ideal.mem_comap, RingHom.coe_coe, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
      exact y.asIdeal.zero_mem
    exact ((hA.quotient _).comap_isMaximal _ y.asIdeal).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by simpa only [add_sub_cancel] using add_mem he_mem h1_sub))
  existsUnique_algHom {C} _ _ hC ψ hψ := by
    have hunit : IsUnit (ψ e) := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hne)
      have hx : hC.maximalSpectrumComap ψ ⟨m, hm⟩ ∈ MaximalSpectrum.basicOpen e :=
        hψ ⟨⟨m, hm⟩, rfl⟩
      rw [MaximalSpectrum.mem_basicOpen, IsAffinoidAlgebra.maximalSpectrumComap_asIdeal,
        Ideal.mem_comap] at hx
      exact hx (hle (Ideal.subset_span (Set.mem_singleton _)))
    have hzero : ψ (1 - e) = 0 := hunit.mul_right_eq_zero.mp <| by
      rw [← map_mul, mul_sub, mul_one, he.eq, sub_self, map_zero]
    have hker : ∀ a ∈ Ideal.span ({1 - e} : Set A), ψ a = 0 := by
      rintro a ha; obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha; simp [hzero]
    exact ⟨Ideal.Quotient.liftₐ _ ψ hker, Ideal.Quotient.liftₐ_comp _ ψ hker,
      fun χ hχ ↦ Ideal.Quotient.algHom_ext K (hχ.trans (Ideal.Quotient.liftₐ_comp _ ψ hker).symm)⟩

/-- **Transitivity of affinoid subdomains.** If `φ : A → B` represents `U ⊆ Sp A` and
`φ' : B → C` represents `V ⊆ Sp B`, then `φ' ∘ φ` represents the image of `V` in `Sp A`. -/
theorem comp (hA : IsAffinoidAlgebra K A) {φ' : B →ₐ[K] C} {V : Set (MaximalSpectrum B)}
    (h' : IsAffinoidSubdomainMap φ' V) :
    IsAffinoidSubdomainMap (φ'.comp φ) (h.isAffinoidAlgebra.maximalSpectrumComap φ '' V) := by
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have := hA.isAlgebraic_quotient
  have hC := h'.isAffinoidAlgebra
  have := hC.isAlgebraic_quotient
  rw [isAffinoidSubdomainMap_iff hC, h.isAffinoidAlgebra.maximalSpectrumComap_eq]
  exact h.isSubdomainMap.comp (fun I hC ↦ hC.quotient I) hA h'.isSubdomainMap

/-- If both a map and its composite represent affinoid subdomains, the second map represents
an affinoid subdomain of the first coordinate algebra, with the expected underlying set. -/
theorem of_comp {χ : B →ₐ[K] C} {V : Set (MaximalSpectrum A)}
    (hχ : IsAffinoidSubdomainMap (χ.comp φ) V) :
    IsAffinoidSubdomainMap χ (h.isAffinoidAlgebra.maximalSpectrumComap φ ⁻¹' V) := by
  have := h.isAffinoidAlgebra.isAlgebraic_quotient
  have hC := hχ.isAffinoidAlgebra
  have := hC.isAlgebraic_quotient
  rw [isAffinoidSubdomainMap_iff hC, h.isAffinoidAlgebra.maximalSpectrumComap_eq]
  exact h.isSubdomainMap.of_comp hχ.isSubdomainMap

end IsAffinoidSubdomainMap

end TauCeti
