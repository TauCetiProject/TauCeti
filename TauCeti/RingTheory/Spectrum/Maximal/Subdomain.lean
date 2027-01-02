/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Quotient.MapAlgEquiv
public import TauCeti.RingTheory.Spectrum.Maximal.Algebraic

/-!
# Subdomains of maximal spectra, for a class of test algebras

Let `K` be a field and `P` a property of commutative `K`-algebras, selecting a class of *test
algebras*. Only algebras whose residue fields at maximal ideals are algebraic over `K` are
considered, so that a `K`-algebra map `ψ : A → C` induces a map on maximal spectra
`AlgHom.maximalSpectrumComap ψ : Sp C → Sp A`.

A `K`-algebra map `φ : A → B` *represents* a set `U ⊆ Sp A` among the algebras satisfying `P`
(`TauCeti.IsSubdomainMap P φ U`) if `B` satisfies `P`, the map `Sp B → Sp A` takes values in `U`,
and every `K`-algebra map `ψ : A → C` into an algebra satisfying `P` for which `Sp C → Sp A` takes
values in `U` factors uniquely through `φ`. The test algebras range over the universe of `A` and
`B`.

For `P` the affinoid algebras this is `TauCeti.IsAffinoidSubdomainMap`, and for `P` the dagger
algebras it is `TauCeti.Dagger.IsDaggerSubdomainMap`. This file proves the consequences of the
universal property common to both. Those describing the points and infinitesimal neighbourhoods of
`U` assume that `A` satisfies `P` and that `P` passes to quotients, since they apply the universal
property to the test algebras `A ⧸ I` and `B ⧸ I B`. Transitivity makes the same assumptions, since
it uses the injectivity of `Sp B → Sp A`. Inverse images need none of them: along a commutative
square `χ ∘ φ = θ ∘ ψ` which is a pushout for maps into test algebras, the map `θ` represents the
inverse image of `U`, since a map `γ` out of `C` whose points lie over `U` gives a map out of `B` by
the universal property of `U`, and the pushout combines the two.

## Main definitions

* `TauCeti.IsSubdomainMap P φ U`: `φ : A → B` represents `U` among the algebras satisfying `P`.
* `TauCeti.IsSubdomainMap.lift`: the factorisation through `φ` of a map whose points lie over `U`.
* `TauCeti.IsSubdomainMap.quotientAlgEquiv`: the isomorphism `A ⧸ I ≃ B ⧸ I B`, when every maximal
  ideal containing `I` lies in `U`.
* `TauCeti.IsSubdomainMap.maximalSpectrumEquiv`: the bijection `Sp B ≃ U`.
* `TauCeti.IsSubdomainMap.algEquiv`: the isomorphism between two representing algebras.

## Main results

* `TauCeti.IsSubdomainMap.algHom_ext`: maps out of `B` into test algebras are determined on `A`.
* `TauCeti.IsSubdomainMap.map_maximalSpectrumComap_asIdeal`: every maximal ideal of `B` is the
  extension of the point of `U` below it.
* `TauCeti.IsSubdomainMap.range_maximalSpectrumComap` and
  `TauCeti.IsSubdomainMap.maximalSpectrumComap_injective`: `Sp B → Sp A` is injective with image
  `U`.
* `TauCeti.IsSubdomainMap.of_algEquiv`, `TauCeti.IsSubdomainMap.comp` and
  `TauCeti.IsSubdomainMap.of_comp`: stability under isomorphisms, transitivity, and its converse for
  the second map.
* `TauCeti.IsSubdomainMap.comp_preimage`: a subdomain of a subdomain `U` cut out by the inverse
  image of `V` represents `U ∩ V`.
* `TauCeti.IsSubdomainMap.preimage`: the corner of a pushout square represents the inverse image of
  a subdomain.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §7.2.2 (for
  affinoid algebras).
-/

public section

namespace TauCeti

universe u

variable {K : Type*} [Field K] {P : ∀ (C : Type u) [CommRing C] [Algebra K C], Prop}
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [∀ y : MaximalSpectrum B, Algebra.IsAlgebraic K (B ⧸ y.asIdeal)]

/-- **Subdomains for a class of test algebras.** The `K`-algebra map `φ : A → B` represents the set
`U` of maximal ideals of `A` among the algebras satisfying `P`: the algebra `B` satisfies `P`, every
maximal ideal of `B` lies over a point of `U`, and every `K`-algebra map `ψ : A → C` into an algebra
satisfying `P` whose maximal ideals all lie over `U` factors uniquely through `φ`. The test algebras
`C` have residue fields algebraic over `K` and range over the universe of `A` and `B`. -/
structure IsSubdomainMap (P : ∀ (C : Type u) [CommRing C] [Algebra K C], Prop) (φ : A →ₐ[K] B)
    (U : Set (MaximalSpectrum A)) : Prop where
  /-- The representing algebra is itself a test algebra. -/
  prop_target : P B
  /-- Every maximal ideal of the representing algebra lies over a point of `U`. -/
  range_maximalSpectrumComap_subset : Set.range φ.maximalSpectrumComap ⊆ U
  /-- The universal property: maps whose points lie over `U` factor uniquely. -/
  existsUnique_algHom {C : Type u} [CommRing C] [Algebra K C]
    [∀ z : MaximalSpectrum C, Algebra.IsAlgebraic K (C ⧸ z.asIdeal)] (hC : P C)
    (ψ : A →ₐ[K] C) (hψ : Set.range ψ.maximalSpectrumComap ⊆ U) :
    ∃! χ : B →ₐ[K] C, χ.comp φ = ψ

namespace IsSubdomainMap

variable {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} (h : IsSubdomainMap P φ U)
  {C : Type u} [CommRing C] [Algebra K C]
  [∀ z : MaximalSpectrum C, Algebra.IsAlgebraic K (C ⧸ z.asIdeal)]

section UniversalProperty

include h in
/-- The points of an algebra receiving a map from the representing algebra lie over `U`. -/
theorem range_maximalSpectrumComap_comp_subset (χ : B →ₐ[K] C) :
    Set.range (χ.comp φ).maximalSpectrumComap ⊆ U := by
  rw [AlgHom.maximalSpectrumComap_comp, Set.range_comp]
  exact (Set.image_subset_range _ _).trans h.range_maximalSpectrumComap_subset

variable (hC : P C)

include h hC in
/-- `K`-algebra maps from the representing algebra into a test algebra are determined by their
restrictions to `A`. -/
theorem algHom_ext {χ₁ χ₂ : B →ₐ[K] C} (hχ : χ₁.comp φ = χ₂.comp φ) : χ₁ = χ₂ :=
  (h.existsUnique_algHom hC _ (h.range_maximalSpectrumComap_comp_subset χ₂)).unique hχ rfl

variable (ψ : A →ₐ[K] C) (hψ : Set.range ψ.maximalSpectrumComap ⊆ U)

/-- The factorisation through the representing algebra of a `K`-algebra map `ψ : A → C` into a test
algebra whose points lie over `U`. -/
noncomputable def lift : B →ₐ[K] C :=
  (h.existsUnique_algHom hC ψ hψ).exists.choose

@[simp]
theorem lift_comp : (h.lift hC ψ hψ).comp φ = ψ :=
  (h.existsUnique_algHom hC ψ hψ).exists.choose_spec

@[simp]
theorem lift_apply (a : A) : h.lift hC ψ hψ (φ a) = ψ a :=
  DFunLike.congr_fun (h.lift_comp hC ψ hψ) a

/-- Every factorisation of `ψ` through `φ` is `IsSubdomainMap.lift`. -/
theorem eq_lift {χ : B →ₐ[K] C} (hχ : χ.comp φ = ψ) : χ = h.lift hC ψ hψ :=
  h.algHom_ext hC (hχ.trans (h.lift_comp hC ψ hψ).symm)

end UniversalProperty

section Points

variable [∀ x : MaximalSpectrum A, Algebra.IsAlgebraic K (A ⧸ x.asIdeal)]
  (hP : ∀ {C : Type u} [CommRing C] [Algebra K C] (I : Ideal C), P C → P (C ⧸ I)) (hA : P A)

/-- **Infinitesimal neighbourhoods of a subdomain.** If every maximal ideal of `A` containing the
ideal `I` is a point of `U`, then `φ` induces an isomorphism `A ⧸ I ≃ B ⧸ I B`. -/
noncomputable def quotientAlgEquiv {I : Ideal A}
    (hI : ∀ x : MaximalSpectrum A, I ≤ x.asIdeal → x ∈ U) :
    (A ⧸ I) ≃ₐ[K] B ⧸ I.map (φ : A →+* B) :=
  have := (Ideal.Quotient.mkₐ K I).isAlgebraic_quotient_of_surjective
    (Ideal.Quotient.mkₐ_surjective K I)
  have := (Ideal.Quotient.mkₐ K (I.map (φ : A →+* B))).isAlgebraic_quotient_of_surjective
    (Ideal.Quotient.mkₐ_surjective K _)
  -- The points of `A ⧸ I` lie over `U`, so the residue map factors through `B`.
  have hq : Set.range (Ideal.Quotient.mkₐ K I).maximalSpectrumComap ⊆ U := by
    rintro _ ⟨y, rfl⟩
    refine hI _ fun a ha ↦ ?_
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  φ.quotientMapAlgEquivOfLift I _ (h.lift_comp (hP I hA) _ hq) fun _ _ ↦
    h.algHom_ext (hP _ h.prop_target)

@[simp]
theorem quotientAlgEquiv_mk {I : Ideal A} (hI : ∀ x : MaximalSpectrum A, I ≤ x.asIdeal → x ∈ U)
    (a : A) :
    h.quotientAlgEquiv hP hA hI (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (I.map (φ : A →+* B)) (φ a) :=
  AlgHom.quotientMapAlgEquivOfLift_mk ..

/-- **Infinitesimal neighbourhoods of a point of a subdomain.** For `x ∈ U` and every `n`, the
representing map induces an isomorphism `A ⧸ 𝔪ₓⁿ ≃ B ⧸ 𝔪ₓⁿ B`. -/
noncomputable def quotientPowAlgEquiv {x : MaximalSpectrum A} (hx : x ∈ U) (n : ℕ) :
    (A ⧸ x.asIdeal ^ n) ≃ₐ[K] B ⧸ (x.asIdeal ^ n).map (φ : A →+* B) :=
  -- The only maximal ideal containing a power of `𝔪ₓ` is `𝔪ₓ`; no maximal ideal contains `𝔪ₓ⁰`.
  h.quotientAlgEquiv hP hA fun y hy ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | _
    · exact absurd (by simpa using hy) y.isMaximal.ne_top
    · rwa [← MaximalSpectrum.ext (x.isMaximal.eq_of_le y.isMaximal.ne_top
        (Ideal.IsPrime.le_of_pow_le hy))]

@[simp]
theorem quotientPowAlgEquiv_mk {x : MaximalSpectrum A} (hx : x ∈ U) (n : ℕ) (a : A) :
    h.quotientPowAlgEquiv hP hA hx n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (φ a) :=
  h.quotientAlgEquiv_mk hP hA _ a

include h hP hA in
/-- The extension `𝔪ₓ B` of the maximal ideal of a point `x ∈ U` is a maximal ideal of `B`. -/
theorem isMaximal_map {x : MaximalSpectrum A} (hx : x ∈ U) :
    (x.asIdeal.map (φ : A →+* B)).IsMaximal := by
  have e := (h.quotientAlgEquiv hP hA (I := x.asIdeal) fun y hy ↦ by
    rwa [← MaximalSpectrum.ext (x.isMaximal.eq_of_le y.isMaximal.ne_top hy)]).symm
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp x.isMaximal) e.toMulEquiv

include h hP hA in
/-- The extension `𝔪ₓ B` of the maximal ideal of a point `x ∈ U` contracts to `𝔪ₓ`. -/
theorem comap_map_of_mem {x : MaximalSpectrum A} (hx : x ∈ U) :
    (x.asIdeal.map (φ : A →+* B)).comap (φ : A →+* B) = x.asIdeal :=
  (x.isMaximal.eq_of_le (Ideal.comap_ne_top _ (h.isMaximal_map hP hA hx).ne_top)
    Ideal.le_comap_map).symm

include h hP hA in
/-- **Points of a subdomain.** Every maximal ideal of the representing algebra `B` is the extension
`𝔪ₓ B` of the point `x ∈ U` below it. -/
theorem map_maximalSpectrumComap_asIdeal (y : MaximalSpectrum B) :
    (φ.maximalSpectrumComap y).asIdeal.map (φ : A →+* B) = y.asIdeal :=
  (h.isMaximal_map hP hA (h.range_maximalSpectrumComap_subset ⟨y, rfl⟩)).eq_of_le
    y.isMaximal.ne_top
    (by simpa only [AlgHom.maximalSpectrumComap_asIdeal] using Ideal.map_comap_le)

include h hP hA in
/-- The map `Sp B → Sp A` induced by a representing map is injective. -/
theorem maximalSpectrumComap_injective : Function.Injective φ.maximalSpectrumComap :=
  fun y₁ y₂ hy ↦ MaximalSpectrum.ext <| by
    rw [← h.map_maximalSpectrumComap_asIdeal hP hA y₁, hy,
      h.map_maximalSpectrumComap_asIdeal hP hA y₂]

include h hP hA in
/-- The image of the map `Sp B → Sp A` induced by a representing map is the represented set. In
particular a representing map represents only one set. -/
theorem range_maximalSpectrumComap : Set.range φ.maximalSpectrumComap = U :=
  subset_antisymm h.range_maximalSpectrumComap_subset fun x hx ↦
    ⟨⟨x.asIdeal.map (φ : A →+* B), h.isMaximal_map hP hA hx⟩, MaximalSpectrum.ext <|
      (AlgHom.maximalSpectrumComap_asIdeal _ _).trans (h.comap_map_of_mem hP hA hx)⟩

/-- **The points of a subdomain**: the contraction of maximal ideals along a representing map
`φ : A → B` is a bijection `Sp B ≃ U`. -/
noncomputable def maximalSpectrumEquiv : MaximalSpectrum B ≃ U :=
  (Equiv.ofInjective _ (h.maximalSpectrumComap_injective hP hA)).trans
    (Set.equivOfEq (h.range_maximalSpectrumComap hP hA))

@[simp]
theorem coe_maximalSpectrumEquiv (y : MaximalSpectrum B) :
    (h.maximalSpectrumEquiv hP hA y : MaximalSpectrum A) = φ.maximalSpectrumComap y :=
  (rfl)

@[simp]
theorem maximalSpectrumEquiv_symm_apply_asIdeal (x : U) :
    ((h.maximalSpectrumEquiv hP hA).symm x).asIdeal =
      (x : MaximalSpectrum A).asIdeal.map (φ : A →+* B) := by
  obtain ⟨y, rfl⟩ := (h.maximalSpectrumEquiv hP hA).surjective x
  rw [Equiv.symm_apply_apply, coe_maximalSpectrumEquiv, h.map_maximalSpectrumComap_asIdeal hP hA]

include h hP hA in
/-- **A subdomain is nonempty exactly when its representing algebra is nonzero**, since `Sp B ≃ U`
and a ring has a maximal ideal exactly when it is nontrivial. -/
theorem nonempty_iff_nontrivial : U.Nonempty ↔ Nontrivial B := by
  rw [← Set.nonempty_coe_sort, ← (h.maximalSpectrumEquiv hP hA).nonempty_congr]
  exact ⟨fun ⟨y⟩ ↦ y.toPrimeSpectrum.nontrivial, fun _ ↦ inferInstance⟩

end Points

section Uniqueness

variable {B' : Type u} [CommRing B'] [Algebra K B']
  [∀ y : MaximalSpectrum B', Algebra.IsAlgebraic K (B' ⧸ y.asIdeal)] {φ' : A →ₐ[K] B'}
  (h' : IsSubdomainMap P φ' U)

/-- **Uniqueness of representing algebras.** Two representing algebras of the same set are
isomorphic, compatibly with the maps from `A`; by `IsSubdomainMap.algHom_ext`, the isomorphism is
unique. -/
noncomputable def algEquiv : B ≃ₐ[K] B' :=
  AlgEquiv.ofAlgHom (h.lift h'.prop_target φ' h'.range_maximalSpectrumComap_subset)
    (h'.lift h.prop_target φ h.range_maximalSpectrumComap_subset)
    (h'.algHom_ext h'.prop_target <| by
      rw [AlgHom.comp_assoc, lift_comp, lift_comp, AlgHom.id_comp])
    (h.algHom_ext h.prop_target <| by
      rw [AlgHom.comp_assoc, lift_comp, lift_comp, AlgHom.id_comp])

@[simp]
theorem algEquiv_apply (a : A) : h.algEquiv h' (φ a) = φ' a :=
  h.lift_apply h'.prop_target φ' h'.range_maximalSpectrumComap_subset a

include h in
/-- Composing a representing map with an isomorphism of its target onto another test algebra gives a
representing map of the same set. -/
theorem of_algEquiv (hB' : P B') (σ : B ≃ₐ[K] B') :
    IsSubdomainMap P ((σ : B →ₐ[K] B').comp φ) U where
  prop_target := hB'
  range_maximalSpectrumComap_subset := h.range_maximalSpectrumComap_comp_subset _
  existsUnique_algHom hC ψ hψ := by
    refine ⟨(h.lift hC ψ hψ).comp σ.symm, by ext; simp, fun χ hχ ↦ ?_⟩
    have hχσ : χ.comp σ = h.lift hC ψ hψ := h.eq_lift hC ψ hψ (by rwa [AlgHom.comp_assoc])
    ext b
    simp [← hχσ]

end Uniqueness

/-- The identity of a test algebra represents its whole maximal spectrum. -/
protected theorem id (hB : P B) : IsSubdomainMap P (AlgHom.id K B) Set.univ where
  prop_target := hB
  range_maximalSpectrumComap_subset := Set.subset_univ _
  existsUnique_algHom _ ψ _ := ⟨ψ, AlgHom.comp_id ψ, fun χ hχ ↦ (AlgHom.comp_id χ).symm.trans hχ⟩

/-- A map into the zero algebra represents the empty set. -/
theorem empty [Subsingleton B] (hB : P B) (φ : A →ₐ[K] B) : IsSubdomainMap P φ ∅ where
  prop_target := hB
  range_maximalSpectrumComap_subset := by
    rintro _ ⟨y, -⟩
    exact y.isMaximal.ne_top (Subsingleton.elim _ _)
  existsUnique_algHom {C} _ _ _ _ ψ hψ := by
    -- A test algebra without maximal ideals is the zero algebra.
    have : Subsingleton C := not_nontrivial_iff_subsingleton.mp fun _ ↦ by
      obtain ⟨M, hM⟩ := Ideal.exists_maximal C
      exact hψ ⟨⟨M, hM⟩, rfl⟩
    exact ⟨default, Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

include h in
/-- **Transitivity of subdomains.** If `φ : A → B` represents `U ⊆ Sp A` and `φ' : B → C` represents
`V ⊆ Sp B`, then `φ' ∘ φ` represents the image of `V` in `Sp A`. -/
theorem comp [∀ x : MaximalSpectrum A, Algebra.IsAlgebraic K (A ⧸ x.asIdeal)]
    (hP : ∀ {C : Type u} [CommRing C] [Algebra K C] (I : Ideal C), P C → P (C ⧸ I)) (hA : P A)
    {φ' : B →ₐ[K] C} {V : Set (MaximalSpectrum B)} (h' : IsSubdomainMap P φ' V) :
    IsSubdomainMap P (φ'.comp φ) (φ.maximalSpectrumComap '' V) where
  prop_target := h'.prop_target
  range_maximalSpectrumComap_subset := by
    rw [AlgHom.maximalSpectrumComap_comp, Set.range_comp]
    exact Set.image_mono h'.range_maximalSpectrumComap_subset
  existsUnique_algHom {D} _ _ _ hD ψ hψ := by
    have hψU : Set.range ψ.maximalSpectrumComap ⊆ U :=
      hψ.trans ((Set.image_subset_range _ _).trans h.range_maximalSpectrumComap_subset)
    -- The factorisation of `ψ` through `B` has its points over `V`, by injectivity of
    -- `Sp B → Sp A`.
    have hχ : Set.range (h.lift hD ψ hψU).maximalSpectrumComap ⊆ V := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨v, hv, hvz⟩ := hψ ⟨z, rfl⟩
      have hz := congr_fun (AlgHom.maximalSpectrumComap_comp φ (h.lift hD ψ hψU)) z
      rw [h.lift_comp] at hz
      rwa [← h.maximalSpectrumComap_injective hP hA (hvz.trans hz)]
    refine ⟨h'.lift hD _ hχ, by beta_reduce; rw [← AlgHom.comp_assoc, h'.lift_comp, h.lift_comp],
      fun θ hθ ↦ h'.eq_lift hD _ hχ (h.eq_lift hD ψ hψU ?_)⟩
    rwa [AlgHom.comp_assoc]

include h in
/-- If both a map and its composite with `χ` are representing maps, then `χ` represents the preimage
in the maximal spectrum of the first representing algebra. -/
theorem of_comp {χ : B →ₐ[K] C} {V : Set (MaximalSpectrum A)}
    (hχ : IsSubdomainMap P (χ.comp φ) V) :
    IsSubdomainMap P χ (φ.maximalSpectrumComap ⁻¹' V) where
  prop_target := hχ.prop_target
  range_maximalSpectrumComap_subset := by
    rintro _ ⟨z, rfl⟩
    have hz := hχ.range_maximalSpectrumComap_subset ⟨z, rfl⟩
    rwa [AlgHom.maximalSpectrumComap_comp] at hz
  existsUnique_algHom {D} _ _ _ hD ψ hψ := by
    have hψV : Set.range (ψ.comp φ).maximalSpectrumComap ⊆ V := by
      rw [AlgHom.maximalSpectrumComap_comp, Set.range_comp]
      exact Set.image_subset_iff.mpr hψ
    obtain ⟨δ, hδ, huniq⟩ := hχ.existsUnique_algHom hD (ψ.comp φ) hψV
    refine ⟨δ, h.algHom_ext hD ?_, fun δ' hδ' ↦ huniq δ' ?_⟩
    · simpa only [AlgHom.comp_assoc] using hδ
    · simpa only [AlgHom.comp_assoc] using
        congrArg (fun f : B →ₐ[K] D ↦ f.comp φ) hδ'

include h in
/-- **Subdomains of subdomains.** If `φ : A → B` represents `U ⊆ Sp A` and `φ' : B → C` represents
the inverse image of `V ⊆ Sp A` in `Sp B`, then `φ' ∘ φ` represents `U ∩ V`. Unlike
`TauCeti.IsSubdomainMap.comp`, this needs no assumption on `A` or on quotients of test algebras. -/
theorem comp_preimage {φ' : B →ₐ[K] C} {V : Set (MaximalSpectrum A)}
    (h' : IsSubdomainMap P φ' (φ.maximalSpectrumComap ⁻¹' V)) :
    IsSubdomainMap P (φ'.comp φ) (U ∩ V) where
  prop_target := h'.prop_target
  range_maximalSpectrumComap_subset := by
    rintro _ ⟨z, rfl⟩
    refine ⟨h.range_maximalSpectrumComap_comp_subset φ' ⟨z, rfl⟩, ?_⟩
    rw [AlgHom.maximalSpectrumComap_comp]
    exact h'.range_maximalSpectrumComap_subset ⟨z, rfl⟩
  existsUnique_algHom {D} _ _ _ hD ψ hψ := by
    have hψU : Set.range ψ.maximalSpectrumComap ⊆ U := hψ.trans Set.inter_subset_left
    -- The factorisation of `ψ` through `B` has its points over the inverse image of `V`.
    have hβ : Set.range (h.lift hD ψ hψU).maximalSpectrumComap ⊆ φ.maximalSpectrumComap ⁻¹' V := by
      rintro _ ⟨z, rfl⟩
      have hz : (ψ.maximalSpectrumComap z) ∈ V := (hψ ⟨z, rfl⟩).2
      rwa [← h.lift_comp hD ψ hψU, AlgHom.maximalSpectrumComap_comp] at hz
    refine ⟨h'.lift hD _ hβ, by simp only [← AlgHom.comp_assoc, lift_comp],
      fun γ (hγ : γ.comp (φ'.comp φ) = ψ) ↦ ?_⟩
    -- A factorisation `γ` of `ψ` through `φ' ∘ φ` restricts to the factorisation through `φ`.
    exact h'.eq_lift hD _ hβ (h.eq_lift hD ψ hψU ((AlgHom.comp_assoc γ φ' φ).trans hγ))

include h in
/-- **Inverse images of subdomains along a pushout square.** Let `φ : A → B` represent `U ⊆ Sp A`
among the algebras satisfying `P`, and let `χ ∘ φ = θ ∘ ψ` be a commutative square of `K`-algebra
maps, with `D` satisfying `P`, which is a pushout for maps into test algebras: two maps
`β : B → E` and `γ : C → E` into a test algebra with `β ∘ φ = γ ∘ ψ` factor through exactly one map
`D → E`. Then `θ : C → D` represents the inverse image of `U` under `Sp C → Sp A`. The algebra `C`
need not satisfy `P`. -/
theorem preimage {D : Type u} [CommRing D] [Algebra K D]
    [∀ z : MaximalSpectrum D, Algebra.IsAlgebraic K (D ⧸ z.asIdeal)] (hD : P D)
    {ψ : A →ₐ[K] C} {χ : B →ₐ[K] D} {θ : C →ₐ[K] D} (hsq : χ.comp φ = θ.comp ψ)
    (hpush : ∀ {E : Type u} [CommRing E] [Algebra K E]
      [∀ z : MaximalSpectrum E, Algebra.IsAlgebraic K (E ⧸ z.asIdeal)], P E →
      ∀ (β : B →ₐ[K] E) (γ : C →ₐ[K] E), β.comp φ = γ.comp ψ →
        ∃! δ : D →ₐ[K] E, δ.comp χ = β ∧ δ.comp θ = γ) :
    IsSubdomainMap P θ (ψ.maximalSpectrumComap ⁻¹' U) where
  prop_target := hD
  range_maximalSpectrumComap_subset := by
    rintro _ ⟨z, rfl⟩
    have hz := h.range_maximalSpectrumComap_comp_subset χ ⟨z, rfl⟩
    rwa [hsq, AlgHom.maximalSpectrumComap_comp] at hz
  existsUnique_algHom {E} _ _ _ hE γ hγ := by
    -- The points of `E` lie over `U`, so `γ ∘ ψ` factors through `φ`.
    have hγU : Set.range (γ.comp ψ).maximalSpectrumComap ⊆ U := by
      rw [AlgHom.maximalSpectrumComap_comp, Set.range_comp]
      exact Set.image_subset_iff.mpr hγ
    obtain ⟨δ, ⟨-, hδθ⟩, huniq⟩ :=
      hpush hE (h.lift hE (γ.comp ψ) hγU) γ (h.lift_comp hE (γ.comp ψ) hγU)
    -- A map `δ' : D → E` with `δ' ∘ θ = γ` restricts along `χ` to the factorisation of `γ ∘ ψ`.
    refine ⟨δ, hδθ, fun δ' hδ' ↦ huniq δ' ⟨h.eq_lift hE (γ.comp ψ) hγU ?_, hδ'⟩⟩
    rw [AlgHom.comp_assoc, hsq, ← AlgHom.comp_assoc, hδ']

end IsSubdomainMap

end TauCeti
