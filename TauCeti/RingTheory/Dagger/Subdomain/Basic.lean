/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.DaggerAlgebra.MaximalSpectrum
public import TauCeti.RingTheory.Spectrum.Maximal.Topology

/-!
# Affinoid subdomains of dagger algebras

Let `A` be a dagger algebra over a complete nonarchimedean field `K`, with classical spectrum
`Sp A = MaximalSpectrum A`. A `K`-algebra map `φ : A → B` into a dagger algebra *represents* a set
`U ⊆ Sp A` as an affinoid subdomain (`TauCeti.Dagger.IsAffinoidSubdomainMap φ U`) if the induced
map `Sp B → Sp A` takes values in `U`, and every `K`-algebra map `ψ : A → C` into a dagger algebra
for which `Sp C → Sp A` takes values in `U` factors uniquely through `φ`. This is the notion of
affinoid subdomain of rigid geometry (`TauCeti.IsAffinoidSubdomainMap`) with the universal property
taken among dagger algebras instead of affinoid algebras. The two notions are different universal
properties, and the dagger one is the one whose representing algebras are the rings of
overconvergent functions `O_X(U)` from which the structure sheaf of an affinoid dagger space is
built. As for affinoid algebras, the predicate is algebraic: no norm on `A`, `B` or the test
algebras is chosen, and no continuity is imposed. The test algebras range over the universe of `A`
and `B`.

The classical points of `B` lie over those of `A` through the map
`AlgHom.daggerMaximalSpectrumComap φ : Sp B → Sp A` contracting maximal ideals along `φ`.

The universal property alone determines the points and the infinitesimal neighbourhoods of `U`.
Since quotients of dagger algebras are dagger algebras, the quotient `A ⧸ I` is a test algebra
whenever every maximal ideal containing `I` lies in `U`.

* If every maximal ideal containing an ideal `I` of `A` lies in `U`, then `A ⧸ I → B ⧸ I B` is an
  isomorphism. In particular `A ⧸ 𝔪ₓⁿ ≃ B ⧸ 𝔪ₓⁿ B` for every `x ∈ U` and every `n`.
* The maximal ideals of `B` are exactly the extensions `𝔪ₓ B` for `x ∈ U`, so `Sp B → Sp A` is a
  bijection onto `U`. In particular the represented set is determined by `φ`.

The representing map is unique up to unique isomorphism, the identity represents `Sp A`, every map
to the zero algebra represents the empty set, for every idempotent `e ∈ A` the quotient
`A ⧸ (1 - e)` represents the clopen Zariski subset `D(e)`, and representing maps compose: if `φ`
represents `U` and `φ' : B → C` represents `V ⊆ Sp B`, then `φ' ∘ φ` represents the image of `V`
in `Sp A`.

## Main definitions

* `TauCeti.Dagger.IsAffinoidSubdomainMap φ U`: `φ : A → B` represents `U` as an affinoid
  subdomain.
* `TauCeti.Dagger.IsAffinoidSubdomainMap.lift`: the factorisation through `φ` of a map whose
  classical points lie over `U`.
* `TauCeti.Dagger.IsAffinoidSubdomainMap.quotientAlgEquiv`: the isomorphism `A ⧸ I ≃ B ⧸ I B`.
* `TauCeti.Dagger.IsAffinoidSubdomainMap.maximalSpectrumEquiv`: the bijection `Sp B ≃ U`.
* `TauCeti.Dagger.IsAffinoidSubdomainMap.algEquiv`: the isomorphism between two representing
  algebras.

## Main results

* `TauCeti.Dagger.IsAffinoidSubdomainMap.algHom_ext`: maps out of `B` are determined on `A`.
* `TauCeti.Dagger.IsAffinoidSubdomainMap.isMaximal_map`: `𝔪ₓ B` is maximal for `x ∈ U`.
* `TauCeti.Dagger.IsAffinoidSubdomainMap.range_daggerMaximalSpectrumComap`: the image of
  `Sp B → Sp A` is `U`, and
  `TauCeti.Dagger.IsAffinoidSubdomainMap.daggerMaximalSpectrumComap_injective`: `Sp B → Sp A` is
  injective.
* `TauCeti.Dagger.IsAffinoidSubdomainMap.id`,
  `TauCeti.Dagger.IsAffinoidSubdomainMap.of_subsingleton` and
  `TauCeti.Dagger.IsAffinoidSubdomainMap.quotient_one_sub_of_isIdempotentElem`: `Sp A`, the
  empty set and the clopen sets `D(e)` are affinoid subdomains.
* `TauCeti.Dagger.IsAffinoidSubdomainMap.comp`: transitivity of affinoid subdomains, and
  `TauCeti.Dagger.IsAffinoidSubdomainMap.of_comp`: its converse for a map already known to
  represent a subdomain.

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §2, 2.1.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §7.2.2, for the
  same arguments over affinoid algebras.
-/

public section

namespace TauCeti.Dagger

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]

/-- **Affinoid subdomains of a dagger algebra.** The `K`-algebra map `φ : A → B` into a dagger
algebra represents the set `U` of classical points of `A` as an affinoid subdomain: every classical
point of `B` lies over a point of `U`, and every `K`-algebra map `ψ : A → C` into a dagger algebra
whose classical points all lie over `U` factors uniquely through `φ`. No continuity is imposed, and
the test algebras `C` range over the universe of `A` and `B`. -/
structure IsAffinoidSubdomainMap (φ : A →ₐ[K] B) (U : Set (MaximalSpectrum A)) : Prop where
  /-- Every classical point of the representing algebra lies over a point of `U`. -/
  range_daggerMaximalSpectrumComap_subset : Set.range φ.daggerMaximalSpectrumComap ⊆ U
  /-- The universal property: maps whose classical points lie over `U` factor uniquely. -/
  existsUnique_algHom {C : Type u} [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]
    (ψ : A →ₐ[K] C) (hψ : Set.range ψ.daggerMaximalSpectrumComap ⊆ U) :
    ∃! χ : B →ₐ[K] C, χ.comp φ = ψ

namespace IsAffinoidSubdomainMap

variable {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} (h : IsAffinoidSubdomainMap φ U)
  {C : Type u} [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]

section UniversalProperty

include h in
/-- The classical points of a dagger algebra receiving a map from `B` lie over `U`. -/
theorem range_daggerMaximalSpectrumComap_comp_subset (χ : B →ₐ[K] C) :
    Set.range (χ.comp φ).daggerMaximalSpectrumComap ⊆ U := by
  rw [AlgHom.daggerMaximalSpectrumComap_comp, Set.range_comp]
  exact (Set.image_subset_range _ _).trans h.range_daggerMaximalSpectrumComap_subset

include h in
/-- `K`-algebra maps from the representing algebra into a dagger algebra are determined by their
restrictions to `A`. -/
theorem algHom_ext {χ₁ χ₂ : B →ₐ[K] C} (hχ : χ₁.comp φ = χ₂.comp φ) : χ₁ = χ₂ :=
  (h.existsUnique_algHom _ (h.range_daggerMaximalSpectrumComap_comp_subset χ₂)).unique hχ rfl

variable (ψ : A →ₐ[K] C) (hψ : Set.range ψ.daggerMaximalSpectrumComap ⊆ U)

/-- The factorisation through the representing algebra of a `K`-algebra map `ψ : A → C` into a
dagger algebra whose classical points lie over `U`. -/
noncomputable def lift : B →ₐ[K] C :=
  (h.existsUnique_algHom ψ hψ).exists.choose

@[simp]
theorem lift_comp : (h.lift ψ hψ).comp φ = ψ :=
  (h.existsUnique_algHom ψ hψ).exists.choose_spec

@[simp]
theorem lift_apply (a : A) : h.lift ψ hψ (φ a) = ψ a :=
  DFunLike.congr_fun (h.lift_comp ψ hψ) a

/-- Every factorisation of `ψ` through `φ` is `TauCeti.Dagger.IsAffinoidSubdomainMap.lift`. -/
theorem eq_lift {χ : B →ₐ[K] C} (hχ : χ.comp φ = ψ) : χ = h.lift ψ hψ :=
  h.algHom_ext (hχ.trans (h.lift_comp ψ hψ).symm)

end UniversalProperty

section Points

variable [IsDaggerAlgebra K A]

/-- **Infinitesimal neighbourhoods of an affinoid subdomain.** If every maximal ideal of `A`
containing the ideal `I` is a point of `U`, then `φ` induces an isomorphism `A ⧸ I ≃ B ⧸ I B`. -/
noncomputable def quotientAlgEquiv {I : Ideal A}
    (hI : ∀ x : MaximalSpectrum A, I ≤ x.asIdeal → x ∈ U) : (A ⧸ I) ≃ₐ[K] B ⧸ I.map φ :=
  -- The classical points of `A ⧸ I` lie over `U`, so the residue map factors through `B`.
  have hq : Set.range (Ideal.Quotient.mkₐ K I).daggerMaximalSpectrumComap ⊆ U := by
    rintro _ ⟨y, rfl⟩
    refine hI _ fun a ha ↦ ?_
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  let χ := h.lift _ hq
  have hχ (b : B) (hb : b ∈ I.map φ) : χ b = 0 := by
    refine (Ideal.map_le_iff_le_comap.mpr (fun a ha ↦ ?_) hb : b ∈ RingHom.ker χ)
    simp [χ, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  AlgEquiv.ofAlgHom (Ideal.quotientMapₐ _ φ Ideal.le_comap_map) (Ideal.Quotient.liftₐ _ χ hχ)
    (by
      -- Both composites `B → B ⧸ I B` restrict along `φ` to the residue map of `φ`.
      refine Ideal.Quotient.algHom_ext K (h.algHom_ext ?_)
      simp only [AlgHom.comp_assoc, AlgHom.id_comp]
      rw [← AlgHom.comp_assoc (Ideal.Quotient.liftₐ _ χ hχ), Ideal.Quotient.liftₐ_comp, h.lift_comp,
        Ideal.quotient_map_comp_mkₐ])
    (Ideal.Quotient.algHom_ext K <| by
      rw [AlgHom.comp_assoc, Ideal.quotient_map_comp_mkₐ, ← AlgHom.comp_assoc,
        Ideal.Quotient.liftₐ_comp, h.lift_comp, AlgHom.id_comp])

@[simp]
theorem quotientAlgEquiv_mk {I : Ideal A} (hI : ∀ x : MaximalSpectrum A, I ≤ x.asIdeal → x ∈ U)
    (a : A) :
    h.quotientAlgEquiv hI (Ideal.Quotient.mk I a) = Ideal.Quotient.mk (I.map φ) (φ a) :=
  (rfl)

/-- **Infinitesimal neighbourhoods of a point of an affinoid subdomain.** For `x ∈ U` and every
`n`, the representing map induces an isomorphism `A ⧸ 𝔪ₓⁿ ≃ B ⧸ 𝔪ₓⁿ B`. -/
noncomputable def quotientPowAlgEquiv {x : MaximalSpectrum A} (hx : x ∈ U) (n : ℕ) :
    (A ⧸ x.asIdeal ^ n) ≃ₐ[K] B ⧸ (x.asIdeal ^ n).map φ :=
  -- The only maximal ideal containing a power of `𝔪ₓ` is `𝔪ₓ`; no maximal ideal contains `𝔪ₓ⁰`.
  h.quotientAlgEquiv fun y hy ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | _
    · exact absurd (by simpa using hy) y.isMaximal.ne_top
    · rwa [← MaximalSpectrum.ext (x.isMaximal.eq_of_le y.isMaximal.ne_top
        (Ideal.IsPrime.le_of_pow_le hy))]

@[simp]
theorem quotientPowAlgEquiv_mk {x : MaximalSpectrum A} (hx : x ∈ U) (n : ℕ) (a : A) :
    h.quotientPowAlgEquiv hx n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (φ a) :=
  (rfl)

include h in
/-- The extension `𝔪ₓ B` of the maximal ideal of a point `x ∈ U` is a maximal ideal of `B`. -/
theorem isMaximal_map {x : MaximalSpectrum A} (hx : x ∈ U) : (x.asIdeal.map φ).IsMaximal := by
  have e := (h.quotientAlgEquiv (I := x.asIdeal) fun y hy ↦ by
    rwa [← MaximalSpectrum.ext (x.isMaximal.eq_of_le y.isMaximal.ne_top hy)]).symm
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp x.isMaximal) e.toMulEquiv

include h in
/-- The extension `𝔪ₓ B` of the maximal ideal of a point `x ∈ U` contracts to `𝔪ₓ`. -/
theorem comap_map_of_mem {x : MaximalSpectrum A} (hx : x ∈ U) :
    (x.asIdeal.map φ).comap φ = x.asIdeal :=
  (x.isMaximal.eq_of_le (Ideal.comap_ne_top _ (h.isMaximal_map hx).ne_top)
    Ideal.le_comap_map).symm

include h in
/-- **Classical points of an affinoid subdomain.** Every maximal ideal of the representing algebra
`B` is the extension `𝔪ₓ B` of the point `x ∈ U` below it. -/
theorem map_daggerMaximalSpectrumComap_asIdeal (y : MaximalSpectrum B) :
    (φ.daggerMaximalSpectrumComap y).asIdeal.map φ = y.asIdeal :=
  (h.isMaximal_map (h.range_daggerMaximalSpectrumComap_subset ⟨y, rfl⟩)).eq_of_le
    y.isMaximal.ne_top
    (by simpa only [AlgHom.daggerMaximalSpectrumComap_asIdeal] using Ideal.map_comap_le)

include h in
/-- The map `Sp B → Sp A` induced by a representing map is injective. -/
theorem daggerMaximalSpectrumComap_injective :
    Function.Injective φ.daggerMaximalSpectrumComap := fun y₁ y₂ hy ↦
  MaximalSpectrum.ext <| by
    rw [← h.map_daggerMaximalSpectrumComap_asIdeal y₁, hy,
      h.map_daggerMaximalSpectrumComap_asIdeal y₂]

include h in
/-- The image of the map `Sp B → Sp A` induced by a representing map is the represented set. In
particular a representing map represents only one set. -/
theorem range_daggerMaximalSpectrumComap : Set.range φ.daggerMaximalSpectrumComap = U :=
  subset_antisymm h.range_daggerMaximalSpectrumComap_subset fun x hx ↦
    ⟨⟨x.asIdeal.map φ, h.isMaximal_map hx⟩,
      MaximalSpectrum.ext <|
        (AlgHom.daggerMaximalSpectrumComap_asIdeal _ _).trans (h.comap_map_of_mem hx)⟩

/-- **The classical points of an affinoid subdomain**: the contraction of maximal ideals along a
representing map `φ : A → B` is a bijection `Sp B ≃ U`. -/
noncomputable def maximalSpectrumEquiv : MaximalSpectrum B ≃ U :=
  (Equiv.ofInjective _ h.daggerMaximalSpectrumComap_injective).trans
    (Set.equivOfEq h.range_daggerMaximalSpectrumComap)

@[simp]
theorem coe_maximalSpectrumEquiv (y : MaximalSpectrum B) :
    (h.maximalSpectrumEquiv y : MaximalSpectrum A) = φ.daggerMaximalSpectrumComap y :=
  (rfl)

@[simp]
theorem maximalSpectrumEquiv_symm_apply_asIdeal (x : U) :
    (h.maximalSpectrumEquiv.symm x).asIdeal = (x : MaximalSpectrum A).asIdeal.map φ := by
  obtain ⟨y, rfl⟩ := h.maximalSpectrumEquiv.surjective x
  rw [Equiv.symm_apply_apply, coe_maximalSpectrumEquiv, h.map_daggerMaximalSpectrumComap_asIdeal]

include h in
/-- **An affinoid subdomain is nonempty exactly when its representing algebra is nonzero**, since
`Sp B ≃ U` and a ring has a maximal ideal exactly when it is nontrivial. -/
theorem nonempty_iff_nontrivial : U.Nonempty ↔ Nontrivial B := by
  rw [← Set.nonempty_coe_sort, ← h.maximalSpectrumEquiv.nonempty_congr]
  exact ⟨fun ⟨y⟩ ↦ y.toPrimeSpectrum.nontrivial, fun _ ↦ inferInstance⟩

end Points

section Uniqueness

variable {B' : Type u} [CommRing B'] [Algebra K B'] [IsDaggerAlgebra K B'] {φ' : A →ₐ[K] B'}
  (h' : IsAffinoidSubdomainMap φ' U)

/-- **Uniqueness of representing algebras.** Two representing algebras of the same set are
isomorphic, compatibly with the maps from `A`; by
`TauCeti.Dagger.IsAffinoidSubdomainMap.algHom_ext`, the isomorphism is unique. -/
noncomputable def algEquiv : B ≃ₐ[K] B' :=
  AlgEquiv.ofAlgHom (h.lift φ' h'.range_daggerMaximalSpectrumComap_subset)
    (h'.lift φ h.range_daggerMaximalSpectrumComap_subset)
    (h'.algHom_ext <| by rw [AlgHom.comp_assoc, lift_comp, lift_comp, AlgHom.id_comp])
    (h.algHom_ext <| by rw [AlgHom.comp_assoc, lift_comp, lift_comp, AlgHom.id_comp])

@[simp]
theorem algEquiv_apply (a : A) : h.algEquiv h' (φ a) = φ' a :=
  h.lift_apply φ' h'.range_daggerMaximalSpectrumComap_subset a

end Uniqueness

/-- The identity represents the whole classical spectrum of a dagger algebra. -/
protected theorem id : IsAffinoidSubdomainMap (AlgHom.id K B) Set.univ where
  range_daggerMaximalSpectrumComap_subset := Set.subset_univ _
  existsUnique_algHom ψ _ := ⟨ψ, AlgHom.comp_id ψ, fun χ hχ ↦ (AlgHom.comp_id χ).symm.trans hχ⟩

/-- Every map to the zero algebra represents the empty set of classical points. -/
theorem of_subsingleton [Subsingleton B] (φ : A →ₐ[K] B) : IsAffinoidSubdomainMap φ ∅ where
  range_daggerMaximalSpectrumComap_subset := by
    rintro _ ⟨y, -⟩
    exact y.isMaximal.ne_top (Subsingleton.elim _ _)
  existsUnique_algHom {C} _ _ _ ψ hψ := by
    -- A dagger algebra without classical points is the zero algebra.
    have : Subsingleton C := not_nontrivial_iff_subsingleton.mp fun _ ↦ by
      obtain ⟨M, hM⟩ := Ideal.exists_maximal C
      exact hψ ⟨⟨M, hM⟩, rfl⟩
    exact ⟨default, Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- For an idempotent `e ∈ A`, the quotient map `A →ₐ[K] A ⧸ Ideal.span {1 - e}` represents the
clopen Zariski subset `MaximalSpectrum.basicOpen e` as an affinoid subdomain. -/
theorem quotient_one_sub_of_isIdempotentElem [IsDaggerAlgebra K A] {e : A}
    (he : IsIdempotentElem e) :
    IsAffinoidSubdomainMap (Ideal.Quotient.mkₐ K (Ideal.span {1 - e}))
      (MaximalSpectrum.basicOpen e : Set (MaximalSpectrum A)) where
  range_daggerMaximalSpectrumComap_subset := by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, MaximalSpectrum.mem_basicOpen,
      AlgHom.daggerMaximalSpectrumComap_asIdeal]
    intro he_mem
    have h1_sub : 1 - e ∈ y.asIdeal.comap (Ideal.Quotient.mkₐ K (Ideal.span {1 - e})) := by
      rw [Ideal.mem_comap, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
      exact y.asIdeal.zero_mem
    exact (Ideal.comap_isMaximal_of_isDaggerAlgebra _ y.asIdeal).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by simpa only [add_sub_cancel] using add_mem he_mem h1_sub))
  existsUnique_algHom {C} _ _ _ ψ hψ := by
    -- `ψ e` lies in no maximal ideal of `C`, so it is a unit, and `ψ (1 - e) = 0`.
    have hunit : IsUnit (ψ e) := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hne)
      have hx : ψ.daggerMaximalSpectrumComap ⟨m, hm⟩ ∈ MaximalSpectrum.basicOpen e :=
        hψ ⟨⟨m, hm⟩, rfl⟩
      rw [MaximalSpectrum.mem_basicOpen, AlgHom.daggerMaximalSpectrumComap_asIdeal,
        Ideal.mem_comap] at hx
      exact hx (hle (Ideal.subset_span (Set.mem_singleton _)))
    have hzero : ψ (1 - e) = 0 := hunit.mul_right_eq_zero.mp <| by
      rw [← map_mul, mul_sub, mul_one, he.eq, sub_self, map_zero]
    have hker : ∀ a ∈ Ideal.span ({1 - e} : Set A), ψ a = 0 := by
      rintro a ha; obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha; simp [hzero]
    exact ⟨Ideal.Quotient.liftₐ _ ψ hker, Ideal.Quotient.liftₐ_comp _ ψ hker,
      fun χ hχ ↦ Ideal.Quotient.algHom_ext K (hχ.trans (Ideal.Quotient.liftₐ_comp _ ψ hker).symm)⟩

include h in
/-- **Transitivity of affinoid subdomains.** If `φ : A → B` represents `U ⊆ Sp A` and
`φ' : B → C` represents `V ⊆ Sp B`, then `φ' ∘ φ` represents the image of `V` in `Sp A`. -/
theorem comp [IsDaggerAlgebra K A] {φ' : B →ₐ[K] C} {V : Set (MaximalSpectrum B)}
    (h' : IsAffinoidSubdomainMap φ' V) :
    IsAffinoidSubdomainMap (φ'.comp φ) (φ.daggerMaximalSpectrumComap '' V) where
  range_daggerMaximalSpectrumComap_subset := by
    rw [AlgHom.daggerMaximalSpectrumComap_comp, Set.range_comp]
    exact Set.image_mono h'.range_daggerMaximalSpectrumComap_subset
  existsUnique_algHom {D} _ _ _ ψ hψ := by
    have hψU : Set.range ψ.daggerMaximalSpectrumComap ⊆ U :=
      hψ.trans ((Set.image_subset_range _ _).trans h.range_daggerMaximalSpectrumComap_subset)
    -- The factorisation of `ψ` through `B` has its classical points over `V`, by injectivity of
    -- `Sp B → Sp A`.
    have hχ : Set.range (h.lift ψ hψU).daggerMaximalSpectrumComap ⊆ V := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨v, hv, hvz⟩ := hψ ⟨z, rfl⟩
      have hz := congr_fun (AlgHom.daggerMaximalSpectrumComap_comp φ (h.lift ψ hψU)) z
      rw [h.lift_comp] at hz
      rwa [← h.daggerMaximalSpectrumComap_injective (hvz.trans hz)]
    refine ⟨h'.lift _ hχ, by beta_reduce; rw [← AlgHom.comp_assoc, h'.lift_comp, h.lift_comp],
      fun θ hθ ↦ h'.eq_lift _ hχ (h.eq_lift ψ hψU ?_)⟩
    rwa [AlgHom.comp_assoc]

include h in
/-- If both a map and its composite represent affinoid subdomains, the second map represents
an affinoid subdomain of the first coordinate algebra, with the expected underlying set. -/
theorem of_comp {χ : B →ₐ[K] C} {V : Set (MaximalSpectrum A)}
    (hχ : IsAffinoidSubdomainMap (χ.comp φ) V) :
    IsAffinoidSubdomainMap χ (φ.daggerMaximalSpectrumComap ⁻¹' V) where
  range_daggerMaximalSpectrumComap_subset := by
    rintro _ ⟨z, rfl⟩
    have hz := hχ.range_daggerMaximalSpectrumComap_subset ⟨z, rfl⟩
    rwa [AlgHom.daggerMaximalSpectrumComap_comp] at hz
  existsUnique_algHom {D} _ _ _ ψ hψ := by
    have hψV : Set.range (ψ.comp φ).daggerMaximalSpectrumComap ⊆ V := by
      rw [AlgHom.daggerMaximalSpectrumComap_comp, Set.range_comp]
      exact Set.image_subset_iff.mpr hψ
    obtain ⟨δ, hδ, huniq⟩ := hχ.existsUnique_algHom (ψ.comp φ) hψV
    refine ⟨δ, h.algHom_ext ?_, fun δ' hδ' ↦ huniq δ' ?_⟩
    · simpa only [AlgHom.comp_assoc] using hδ
    · simpa only [AlgHom.comp_assoc] using
        congrArg (fun f : B →ₐ[K] D ↦ f.comp φ) hδ'

end IsAffinoidSubdomainMap

end TauCeti.Dagger
