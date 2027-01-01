/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.DaggerAlgebra.Completion
public import TauCeti.RingTheory.Dagger.SupSeminorm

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
they are contractions of maximal ideals of the affinoid completion of `B`; this gives the map
`TauCeti.Dagger.maximalSpectrumComap φ : Sp B → Sp A`, which preserves absolute values at points.

The universal property alone determines the points and the infinitesimal neighbourhoods of `U`.
Quotients of dagger algebras are dagger algebras, so the universal property applies to the test
algebras `A ⧸ I`.

* If every maximal ideal containing an ideal `I` of `A` lies in `U`, then `A ⧸ I → B ⧸ I B` is an
  isomorphism. In particular `A ⧸ 𝔪ₓⁿ ≃ B ⧸ 𝔪ₓⁿ B` for every `x ∈ U` and every `n`.
* The maximal ideals of `B` are exactly the extensions `𝔪ₓ B` for `x ∈ U`, so `Sp B → Sp A` is a
  bijection onto `U`. In particular the represented set is determined by `φ`.

The representing map is unique up to unique isomorphism, the identity represents `Sp A`, the zero
quotient represents the empty set, and representing maps compose: if `φ` represents `U` and
`φ' : B → C` represents `V ⊆ Sp B`, then `φ' ∘ φ` represents the image of `V` in `Sp A`.

## Main definitions

* `TauCeti.Dagger.maximalSpectrumComap φ`: the map `Sp B → Sp A` induced by an algebra map
  `φ : A → B` into a dagger algebra.
* `TauCeti.Dagger.IsDaggerSubdomainMap φ U`: `φ : A → B` represents `U` as an affinoid subdomain
  among dagger algebras.
* `TauCeti.Dagger.IsDaggerSubdomainMap.lift`: the factorisation through `φ` of a map whose classical
  points lie over `U`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.quotientAlgEquiv`: the isomorphism `A ⧸ I ≃ B ⧸ I B`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.maximalSpectrumEquiv`: the bijection `Sp B ≃ U`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.algEquiv`: the isomorphism between two representing
  algebras.

## Main results

* `TauCeti.Dagger.IsDaggerAlgebra.comap_isMaximal`: algebra maps into dagger algebras contract
  maximal ideals to maximal ideals.
* `TauCeti.Dagger.pointNorm_maximalSpectrumComap`: `|a(φ⋆y)| = |φ a (y)|`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.algHom_ext`: maps out of `B` into dagger algebras are
  determined on `A`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.isMaximal_map`: `𝔪ₓ B` is maximal for `x ∈ U`.
* `TauCeti.Dagger.IsDaggerSubdomainMap.map_maximalSpectrumComap_asIdeal`: every maximal ideal of
  `B` is the extension of the point of `U` below it.
* `TauCeti.Dagger.IsDaggerSubdomainMap.range_maximalSpectrumComap`: the image of `Sp B → Sp A` is
  `U`, and `TauCeti.Dagger.IsDaggerSubdomainMap.maximalSpectrumComap_injective`: `Sp B → Sp A` is
  injective.
* `TauCeti.Dagger.IsDaggerSubdomainMap.comp`: transitivity of affinoid subdomains.

Rational domains are affinoid subdomains, represented by the rational localisation
(`TauCeti.Dagger.RationalLocalization.isDaggerSubdomainMap`).

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §2.1.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §7.2.2 (the
  affinoid statements).

The definition and the arguments for the points, uniqueness and transitivity adapt the affinoid
subdomains `TauCeti.IsAffinoidSubdomainMap` of `TauCeti.RingTheory.Affinoid.Subdomain.Basic`.
-/

public section

namespace TauCeti.Dagger

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

section MaximalSpectrumComap

variable {A : Type*} [CommRing A] [Algebra K A] {B : Type*} [CommRing B] [Algebra K B]
  [IsDaggerAlgebra K B]

/-- An algebra map into a dagger algebra contracts a maximal ideal to a maximal ideal. The source
algebra need not be a dagger algebra. -/
theorem IsDaggerAlgebra.comap_isMaximal (φ : A →ₐ[K] B) (m : Ideal B) [m.IsMaximal] :
    (m.comap (φ : A →+* B)).IsMaximal := by
  -- `m` is the contraction of a maximal ideal of the affinoid completion of `B`.
  obtain ⟨m', ⟨hm', rfl⟩, -⟩ := completion_existsUnique_isMaximal_comap K m
  rw [Ideal.comap_comapₐ]
  exact isAffinoidAlgebra_completion.comap_isMaximal _ m'

/-- The contravariant map on maximal spectra induced by an algebra map into a dagger algebra. -/
def maximalSpectrumComap (φ : A →ₐ[K] B) : MaximalSpectrum B → MaximalSpectrum A :=
  fun y ↦ ⟨y.asIdeal.comap (φ : A →+* B), IsDaggerAlgebra.comap_isMaximal φ y.asIdeal⟩

@[simp]
theorem maximalSpectrumComap_asIdeal (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    (maximalSpectrumComap φ y).asIdeal = y.asIdeal.comap (φ : A →+* B) :=
  (rfl)

@[simp]
theorem maximalSpectrumComap_id : maximalSpectrumComap (AlgHom.id K B) = id :=
  funext fun y ↦ MaximalSpectrum.ext (Ideal.comap_id y.asIdeal)

@[simp]
theorem maximalSpectrumComap_comp {C : Type*} [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]
    (φ : A →ₐ[K] B) (χ : B →ₐ[K] C) :
    maximalSpectrumComap (χ.comp φ) = maximalSpectrumComap φ ∘ maximalSpectrumComap χ :=
  funext fun _ ↦ MaximalSpectrum.ext (Ideal.comap_comapₐ φ χ).symm

/-- The absolute value at a classical point is unchanged by pulling the point back along an
algebra map into a dagger algebra. -/
@[simp]
theorem pointNorm_maximalSpectrumComap (φ : A →ₐ[K] B) (y : MaximalSpectrum B) (a : A) :
    pointNorm K (maximalSpectrumComap φ y) a = pointNorm K y (φ a) :=
  pointNorm_comap φ y (IsDaggerAlgebra.comap_isMaximal φ y.asIdeal) a

end MaximalSpectrumComap

variable {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [IsDaggerAlgebra K B]

/-- **Affinoid subdomains of dagger algebras.** The `K`-algebra map `φ : A → B` into a dagger
algebra represents the set `U` of classical points of `A` as an affinoid subdomain: every classical
point of `B` lies over a point of `U`, and every `K`-algebra map `ψ : A → C` into a dagger algebra
whose classical points all lie over `U` factors uniquely through `φ`. The test algebras `C` carry no
chosen norm and range over the universe of `A` and `B`. -/
structure IsDaggerSubdomainMap (φ : A →ₐ[K] B) (U : Set (MaximalSpectrum A)) : Prop where
  /-- Every classical point of the representing algebra lies over a point of `U`. -/
  range_maximalSpectrumComap_subset : Set.range (maximalSpectrumComap φ) ⊆ U
  /-- The universal property: maps whose classical points lie over `U` factor uniquely. -/
  existsUnique_algHom {C : Type u} [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]
    (ψ : A →ₐ[K] C) (hψ : Set.range (maximalSpectrumComap ψ) ⊆ U) :
    ∃! χ : B →ₐ[K] C, χ.comp φ = ψ

namespace IsDaggerSubdomainMap

variable {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} (h : IsDaggerSubdomainMap φ U)
  {C : Type u} [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]

section UniversalProperty

include h in
/-- The classical points of a dagger algebra receiving a map from `B` lie over `U`. -/
theorem range_maximalSpectrumComap_comp_subset (χ : B →ₐ[K] C) :
    Set.range (maximalSpectrumComap (χ.comp φ)) ⊆ U := by
  rw [maximalSpectrumComap_comp, Set.range_comp]
  exact (Set.image_subset_range _ _).trans h.range_maximalSpectrumComap_subset

include h in
/-- `K`-algebra maps from the representing algebra into a dagger algebra are determined by their
restrictions to `A`. -/
theorem algHom_ext {χ₁ χ₂ : B →ₐ[K] C} (hχ : χ₁.comp φ = χ₂.comp φ) : χ₁ = χ₂ :=
  (h.existsUnique_algHom _ (h.range_maximalSpectrumComap_comp_subset χ₂)).unique hχ rfl

variable (ψ : A →ₐ[K] C) (hψ : Set.range (maximalSpectrumComap ψ) ⊆ U)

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
  -- The classical points of the dagger algebra `A ⧸ I` lie over `U`, so the residue map factors
  -- through `B`.
  have hq : Set.range (maximalSpectrumComap (Ideal.Quotient.mkₐ K I)) ⊆ U := by
    rintro _ ⟨y, rfl⟩
    refine hI _ fun a ha ↦ ?_
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  let χ := h.lift _ hq
  have hχ (b : B) (hb : b ∈ I.map (φ : A →+* B)) : χ b = 0 := by
    refine (Ideal.map_le_iff_le_comap.mpr (fun a ha ↦ ?_) hb : b ∈ RingHom.ker (χ : B →+* A ⧸ I))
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
    h.quotientAlgEquiv hI (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (I.map (φ : A →+* B)) (φ a) :=
  (rfl)

/-- **Infinitesimal neighbourhoods of a point of an affinoid subdomain.** For `x ∈ U` and every
`n`, the representing map induces an isomorphism `A ⧸ 𝔪ₓⁿ ≃ B ⧸ 𝔪ₓⁿ B`. -/
noncomputable def quotientPowAlgEquiv {x : MaximalSpectrum A} (hx : x ∈ U) (n : ℕ) :
    (A ⧸ x.asIdeal ^ n) ≃ₐ[K] B ⧸ (x.asIdeal ^ n).map (φ : A →+* B) :=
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
theorem isMaximal_map {x : MaximalSpectrum A} (hx : x ∈ U) :
    (x.asIdeal.map (φ : A →+* B)).IsMaximal := by
  have e := (h.quotientAlgEquiv (I := x.asIdeal) fun y hy ↦ by
    rwa [← MaximalSpectrum.ext (x.isMaximal.eq_of_le y.isMaximal.ne_top hy)]).symm
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp x.isMaximal) e.toMulEquiv

include h in
/-- The extension `𝔪ₓ B` of the maximal ideal of a point `x ∈ U` contracts to `𝔪ₓ`. -/
theorem comap_map_of_mem {x : MaximalSpectrum A} (hx : x ∈ U) :
    (x.asIdeal.map (φ : A →+* B)).comap (φ : A →+* B) = x.asIdeal :=
  (x.isMaximal.eq_of_le (Ideal.comap_ne_top _ (h.isMaximal_map hx).ne_top)
    Ideal.le_comap_map).symm

include h in
/-- **Classical points of an affinoid subdomain.** Every maximal ideal of the representing algebra
`B` is the extension `𝔪ₓ B` of the point `x ∈ U` below it. -/
theorem map_maximalSpectrumComap_asIdeal (y : MaximalSpectrum B) :
    (maximalSpectrumComap φ y).asIdeal.map (φ : A →+* B) = y.asIdeal :=
  (h.isMaximal_map (h.range_maximalSpectrumComap_subset ⟨y, rfl⟩)).eq_of_le y.isMaximal.ne_top
    (by simpa only [maximalSpectrumComap_asIdeal] using Ideal.map_comap_le)

include h in
/-- The map `Sp B → Sp A` induced by a representing map is injective. -/
theorem maximalSpectrumComap_injective : Function.Injective (maximalSpectrumComap φ) :=
  fun y₁ y₂ hy ↦ MaximalSpectrum.ext <| by
    rw [← h.map_maximalSpectrumComap_asIdeal y₁, hy, h.map_maximalSpectrumComap_asIdeal y₂]

include h in
/-- The image of the map `Sp B → Sp A` induced by a representing map is the represented set. In
particular a representing map represents only one set. -/
theorem range_maximalSpectrumComap : Set.range (maximalSpectrumComap φ) = U :=
  subset_antisymm h.range_maximalSpectrumComap_subset fun x hx ↦
    ⟨⟨x.asIdeal.map (φ : A →+* B), h.isMaximal_map hx⟩, MaximalSpectrum.ext <|
      (maximalSpectrumComap_asIdeal _ _).trans (h.comap_map_of_mem hx)⟩

/-- **The classical points of an affinoid subdomain**: the contraction of maximal ideals along a
representing map `φ : A → B` is a bijection `Sp B ≃ U`. -/
noncomputable def maximalSpectrumEquiv : MaximalSpectrum B ≃ U :=
  (Equiv.ofInjective _ h.maximalSpectrumComap_injective).trans
    (Set.equivOfEq h.range_maximalSpectrumComap)

@[simp]
theorem coe_maximalSpectrumEquiv (y : MaximalSpectrum B) :
    (h.maximalSpectrumEquiv y : MaximalSpectrum A) = maximalSpectrumComap φ y :=
  (rfl)

@[simp]
theorem maximalSpectrumEquiv_symm_apply_asIdeal (x : U) :
    (h.maximalSpectrumEquiv.symm x).asIdeal =
      (x : MaximalSpectrum A).asIdeal.map (φ : A →+* B) := by
  obtain ⟨y, rfl⟩ := h.maximalSpectrumEquiv.surjective x
  rw [Equiv.symm_apply_apply, coe_maximalSpectrumEquiv, h.map_maximalSpectrumComap_asIdeal]

include h in
/-- **An affinoid subdomain is nonempty exactly when its representing algebra is nonzero**, since
`Sp B ≃ U` and a ring has a maximal ideal exactly when it is nontrivial. -/
theorem nonempty_iff_nontrivial : U.Nonempty ↔ Nontrivial B := by
  rw [← Set.nonempty_coe_sort, ← h.maximalSpectrumEquiv.nonempty_congr]
  exact ⟨fun ⟨y⟩ ↦ y.toPrimeSpectrum.nontrivial, fun _ ↦ inferInstance⟩

end Points

section Uniqueness

variable {B' : Type u} [CommRing B'] [Algebra K B'] [IsDaggerAlgebra K B'] {φ' : A →ₐ[K] B'}
  (h' : IsDaggerSubdomainMap φ' U)

/-- **Uniqueness of representing algebras.** Two representing algebras of the same set are
isomorphic, compatibly with the maps from `A`; by `IsDaggerSubdomainMap.algHom_ext`, the
isomorphism is unique. -/
noncomputable def algEquiv : B ≃ₐ[K] B' :=
  AlgEquiv.ofAlgHom (h.lift φ' h'.range_maximalSpectrumComap_subset)
    (h'.lift φ h.range_maximalSpectrumComap_subset)
    (h'.algHom_ext <| by rw [AlgHom.comp_assoc, lift_comp, lift_comp, AlgHom.id_comp])
    (h.algHom_ext <| by rw [AlgHom.comp_assoc, lift_comp, lift_comp, AlgHom.id_comp])

@[simp]
theorem algEquiv_apply (a : A) : h.algEquiv h' (φ a) = φ' a :=
  h.lift_apply φ' h'.range_maximalSpectrumComap_subset a

end Uniqueness

/-- The identity represents the whole classical spectrum of a dagger algebra. -/
protected theorem id : IsDaggerSubdomainMap (AlgHom.id K B) Set.univ where
  range_maximalSpectrumComap_subset := Set.subset_univ _
  existsUnique_algHom ψ _ := ⟨ψ, AlgHom.comp_id ψ, fun χ hχ ↦ (AlgHom.comp_id χ).symm.trans hχ⟩

/-- The quotient by the unit ideal, the zero algebra, represents the empty set of classical points.
-/
theorem empty : IsDaggerSubdomainMap (Ideal.Quotient.mkₐ K (⊤ : Ideal B)) ∅ where
  range_maximalSpectrumComap_subset := by
    rintro _ ⟨y, -⟩
    refine y.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    rw [Subsingleton.elim (1 : B ⧸ (⊤ : Ideal B)) 0]
    exact y.asIdeal.zero_mem
  existsUnique_algHom {C} _ _ _ ψ hψ := by
    -- A dagger algebra without classical points is the zero algebra.
    have : Subsingleton C := not_nontrivial_iff_subsingleton.mp fun _ ↦ by
      obtain ⟨M, hM⟩ := Ideal.exists_maximal C
      exact hψ ⟨⟨M, hM⟩, rfl⟩
    exact ⟨Ideal.Quotient.liftₐ _ ψ fun _ _ ↦ Subsingleton.elim _ _,
      AlgHom.ext fun _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ AlgHom.ext fun _ ↦ Subsingleton.elim _ _⟩

include h in
/-- **Transitivity of affinoid subdomains.** If `φ : A → B` represents `U ⊆ Sp A` and
`φ' : B → C` represents `V ⊆ Sp B`, then `φ' ∘ φ` represents the image of `V` in `Sp A`. -/
theorem comp [IsDaggerAlgebra K A] {φ' : B →ₐ[K] C} {V : Set (MaximalSpectrum B)}
    (h' : IsDaggerSubdomainMap φ' V) :
    IsDaggerSubdomainMap (φ'.comp φ) (maximalSpectrumComap φ '' V) where
  range_maximalSpectrumComap_subset := by
    rw [maximalSpectrumComap_comp, Set.range_comp]
    exact Set.image_mono h'.range_maximalSpectrumComap_subset
  existsUnique_algHom {D} _ _ _ ψ hψ := by
    have hψU : Set.range (maximalSpectrumComap ψ) ⊆ U :=
      hψ.trans ((Set.image_subset_range _ _).trans h.range_maximalSpectrumComap_subset)
    -- The factorisation of `ψ` through `B` has its classical points over `V`, by injectivity of
    -- `Sp B → Sp A`.
    have hχ : Set.range (maximalSpectrumComap (h.lift ψ hψU)) ⊆ V := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨v, hv, hvz⟩ := hψ ⟨z, rfl⟩
      have hz := congr_fun (maximalSpectrumComap_comp φ (h.lift ψ hψU)) z
      rw [h.lift_comp] at hz
      rwa [← h.maximalSpectrumComap_injective (hvz.trans hz)]
    refine ⟨h'.lift _ hχ, by beta_reduce; rw [← AlgHom.comp_assoc, h'.lift_comp, h.lift_comp],
      fun θ hθ ↦ h'.eq_lift _ hχ (h.eq_lift ψ hψU ?_)⟩
    rwa [AlgHom.comp_assoc]

end IsDaggerSubdomainMap

end TauCeti.Dagger
