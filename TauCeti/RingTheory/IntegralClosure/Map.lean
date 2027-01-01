/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.Ideal.PrimesOver.Transport

/-!
# Functoriality of integral closures

An `R`-algebra map `f : A → B` restricts to a map `f.mapIntegralClosure` between the integral
closures of `R` in `A` and in `B`, and more generally to `TauCeti.IsIntegralClosure.map S T f`
between any abstract integral closures `S` of `R` in `A` and `T` of `R` in `B`. This file records
that these restrictions are functorial and preserve injectivity, and that primes of an integral
closure of `R` in `A` are contractions of primes of an integral closure of `R` in `B` when `f` is
injective: the integral closure in `B` is integral over `R`, so lying over applies along the
restricted map.

## Main definitions and results

* `AlgHom.mapIntegralClosure_comp`: the restriction to `integralClosure` is functorial.
* `AlgHom.mapIntegralClosure_injective`: it preserves injectivity.
* `TauCeti.IsIntegralClosure.map`: the restriction `S →ₐ[R] T` of `f : A →ₐ[R] B` between abstract
  integral closures `S` of `R` in `A` and `T` of `R` in `B`, with
  `TauCeti.IsIntegralClosure.algebraMap_map`, `TauCeti.IsIntegralClosure.map_id`,
  `TauCeti.IsIntegralClosure.map_comp`, and `TauCeti.IsIntegralClosure.map_injective`.
* `TauCeti.IsIntegralClosure.isIntegral_map`: the restriction `S →ₐ[R] T` is integral.
* `Ideal.exists_isPrime_comap_mapIntegralClosure_eq`,
  `Ideal.exists_isPrime_comap_isIntegralClosure_map_eq`: a prime of an integral closure of `R` in
  `A` is the contraction of a prime of an integral closure of `R` in `B` along the restriction of
  an injective `f : A →ₐ[R] B`.
* `TauCeti.isLocalRing_integralClosure_of_injective`: if the integral closure in `B` is local and
  `f` is injective, then the integral closure in `A` is local.
* `RingHom.map_mem_integralClosure`: a ring homomorphism from an algebra over a `ℤ`-integral
  commutative ring `A` into an algebra over any commutative ring `A'` carries `integralClosure A Ω`
  into `integralClosure A' Ω'`.
* `RingEquiv.integralClosureRingEquiv`, `RingEquiv.coe_integralClosureRingEquiv`,
  `RingEquiv.integralClosureRingEquiv_symm`, `RingEquiv.integralClosureRingEquiv_refl`,
  `RingEquiv.integralClosureRingEquiv_trans`, `RingEquiv.under_map_integralClosureRingEquiv`: a
  ring isomorphism between algebras over `ℤ`-integral commutative rings restricts to their integral
  closures and transports ideal contractions along compatible base isomorphisms.
* `RingEquiv.mapIntegralClosure`, `RingEquiv.coe_mapIntegralClosure`,
  `RingEquiv.mapIntegralClosure_symm`, `RingEquiv.mapIntegralClosure_refl`,
  `RingEquiv.mapIntegralClosure_trans`, `RingEquiv.mapIntegralClosure_eq_integralClosureRingEquiv`,
  `RingEquiv.algebraMap_comp_mapIntegralClosure`, `RingEquiv.under_map_mapIntegralClosure`: a
  commuting square of ring isomorphisms restricts to
  an isomorphism of integral closures and transports ideal contractions without any `ℤ`-integrality
  assumption.
-/

public section

section

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
  [Algebra R B] [Algebra R C]

namespace AlgHom

/-- Restricting a composite algebra homomorphism to integral closures gives the composite of the
restricted algebra homomorphisms. -/
@[simp]
theorem mapIntegralClosure_comp (f : B →ₐ[R] C) (g : A →ₐ[R] B) :
    (f.comp g).mapIntegralClosure = f.mapIntegralClosure.comp g.mapIntegralClosure :=
  AlgHom.ext fun _ => Subtype.ext rfl

/-- Restricting an injective algebra homomorphism to integral closures preserves injectivity. -/
theorem mapIntegralClosure_injective {f : A →ₐ[R] B} (hf : Function.Injective f) :
    Function.Injective f.mapIntegralClosure :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

end AlgHom

/-- Lying over for integral closures: along an injective `R`-algebra map `f : A → B`, every prime
of the integral closure of `R` in `A` is the contraction of a prime of the integral closure of `R`
in `B`. -/
theorem Ideal.exists_isPrime_comap_mapIntegralClosure_eq (P : Ideal (integralClosure R A))
    [P.IsPrime] {f : A →ₐ[R] B} (hf : Function.Injective f) :
    ∃ Q : Ideal (integralClosure R B), Q.IsPrime ∧ Q.comap f.mapIntegralClosure = P := by
  refine P.exists_comap_eq_of_isIntegral
    (f.mapIntegralClosure : integralClosure R A →+* integralClosure R B) ?_ ?_
  · apply RingHom.IsIntegral.tower_top (algebraMap R (integralClosure R A))
    rw [AlgHom.comp_algebraMap]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  · rw [(RingHom.injective_iff_ker_eq_bot
      (f.mapIntegralClosure : integralClosure R A →+* integralClosure R B)).mp
        (AlgHom.mapIntegralClosure_injective hf)]
    exact bot_le

namespace TauCeti

/-- An `R`-algebra homomorphism `f : A →ₐ[R] B` restricts to an `R`-algebra homomorphism
`S →ₐ[R] T` between any integral closures `S` of `R` in `A` and `T` of `R` in `B`. -/
noncomputable def IsIntegralClosure.map (S T : Type*) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] [IsIntegralClosure S R A] [CommRing T] [Algebra R T] [Algebra T B]
    [IsScalarTower R T B] [IsIntegralClosure T R B] (f : A →ₐ[R] B) : S →ₐ[R] T :=
  (IsIntegralClosure.equiv R (integralClosure R B) B T).toAlgHom.comp
    (f.mapIntegralClosure.comp (IsIntegralClosure.equiv R S A (integralClosure R A)).toAlgHom)

/-- Applying `TauCeti.IsIntegralClosure.map S T f` commutes with the ambient algebra maps into `A`
and `B`. -/
@[simp]
theorem IsIntegralClosure.algebraMap_map (S T : Type*) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] [IsIntegralClosure S R A] [CommRing T] [Algebra R T] [Algebra T B]
    [IsScalarTower R T B] [IsIntegralClosure T R B] (f : A →ₐ[R] B) (x : S) :
    algebraMap T B (IsIntegralClosure.map S T f x) = f (algebraMap S A x) := by
  simp only [IsIntegralClosure.map, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    IsIntegralClosure.algebraMap_equiv]
  exact congrArg f (IsIntegralClosure.algebraMap_equiv R S A (integralClosure R A) x)

/-- Restricting the identity `R`-algebra homomorphism on `A` to an integral closure `S` gives the
identity on `S`. -/
@[simp]
theorem IsIntegralClosure.map_id (S : Type*) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] [IsIntegralClosure S R A] :
    IsIntegralClosure.map S S (AlgHom.id R A) = AlgHom.id R S := by
  ext x
  exact IsIntegralClosure.algebraMap_injective S R A (by simp)

/-- Restricting a composite `R`-algebra homomorphism between abstract integral closures gives the
composite of the restricted homomorphisms. -/
theorem IsIntegralClosure.map_comp (S T U : Type*) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] [IsIntegralClosure S R A] [CommRing T] [Algebra R T] [Algebra T B]
    [IsScalarTower R T B] [IsIntegralClosure T R B] [CommRing U] [Algebra R U] [Algebra U C]
    [IsScalarTower R U C] [IsIntegralClosure U R C] (f : B →ₐ[R] C) (g : A →ₐ[R] B) :
    IsIntegralClosure.map S U (f.comp g) =
      (IsIntegralClosure.map T U f).comp (IsIntegralClosure.map S T g) := by
  ext x
  exact IsIntegralClosure.algebraMap_injective U R C (by simp)

/-- Restricting an injective `R`-algebra homomorphism between abstract integral closures preserves
injectivity. -/
theorem IsIntegralClosure.map_injective (S T : Type*) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] [IsIntegralClosure S R A] [CommRing T] [Algebra R T] [Algebra T B]
    [IsScalarTower R T B] [IsIntegralClosure T R B] {f : A →ₐ[R] B}
    (hf : Function.Injective f) : Function.Injective (IsIntegralClosure.map S T f) := fun _ _ h =>
  IsIntegralClosure.algebraMap_injective S R A <| hf <| by
    simpa only [IsIntegralClosure.algebraMap_map] using congrArg (algebraMap T B) h

/-- The restriction of an `R`-algebra homomorphism to abstract integral closures `S` and `T` of `R`
is integral, because `T` is already integral over `R`. -/
theorem IsIntegralClosure.isIntegral_map (S T : Type*) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] [IsIntegralClosure S R A] [CommRing T] [Algebra R T] [Algebra T B]
    [IsScalarTower R T B] [IsIntegralClosure T R B] (f : A →ₐ[R] B) :
    (IsIntegralClosure.map S T f).toRingHom.IsIntegral :=
  RingHom.IsIntegral.tower_top (algebraMap R S) _ <| by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
    exact algebraMap_isIntegral_iff.mpr (IsIntegralClosure.isIntegral_algebra R B)

/-- Along an injective `f : A →ₐ[R] B`, if `integralClosure R B` is local, so is
`integralClosure R A`. -/
theorem isLocalRing_integralClosure_of_injective [IsLocalRing (integralClosure R B)]
    {f : A →ₐ[R] B} (hf : Function.Injective f) : IsLocalRing (integralClosure R A) :=
  have : IsLocalHom f.mapIntegralClosure.toRingHom :=
    (RingHom.IsIntegral.tower_top (algebraMap R (integralClosure R A)) _
      (f.mapIntegralClosure.comp_algebraMap.symm ▸
        algebraMap_isIntegral_iff.mpr inferInstance)).isLocalHom
      (AlgHom.mapIntegralClosure_injective hf)
  f.mapIntegralClosure.toRingHom.domain_isLocalRing

end TauCeti

/-- Lying over between abstract integral closures: along an injective `R`-algebra map `f : A → B`,
every prime of an integral closure `S` of `R` in `A` is the contraction along
`TauCeti.IsIntegralClosure.map S T f` of a prime of an integral closure `T` of `R` in `B`. -/
theorem Ideal.exists_isPrime_comap_isIntegralClosure_map_eq
    {S : Type*} [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A]
    [IsIntegralClosure S R A] (P : Ideal S) [P.IsPrime] (T : Type*) [CommRing T] [Algebra R T]
    [Algebra T B] [IsScalarTower R T B] [IsIntegralClosure T R B]
    {f : A →ₐ[R] B} (hf : Function.Injective f) :
    ∃ Q : Ideal T, Q.IsPrime ∧ Q.comap (TauCeti.IsIntegralClosure.map S T f) = P := by
  let eS := IsIntegralClosure.equiv R S A (integralClosure R A)
  let eT := IsIntegralClosure.equiv R (integralClosure R B) B T
  obtain ⟨Q, _, hQP⟩ :=
    (P.comap eS.symm.toRingHom).exists_isPrime_comap_mapIntegralClosure_eq hf
  refine ⟨Q.comap eT.symm.toRingHom, Ideal.comap_isPrime Q eT.symm.toRingHom, ?_⟩
  ext x
  simpa [TauCeti.IsIntegralClosure.map, eS, eT, Ideal.mem_comap] using
    SetLike.ext_iff.mp hQP (eS x)

end

section RingEquiv

/-- A ring homomorphism from an algebra over a `ℤ`-integral commutative ring `A` to an algebra
over any commutative ring `A'` carries the integral closure of `A` into the integral closure of
`A'`. -/
theorem RingHom.map_mem_integralClosure {A A' Ω Ω' : Type*} [CommRing A] [CommRing A']
    [CommRing Ω] [CommRing Ω'] [Algebra A Ω] [Algebra A' Ω'] [Algebra.IsIntegral ℤ A]
    (f : Ω →+* Ω') {x : Ω} (hx : x ∈ integralClosure A Ω) :
    f x ∈ integralClosure A' Ω' := by
  rw [mem_integralClosure_iff] at hx ⊢
  exact (map_isIntegral_int f (isIntegral_trans (R := ℤ) _ hx)).tower_top

namespace RingEquiv

/-- A commuting square of ring isomorphisms `τ : A ≃+* A'` and `c : Ω ≃+* Ω'` restricts to a ring
isomorphism `integralClosure A Ω ≃+* integralClosure A' Ω'`. -/
def mapIntegralClosure {A A' Ω Ω' : Type*} [CommRing A] [CommRing A'] [CommRing Ω] [CommRing Ω']
    [Algebra A Ω] [Algebra A' Ω'] (τ : A ≃+* A') (c : Ω ≃+* Ω')
    (hc : ∀ x, c (algebraMap A Ω x) = algebraMap A' Ω' (τ x)) :
    integralClosure A Ω ≃+* integralClosure A' Ω' :=
  c.restrict (integralClosure A Ω) (integralClosure A' Ω') fun x ↦
    ⟨fun hx ↦ hx.map_of_comp_eq (τ : A →+* A') (c : Ω →+* Ω') (algebraMap_comp_of_compat τ c hc),
      fun hx ↦ by
        simpa only [mem_integralClosure_iff, RingHom.coe_coe, RingEquiv.symm_apply_apply] using
          hx.map_of_comp_eq (τ.symm : A' →+* A) (c.symm : Ω' →+* Ω)
            (algebraMap_comp_of_compat τ.symm c.symm (symm_apply_algebraMap_of_compat hc))⟩

/-- `RingEquiv.mapIntegralClosure τ c hc` acts on `integralClosure A Ω` as `c` acts on `Ω`. -/
@[simp]
theorem coe_mapIntegralClosure {A A' Ω Ω' : Type*} [CommRing A] [CommRing A']
    [CommRing Ω] [CommRing Ω'] [Algebra A Ω] [Algebra A' Ω']
    (τ : A ≃+* A') (c : Ω ≃+* Ω')
    (hc : ∀ x, c (algebraMap A Ω x) = algebraMap A' Ω' (τ x)) (x : integralClosure A Ω) :
    ((mapIntegralClosure τ c hc x : integralClosure A' Ω') : Ω') = c x :=
  RingEquiv.restrict_apply_coe c _ _ _ x

/-- The inverse of `RingEquiv.mapIntegralClosure τ c hc` is the restriction for `τ.symm` and
`c.symm`. -/
@[simp]
theorem mapIntegralClosure_symm {A A' Ω Ω' : Type*} [CommRing A] [CommRing A']
    [CommRing Ω] [CommRing Ω'] [Algebra A Ω] [Algebra A' Ω']
    (τ : A ≃+* A') (c : Ω ≃+* Ω')
    (hc : ∀ x, c (algebraMap A Ω x) = algebraMap A' Ω' (τ x)) :
    (mapIntegralClosure τ c hc).symm =
      mapIntegralClosure τ.symm c.symm (symm_apply_algebraMap_of_compat hc) := by
  ext x
  simp only [mapIntegralClosure, RingEquiv.restrict_symm_apply_coe, RingEquiv.restrict_apply_coe]

/-- `RingEquiv.mapIntegralClosure` sends identity isomorphisms to the identity. -/
@[simp]
theorem mapIntegralClosure_refl (A Ω : Type*) [CommRing A] [CommRing Ω] [Algebra A Ω] :
    mapIntegralClosure (RingEquiv.refl A) (RingEquiv.refl Ω) (fun _ ↦ rfl) =
      RingEquiv.refl _ := by
  ext x
  exact coe_mapIntegralClosure (RingEquiv.refl A) (RingEquiv.refl Ω) (fun _ ↦ rfl) x

/-- `RingEquiv.mapIntegralClosure` respects composition of commuting squares of ring
isomorphisms. -/
theorem mapIntegralClosure_trans {A A' A'' Ω Ω' Ω'' : Type*} [CommRing A] [CommRing A']
    [CommRing A''] [CommRing Ω] [CommRing Ω'] [CommRing Ω'']
    [Algebra A Ω] [Algebra A' Ω'] [Algebra A'' Ω'']
    (τ₁ : A ≃+* A') (τ₂ : A' ≃+* A'') (c₁ : Ω ≃+* Ω') (c₂ : Ω' ≃+* Ω'')
    (h₁ : ∀ x, c₁ (algebraMap A Ω x) = algebraMap A' Ω' (τ₁ x))
    (h₂ : ∀ x, c₂ (algebraMap A' Ω' x) = algebraMap A'' Ω'' (τ₂ x)) :
    mapIntegralClosure (τ₁.trans τ₂) (c₁.trans c₂) (fun x ↦ by simp [h₁, h₂]) =
      (mapIntegralClosure τ₁ c₁ h₁).trans (mapIntegralClosure τ₂ c₂ h₂) := by
  ext x
  simp

/-- The structure maps into the integral closures intertwine `τ` and
`RingEquiv.mapIntegralClosure τ c hc`, as an equality of ring homomorphisms. -/
theorem algebraMap_comp_mapIntegralClosure {A A' Ω Ω' : Type*} [CommRing A] [CommRing A']
    [CommRing Ω] [CommRing Ω'] [Algebra A Ω] [Algebra A' Ω']
    (τ : A ≃+* A') (c : Ω ≃+* Ω')
    (hc : ∀ x, c (algebraMap A Ω x) = algebraMap A' Ω' (τ x)) :
    (algebraMap A' (integralClosure A' Ω')).comp (τ : A →+* A') =
      (mapIntegralClosure τ c hc : integralClosure A Ω →+* integralClosure A' Ω').comp
        (algebraMap A (integralClosure A Ω)) :=
  algebraMap_comp_of_compat τ (mapIntegralClosure τ c hc) fun x ↦ Subtype.ext <| by
    simp only [coe_mapIntegralClosure, Subalgebra.coe_algebraMap, hc]

/-- For compatible ring isomorphisms `τ : A ≃+* A'` and `c : Ω ≃+* Ω'`, the contraction of
`Q.map (RingEquiv.mapIntegralClosure τ c hc)` to `A'` is the image of `Q.under A` under `τ`. -/
theorem under_map_mapIntegralClosure {A A' Ω Ω' : Type*} [CommRing A] [CommRing A']
    [CommRing Ω] [CommRing Ω'] [Algebra A Ω] [Algebra A' Ω']
    {τ : A ≃+* A'} {c : Ω ≃+* Ω'}
    (hc : ∀ x, c (algebraMap A Ω x) = algebraMap A' Ω' (τ x))
    (Q : Ideal (integralClosure A Ω)) :
    (Q.map (mapIntegralClosure τ c hc :
        integralClosure A Ω →+* integralClosure A' Ω')).under A' =
      (Q.under A).map (τ : A →+* A') :=
  ((Q.liesOver_map_ringEquiv_iff _ _ _ (algebraMap_comp_mapIntegralClosure τ c hc)).mpr
    (Ideal.over_under Q)).over.symm

/-- A ring isomorphism `c : Ω ≃+* Ω'` between algebras over `ℤ`-integral commutative rings `A` and
`A'` restricts to a ring isomorphism `integralClosure A Ω ≃+* integralClosure A' Ω'`. -/
def integralClosureRingEquiv {Ω Ω' : Type*} [CommRing Ω] [CommRing Ω'] (c : Ω ≃+* Ω')
    (A A' : Type*) [CommRing A] [CommRing A'] [Algebra A Ω] [Algebra A' Ω']
    [Algebra.IsIntegral ℤ A] [Algebra.IsIntegral ℤ A'] :
    integralClosure A Ω ≃+* integralClosure A' Ω' :=
  c.restrict (integralClosure A Ω) (integralClosure A' Ω') fun x ↦
    ⟨fun hx ↦ (c : Ω →+* Ω').map_mem_integralClosure hx, fun hx ↦ by
      simpa only [RingHom.coe_coe, RingEquiv.symm_apply_apply] using
        (c.symm : Ω' →+* Ω).map_mem_integralClosure (A' := A) hx⟩

/-- `c.integralClosureRingEquiv A A'` acts on `integralClosure A Ω` as `c` acts on `Ω`. -/
@[simp]
theorem coe_integralClosureRingEquiv {Ω Ω' : Type*} [CommRing Ω] [CommRing Ω'] (c : Ω ≃+* Ω')
    (A A' : Type*) [CommRing A] [CommRing A'] [Algebra A Ω] [Algebra A' Ω']
    [Algebra.IsIntegral ℤ A] [Algebra.IsIntegral ℤ A'] (x : integralClosure A Ω) :
    ((c.integralClosureRingEquiv A A' x : integralClosure A' Ω') : Ω') = c x :=
  RingEquiv.restrict_apply_coe c _ _ _ x

/-- The inverse of `c.integralClosureRingEquiv A A'` is `c.symm.integralClosureRingEquiv A' A`. -/
@[simp]
theorem integralClosureRingEquiv_symm {Ω Ω' : Type*} [CommRing Ω] [CommRing Ω'] (c : Ω ≃+* Ω')
    (A A' : Type*) [CommRing A] [CommRing A'] [Algebra A Ω] [Algebra A' Ω']
    [Algebra.IsIntegral ℤ A] [Algebra.IsIntegral ℤ A'] :
    (c.integralClosureRingEquiv A A').symm = c.symm.integralClosureRingEquiv A' A := by
  ext x
  simp only [integralClosureRingEquiv, RingEquiv.restrict_symm_apply_coe,
    RingEquiv.restrict_apply_coe]

/-- `RingEquiv.integralClosureRingEquiv` sends the identity automorphism to the identity. -/
@[simp]
theorem integralClosureRingEquiv_refl (A Ω : Type*) [CommRing A] [CommRing Ω]
    [Algebra A Ω] [Algebra.IsIntegral ℤ A] :
    (RingEquiv.refl Ω).integralClosureRingEquiv A A = RingEquiv.refl _ := by
  ext x
  exact (RingEquiv.refl Ω).coe_integralClosureRingEquiv A A x

/-- `RingEquiv.integralClosureRingEquiv` respects composition of ring isomorphisms. -/
theorem integralClosureRingEquiv_trans {Ω Ω' Ω'' : Type*} [CommRing Ω] [CommRing Ω']
    [CommRing Ω''] (c₁ : Ω ≃+* Ω') (c₂ : Ω' ≃+* Ω'') (A A' A'' : Type*)
    [CommRing A] [CommRing A'] [CommRing A''] [Algebra A Ω] [Algebra A' Ω'] [Algebra A'' Ω'']
    [Algebra.IsIntegral ℤ A] [Algebra.IsIntegral ℤ A'] [Algebra.IsIntegral ℤ A''] :
    (c₁.trans c₂).integralClosureRingEquiv A A'' =
      (c₁.integralClosureRingEquiv A A').trans (c₂.integralClosureRingEquiv A' A'') := by
  ext x
  simp

/-- When both base rings are integral over `ℤ`, `RingEquiv.mapIntegralClosure` agrees with the
unrestricted restriction `RingEquiv.integralClosureRingEquiv`. -/
theorem mapIntegralClosure_eq_integralClosureRingEquiv {A A' Ω Ω' : Type*}
    [CommRing A] [CommRing A'] [CommRing Ω] [CommRing Ω'] [Algebra A Ω] [Algebra A' Ω']
    [Algebra.IsIntegral ℤ A] [Algebra.IsIntegral ℤ A']
    (τ : A ≃+* A') (c : Ω ≃+* Ω')
    (hc : ∀ x, c (algebraMap A Ω x) = algebraMap A' Ω' (τ x)) :
    mapIntegralClosure τ c hc = c.integralClosureRingEquiv A A' := by
  ext x
  simp

/-- For compatible ring isomorphisms `τ : A ≃+* A'` and `c : Ω ≃+* Ω'` between algebras over
`ℤ`-integral commutative rings, the contraction of `Q.map (c.integralClosureRingEquiv A A')` to
`A'` is the image of `Q.under A` under `τ`. -/
theorem under_map_integralClosureRingEquiv {A A' Ω Ω' : Type*} [CommRing A] [CommRing A']
    [CommRing Ω] [CommRing Ω'] [Algebra A Ω] [Algebra A' Ω']
    [Algebra.IsIntegral ℤ A] [Algebra.IsIntegral ℤ A']
    {c : Ω ≃+* Ω'} {τ : A ≃+* A'}
    (hc : ∀ x, c (algebraMap A Ω x) = algebraMap A' Ω' (τ x))
    (Q : Ideal (integralClosure A Ω)) :
    (Q.map (c.integralClosureRingEquiv A A' :
        integralClosure A Ω →+* integralClosure A' Ω')).under A' =
      (Q.under A).map (τ : A →+* A') := by
  rw [← mapIntegralClosure_eq_integralClosureRingEquiv τ c hc]
  exact under_map_mapIntegralClosure hc Q

end RingEquiv

end RingEquiv
