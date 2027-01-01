/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic

import TauCeti.Algebra.Module.LinearMap.CompHom

/-!
# Semilinear functoriality of Kähler differentials along ring homomorphisms

For a commutative square of ring homomorphisms `f : R →+* R'` and `g : A →+* B` compatible with
the algebra structures `R → A` and `R' → B` (i.e.
`g.comp (algebraMap R A) = (algebraMap R' B).comp f`), the induced map on Kähler differentials
sends `D x` to `D (g x)`. It is `g`-**semilinear**,
`mapSemilinearOfRingHom f g hg (a • ω) = g a • mapSemilinearOfRingHom f g hg ω`, so it is
packaged as a semilinear map `Ω[A⁄R] →ₛₗ[g] Ω[B⁄R']`, following the precedent of
`LinearMap.frobenius`.

Mathlib's `KaehlerDifferential.map` is functoriality for a commutative square of algebras
requiring typeclass instances `[Algebra R R']`, `[Algebra A B]`, `[Algebra R B]`,
`[IsScalarTower R A B]`, and `[IsScalarTower R R' B]`. For arbitrary ring homomorphisms `(f, g)`
those instances need not exist, and for an endomorphism installing `Algebra A A` would clash with
`Algebra.id`. The structures induced by `f` and `g` do exist *locally*, however, and
`mapSemilinearOfRingHom` wraps `KaehlerDifferential.map` under those local `let` instances,
repackaging the `A`-action on the target into `g`-semilinearity — the statement that survives
outside the local scope.

The fixed-base specialization `mapSemilinear f : Ω[A⁄R] →ₛₗ[f.toRingHom] Ω[B⁄R]` along an
`R`-algebra homomorphism `f : A →ₐ[R] B` is defined directly as
`mapSemilinearOfRingHom (RingHom.id R) f.toRingHom _`. The motivating special case is an algebra
*endomorphism* `f : S →ₐ[R] S` (for instance Frobenius), where this is the pullback of
differentials along `f` and where the map need not be `S`-linear.

## Main definitions

* `KaehlerDifferential.mapSemilinearOfRingHom f g hg : Ω[A⁄R] →ₛₗ[g] Ω[B⁄R']`: the
  `g`-semilinear map induced by a commutative square of ring homomorphisms `(f, g)` changing the
  base ring.
* `KaehlerDifferential.mapSemilinear f : Ω[A⁄R] →ₛₗ[f.toRingHom] Ω[B⁄R]`: its fixed-base
  specialization along an `R`-algebra homomorphism `f : A →ₐ[R] B`.
* `KaehlerDifferential.mapSemilinearEquiv e : Ω[A⁄R] ≃ₛₗ[e] Ω[B⁄R]`: the semilinear
  equivalence along an algebra isomorphism `e`.

## Main results

* `KaehlerDifferential.mapSemilinear_D`: `mapSemilinear f (D x) = D (f x)`. This
  characterises the map: `Ω[A⁄R]` is spanned by the range of `D` (`span_range_derivation`), so
  two semilinear maps agreeing there are equal by `LinearMap.ext_on`.
* `KaehlerDifferential.mapSemilinear_toAlgHom_apply`: on a tower it agrees with Mathlib's
  `KaehlerDifferential.map`.
* `KaehlerDifferential.mapSemilinear_smul`: the semilinearity law, with `f` applied rather than
  `f.toRingHom`.
* `KaehlerDifferential.mapSemilinear_id`, `mapSemilinear_id_apply`: the identity acts as the
  identity.
* `KaehlerDifferential.mapSemilinear_comp_apply`, `mapSemilinear_comp`: compatibility with
  composition.
* `KaehlerDifferential.mapSemilinear_apply_symm_apply`, `mapSemilinear_symm_apply_apply`: along
  an algebra isomorphism the maps for `e` and `e.symm` are mutually inverse.
* `KaehlerDifferential.span_singleton_mapSemilinear_eq_top_iff`: a generating differential
  transfers along an algebra isomorphism.
* `KaehlerDifferential.nonempty_linearEquiv_pi_of_algEquiv`: freeness of the Kähler
  differentials on a given index type passes along an algebra isomorphism.
* `KaehlerDifferential.mapSemilinearOfRingHom_D`: `mapSemilinearOfRingHom f g hg (D x) = D (g x)`.
* `KaehlerDifferential.mapSemilinearOfRingHom_id`, `mapSemilinearOfRingHom_id_apply`: the identity
  square acts as the identity.
* `KaehlerDifferential.mapSemilinearOfRingHom_comp_apply`, `mapSemilinearOfRingHom_comp`:
  compatibility with composition of commutative squares.
* `KaehlerDifferential.mapSemilinearOfRingHom_toRingHom`: along the identity on the base ring it
  agrees with `mapSemilinear`.
* `KaehlerDifferential.mapSemilinearOfRingHom_algebraMap_apply`: on a commutative square of
  algebras it agrees with Mathlib's `KaehlerDifferential.map`.

## Provenance

Ported from the AINTLIB `HasseWeil` project (Apache-2.0), revision `513e83879e2f`, file
`HasseWeil/Auxiliary/PullbackKaehler.lean`, declarations `AlgHom.pullbackKaehler`,
`pullbackKaehler_D`, `pullbackKaehler_smul_R`, `pullbackKaehler_smul_S`, `pullbackKaehler_comp`
and `pullbackKaehler_id`. The source treats an endomorphism of a fixed `S`, exports an
`AddMonoidHom` with hand-stated semilinearity lemmas, and builds the map from scratch through a
public `TwistedKaehler` module; here the map is generalised to an arbitrary `R`-algebra
homomorphism `A →ₐ[R] B`, constructed from Mathlib's `KaehlerDifferential.map`, and exported as
the semilinear map, whose type already carries the scalar law the source stated by hand.
`mapSemilinearOfRingHom` further generalises `mapSemilinear` to a commutative square of ring
homomorphisms changing the base ring.
-/

namespace KaehlerDifferential

public section

section RingHom

variable {R R' A B : Type*} [CommRing R] [CommRing R'] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R' B]

/-- Mathlib's `KaehlerDifferential.map` along a commutative square `(f, g)` of ring homomorphisms,
packaged as a `g`-semilinear map so no local `Algebra` instances leak into public signatures. -/
noncomputable def mapSemilinearOfRingHom (f : R →+* R') (g : A →+* B)
    (hg : g.comp (algebraMap R A) = (algebraMap R' B).comp f) : Ω[A⁄R] →ₛₗ[g] Ω[B⁄R'] :=
  let : Algebra R R' := f.toAlgebra
  let : Algebra A B := g.toAlgebra
  let : Algebra R B := (g.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' hg
  (KaehlerDifferential.map R R' A B).toSemilinearMapOfCompHom fun a x ↦
    (IsScalarTower.algebraMap_smul B a x).symm

/-- `mapSemilinearOfRingHom` sends `D x` to `D (g x)`. -/
@[simp]
theorem mapSemilinearOfRingHom_D (f : R →+* R') (g : A →+* B)
    (hg : g.comp (algebraMap R A) = (algebraMap R' B).comp f) (x : A) :
    mapSemilinearOfRingHom f g hg (D R A x) = D R' B (g x) := by
  let : Algebra R R' := f.toAlgebra
  let : Algebra A B := g.toAlgebra
  let : Algebra R B := (g.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' hg
  rw [mapSemilinearOfRingHom,
    congrFun (LinearMap.coe_toSemilinearMapOfCompHom _ _) (D R A x),
    KaehlerDifferential.map_D, RingHom.algebraMap_toAlgebra]

/-- Along the identity square, `mapSemilinearOfRingHom` is the identity map. -/
theorem mapSemilinearOfRingHom_id :
    (mapSemilinearOfRingHom (RingHom.id R) (RingHom.id A) rfl : Ω[A⁄R] →ₗ[A] Ω[A⁄R]) =
      LinearMap.id :=
  LinearMap.ext_on_range (span_range_derivation R A) fun x ↦ by simp

/-- Along the identity square, `mapSemilinearOfRingHom` fixes every differential. -/
@[simp]
theorem mapSemilinearOfRingHom_id_apply (ω : Ω[A⁄R]) :
    mapSemilinearOfRingHom (RingHom.id R) (RingHom.id A) rfl ω = ω :=
  DFunLike.congr_fun mapSemilinearOfRingHom_id ω

/-- Functoriality of `mapSemilinearOfRingHom` under composition of commutative squares. -/
theorem mapSemilinearOfRingHom_comp {R'' C : Type*} [CommRing R''] [CommRing C] [Algebra R'' C]
    {f : R →+* R'} {f' : R' →+* R''} {g : A →+* B} {g' : B →+* C} {g'' : A →+* C}
    [RingHomCompTriple g g' g'']
    (hg : g.comp (algebraMap R A) = (algebraMap R' B).comp f)
    (hg' : g'.comp (algebraMap R' B) = (algebraMap R'' C).comp f') :
    mapSemilinearOfRingHom (f'.comp f) g''
      (by rw [← RingHomCompTriple.comp_eq (σ₁₂ := g) (σ₂₃ := g'), RingHom.comp_assoc, hg,
        ← RingHom.comp_assoc, hg', RingHom.comp_assoc]) =
      (mapSemilinearOfRingHom f' g' hg').comp (mapSemilinearOfRingHom f g hg) :=
  LinearMap.ext_on_range (span_range_derivation R A) fun x ↦ by
    rw [LinearMap.comp_apply, mapSemilinearOfRingHom_D, mapSemilinearOfRingHom_D,
      mapSemilinearOfRingHom_D, ← RingHomCompTriple.comp_eq (σ₁₂ := g) (σ₂₃ := g'),
      RingHom.comp_apply]

/-- Pointwise functoriality of `mapSemilinearOfRingHom` under composition of commutative
squares. -/
@[simp]
theorem mapSemilinearOfRingHom_comp_apply {R'' C : Type*} [CommRing R''] [CommRing C]
    [Algebra R'' C] {f : R →+* R'} {f' : R' →+* R''} {g : A →+* B} {g' : B →+* C}
    (hg : g.comp (algebraMap R A) = (algebraMap R' B).comp f)
    (hg' : g'.comp (algebraMap R' B) = (algebraMap R'' C).comp f') (ω : Ω[A⁄R]) :
    mapSemilinearOfRingHom (f'.comp f) (g'.comp g)
      (by rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hg', RingHom.comp_assoc]) ω =
      mapSemilinearOfRingHom f' g' hg' (mapSemilinearOfRingHom f g hg ω) := by
  let : RingHomCompTriple g g' (g'.comp g) := ⟨rfl⟩
  exact DFunLike.congr_fun (mapSemilinearOfRingHom_comp hg hg') ω

/-- On a commutative square of algebras, `mapSemilinearOfRingHom` agrees with Mathlib's
`KaehlerDifferential.map`. -/
@[simp]
theorem mapSemilinearOfRingHom_algebraMap_apply [Algebra R R'] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [IsScalarTower R R' B] (ω : Ω[A⁄R]) :
    mapSemilinearOfRingHom (algebraMap R R') (algebraMap A B)
      (by rw [← IsScalarTower.algebraMap_eq R A B, IsScalarTower.algebraMap_eq R R' B]) ω =
      KaehlerDifferential.map R R' A B ω := by
  let ψ : Ω[A⁄R] →ₛₗ[algebraMap A B] Ω[B⁄R'] :=
    (KaehlerDifferential.map R R' A B).toSemilinearMapOfCompHom fun a x ↦
      (IsScalarTower.algebraMap_smul B a x).symm
  have h : mapSemilinearOfRingHom (algebraMap R R') (algebraMap A B)
      (by rw [← IsScalarTower.algebraMap_eq R A B, IsScalarTower.algebraMap_eq R R' B]) = ψ :=
    LinearMap.ext_on_range (span_range_derivation R A) fun x ↦ by
      rw [mapSemilinearOfRingHom_D]
      dsimp only [ψ]
      rw [congrFun (LinearMap.coe_toSemilinearMapOfCompHom _ _) (D R A x)]
      exact (KaehlerDifferential.map_D R R' A B x).symm
  exact (LinearMap.congr_fun h ω).trans
    (congrFun (LinearMap.coe_toSemilinearMapOfCompHom _ _) ω)

end RingHom

section AlgHom

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- **The map of Kähler differentials along an `R`-algebra homomorphism** `f : A →ₐ[R] B`,
characterised by `mapSemilinear f (D x) = D (f x)`. It is `f`-semilinear:
`mapSemilinear f (a • ω) = f a • mapSemilinear f ω` (`mapSemilinear_smul`).

This specializes `mapSemilinearOfRingHom` along the identity on `R`. -/
noncomputable def mapSemilinear (f : A →ₐ[R] B) : Ω[A⁄R] →ₛₗ[f.toRingHom] Ω[B⁄R] :=
  mapSemilinearOfRingHom (RingHom.id R) f.toRingHom
    (f.comp_algebraMap.trans (RingHom.comp_id _).symm)

/-- Along the identity on the base ring, `mapSemilinearOfRingHom` for an `R`-algebra
homomorphism `f : A →ₐ[R] B` equals `mapSemilinear f`. -/
theorem mapSemilinearOfRingHom_toRingHom (f : A →ₐ[R] B)
    (hf : f.toRingHom.comp (algebraMap R A) = (algebraMap R B).comp (RingHom.id R)) :
    mapSemilinearOfRingHom (RingHom.id R) f.toRingHom hf = mapSemilinear f :=
  (rfl)

/-- `mapSemilinear f` sends `D x` to `D (f x)`. -/
@[simp]
theorem mapSemilinear_D (f : A →ₐ[R] B) (x : A) : mapSemilinear f (D R A x) = D R B (f x) := by
  have hf : f.toRingHom.comp (algebraMap R A) = (algebraMap R B).comp (RingHom.id R) :=
    f.comp_algebraMap.trans (RingHom.comp_id _).symm
  rw [← mapSemilinearOfRingHom_toRingHom f hf, mapSemilinearOfRingHom_D,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The semilinearity law of `mapSemilinear`, stated with `f` applied rather than
`f.toRingHom`.

This is not interchangeable with the generic `map_smulₛₗ`: that lemma produces the coefficient
`f.toRingHom a`, which is only *definitionally* `f a`, and it carries no `@[simp]` attribute, so
`simp` alone leaves `mapSemilinear f (a • ω)` untouched. This is the simp-normal form. -/
@[simp]
theorem mapSemilinear_smul (f : A →ₐ[R] B) (a : A) (ω : Ω[A⁄R]) :
    mapSemilinear f (a • ω) = f a • mapSemilinear f ω :=
  (mapSemilinear f).map_smulₛₗ a ω

/-- The map along the identity is the identity, as (plainly linear) maps. -/
theorem mapSemilinear_id :
    (mapSemilinear (AlgHom.id R A) : Ω[A⁄R] →ₗ[A] Ω[A⁄R]) = LinearMap.id := by
  have hid : (AlgHom.id R A).toRingHom.comp (algebraMap R A) =
      (algebraMap R A).comp (RingHom.id R) :=
    (AlgHom.id R A).comp_algebraMap.trans (RingHom.comp_id _).symm
  rw [← mapSemilinearOfRingHom_toRingHom (AlgHom.id R A) hid]
  -- `(AlgHom.id R A).toRingHom` is definitionally `RingHom.id A`.
  exact mapSemilinearOfRingHom_id

/-- The map along the identity fixes every differential. -/
@[simp]
theorem mapSemilinear_id_apply (ω : Ω[A⁄R]) : mapSemilinear (AlgHom.id R A) ω = ω :=
  DFunLike.congr_fun mapSemilinear_id ω

/-- Functoriality of `mapSemilinear`, at map level. -/
theorem mapSemilinear_comp (f : B →ₐ[R] C) (g : A →ₐ[R] B) :
    mapSemilinear (f.comp g) = (mapSemilinear f).comp (mapSemilinear g) := by
  have hfg : (f.comp g).toRingHom.comp (algebraMap R A) = (algebraMap R C).comp (RingHom.id R) :=
    (f.comp g).comp_algebraMap.trans (RingHom.comp_id _).symm
  have hf : f.toRingHom.comp (algebraMap R B) = (algebraMap R C).comp (RingHom.id R) :=
    f.comp_algebraMap.trans (RingHom.comp_id _).symm
  have hg : g.toRingHom.comp (algebraMap R A) = (algebraMap R B).comp (RingHom.id R) :=
    g.comp_algebraMap.trans (RingHom.comp_id _).symm
  rw [← mapSemilinearOfRingHom_toRingHom (f.comp g) hfg,
    ← mapSemilinearOfRingHom_toRingHom f hf,
    ← mapSemilinearOfRingHom_toRingHom g hg]
  let : RingHomCompTriple g.toRingHom f.toRingHom (f.comp g).toRingHom := ⟨rfl⟩
  -- `(RingHom.id R).comp (RingHom.id R)` is definitionally `RingHom.id R`.
  exact mapSemilinearOfRingHom_comp (f := RingHom.id R) (f' := RingHom.id R) _ _

/-- `mapSemilinear` is functorial: mapping along `f.comp g` is mapping along `g`, then along
`f`. -/
@[simp]
theorem mapSemilinear_comp_apply (f : B →ₐ[R] C) (g : A →ₐ[R] B) (ω : Ω[A⁄R]) :
    mapSemilinear (f.comp g) ω = mapSemilinear f (mapSemilinear g ω) :=
  DFunLike.congr_fun (mapSemilinear_comp f g) ω

/-- Mapping along `e.symm` and then along `e` fixes every differential. -/
@[simp]
theorem mapSemilinear_apply_symm_apply (e : A ≃ₐ[R] B) (ω : Ω[B⁄R]) :
    mapSemilinear e.toAlgHom (mapSemilinear e.symm.toAlgHom ω) = ω := by
  rw [← mapSemilinear_comp_apply, AlgEquiv.comp_symm, mapSemilinear_id_apply]

/-- Mapping along `e` and then along `e.symm` fixes every differential. -/
@[simp]
theorem mapSemilinear_symm_apply_apply (e : A ≃ₐ[R] B) (ω : Ω[A⁄R]) :
    mapSemilinear e.symm.toAlgHom (mapSemilinear e.toAlgHom ω) = ω :=
  mapSemilinear_apply_symm_apply e.symm ω

private theorem span_singleton_mapSemilinear_eq_top_of_eq_top (e : A ≃ₐ[R] B) {ω : Ω[A⁄R]}
    (h : Submodule.span A {ω} = ⊤) : Submodule.span B {mapSemilinear e.toAlgHom ω} = ⊤ := by
  rw [Submodule.span_singleton_eq_top_iff] at h ⊢
  intro ξ
  -- Write the transport of `ξ` back to `A` as a multiple of `ω`, then transport forward again.
  obtain ⟨c, hc⟩ := h (mapSemilinear e.symm.toAlgHom ξ)
  refine ⟨e c, ?_⟩
  rw [← mapSemilinear_apply_symm_apply e ξ, ← hc, mapSemilinear_smul, AlgEquiv.toAlgHom_apply]

/-- A single differential `ω` generates the Kähler differentials exactly when its transport
`mapSemilinear e ω` along an algebra isomorphism `e` does. -/
theorem span_singleton_mapSemilinear_eq_top_iff (e : A ≃ₐ[R] B) (ω : Ω[A⁄R]) :
    Submodule.span B {mapSemilinear e.toAlgHom ω} = ⊤ ↔ Submodule.span A {ω} = ⊤ :=
  ⟨fun h ↦ by
    simpa only [mapSemilinear_symm_apply_apply] using
      span_singleton_mapSemilinear_eq_top_of_eq_top e.symm h,
    span_singleton_mapSemilinear_eq_top_of_eq_top e⟩

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- **The isomorphism of Kähler differentials along an `R`-algebra isomorphism**
`e : A ≃ₐ[R] B`: `mapSemilinear e` and `mapSemilinear e.symm` are mutually inverse, so they form an
`e`-semilinear equivalence. -/
noncomputable def mapSemilinearEquiv (e : A ≃ₐ[R] B) :
    Ω[A⁄R] ≃ₛₗ[(e.toRingEquiv : A →+* B)] Ω[B⁄R] where
  __ := mapSemilinear e.toAlgHom
  invFun := mapSemilinear e.symm.toAlgHom
  left_inv := mapSemilinear_symm_apply_apply e
  right_inv := mapSemilinear_apply_symm_apply e

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- `mapSemilinearEquiv e` is `mapSemilinear e`. -/
@[simp]
theorem mapSemilinearEquiv_apply (e : A ≃ₐ[R] B) (ω : Ω[A⁄R]) :
    mapSemilinearEquiv e ω = mapSemilinear e.toAlgHom ω :=
  (rfl)

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The inverse of `mapSemilinearEquiv e` is `mapSemilinear e.symm`. -/
@[simp]
theorem mapSemilinearEquiv_symm_apply (e : A ≃ₐ[R] B) (ω : Ω[B⁄R]) :
    (mapSemilinearEquiv e).symm ω = mapSemilinear e.symm.toAlgHom ω :=
  (rfl)

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- If the Kähler differentials of `B` over `R` are free on an index type `ι`, so are those of an
isomorphic `R`-algebra `A`: compose `mapSemilinearEquiv e` with the coordinatewise transport
along `e.symm`. -/
theorem nonempty_linearEquiv_pi_of_algEquiv {ι : Type*} (e : A ≃ₐ[R] B)
    (h : Nonempty (Ω[B⁄R] ≃ₗ[B] (ι → B))) : Nonempty (Ω[A⁄R] ≃ₗ[A] (ι → A)) := by
  obtain ⟨g⟩ := h
  let p : (ι → B) ≃ₛₗ[(e.toRingEquiv.symm : B →+* A)] (ι → A) :=
    { toFun v i := e.symm (v i)
      invFun v i := e (v i)
      map_add' _ _ := funext fun _ ↦ map_add e.symm _ _
      map_smul' _ _ := funext fun _ ↦ map_mul e.symm _ _
      left_inv _ := funext fun _ ↦ e.apply_symm_apply _
      right_inv _ := funext fun _ ↦ e.symm_apply_apply _ }
  exact ⟨((mapSemilinearEquiv e).trans g).trans p⟩

/-- On a tower, `mapSemilinear` along the structure map is Mathlib's `KaehlerDifferential.map`
— the sense in which this construction extends the tower functoriality to arbitrary algebra
homomorphisms. -/
@[simp]
theorem mapSemilinear_toAlgHom_apply [Algebra A B] [IsScalarTower R A B] (ω : Ω[A⁄R]) :
    mapSemilinear (IsScalarTower.toAlgHom R A B) ω = KaehlerDifferential.map R R A B ω := by
  have h : (IsScalarTower.toAlgHom R A B).toRingHom.comp (algebraMap R A) =
      (algebraMap R B).comp (RingHom.id R) :=
    (IsScalarTower.toAlgHom R A B).comp_algebraMap.trans (RingHom.comp_id _).symm
  rw [← mapSemilinearOfRingHom_toRingHom (IsScalarTower.toAlgHom R A B) h]
  -- `RingHom.id R` is definitionally `algebraMap R R` (`Algebra.algebraMap_self`), and
  -- `(IsScalarTower.toAlgHom R A B).toRingHom` is definitionally `algebraMap A B`
  -- (`IsScalarTower.coe_toAlgHom`); dependent typing of the square proof blocks rewriting.
  exact mapSemilinearOfRingHom_algebraMap_apply (R := R) (R' := R) (A := A) (B := B) ω

end AlgHom

end

end KaehlerDifferential
