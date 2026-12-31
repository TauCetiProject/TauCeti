/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.RingTheory.Etale.Torsor.Basic
import TauCeti.RingTheory.Invariant.ModuleDescent
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Quadratic twists of an algebra with an involution

Let `w` be an involution of an `F`-algebra `A`, and `δ` a sign character of the automorphisms
of an `F`-algebra `M`. The twisted action on `A ⊗[F] M` applies `g` to the coefficients in `M`
and, when `δ g = -1`, also applies `w` to `A`. Maps intertwining the involutions remain
equivariant after twisting.

The *quadratic twist* of `A` by `w` along `δ` is the `F`-algebra of invariants of the twisted
action. When `M / F` is a finite Galois extension of fields, Galois descent shows that it is a
form of `A`: extending its scalars to `M` gives the `M`-algebra `A ⊗[F] M`, and this
identification carries the coefficient action to the twisted action. For the coordinate ring of an
affine variety `X` with an involution `w`, it is the coordinate ring of the twist of `X` by the
cocycle `g ↦ w ^ e`, where `δ g = (-1) ^ e`.

## Main definitions

* `AlgEquiv.quadraticTwistAction`: the action on `A ⊗[F] M` twisted by `w` along `δ`.
* `AlgEquiv.quadraticTwist`: the algebra of invariants of the twisted action.
* `AlgEquiv.quadraticTwistAut`: automorphisms of `A ⊗[F] M` commuting with the twisted action
  restrict to the twist.
* `AlgEquiv.quadraticTwistInvolution`: the involution of the twist induced by `w`.
* `AlgEquiv.quadraticTwistMap`: an algebra map intertwining two involutions induces a map of
  twists.
* `AlgEquiv.quadraticTwistCongr`: an isomorphism intertwining two involutions induces an
  isomorphism of twists.
* `AlgEquiv.quadraticTwistBaseChangeEquiv`: the twist becomes isomorphic to `A` over `M`, as an
  `M`-algebra.
* `AlgEquiv.equivQuadraticTwist`: an algebra that becomes isomorphic to `A ⊗[F] M` over `M`,
  compatibly with the twisted action, is isomorphic to the twist.
* `AlgEquiv.quadraticTwistInvariantsEquiv`: the invariants of `w` in `A` are the invariants of the
  induced involution in the twist.

## Main results

* `AlgEquiv.quadraticTwistBaseChangeEquiv_tensorProductCongr`: the coefficient action on the scalar
  extension of the twist is the twisted action on `A ⊗[F] M`.
* `AlgEquiv.quadraticTwist_one`: the twist along the trivial character is `A`.
* `AlgEquiv.existsUnique_equiv_quadraticTwist`: the twist is unique up to a unique isomorphism
  compatible with the identification with `A` over `M`.
* `AlgEquiv.quadraticTwistInvolution_eq_self_iff`: the involution of the twist has the same
  invariants as `w`.
* `AlgEquiv.isField_quadraticTwist`: the twist is a field if `A ⊗[F] M` is.
* `AlgEquiv.toSubalgebra_fixedField_quadraticTwistAction`: the twist is then the fixed field of the
  twisted action.
* `AlgEquiv.isIntegral_quadraticTwist`: `A ⊗[F] M` is integral over the twist if `M / F` has
  finitely many automorphisms.
-/

public section

open TensorProduct Algebra.TensorProduct

namespace AlgEquiv

section Action

variable {F A M : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
  [Semiring M] [Algebra F M] (w : A ≃ₐ[F] A) (hw : w * w = 1)
  (δ : (M ≃ₐ[F] M) →* ℤˣ)

/-- The action on a scalar extension twisted by the involution `w` along the character `δ`. -/
noncomputable def quadraticTwistAction : (M ≃ₐ[F] M) →* (A ⊗[F] M ≃ₐ[F] A ⊗[F] M) where
  toFun g := Algebra.TensorProduct.congr (if δ g = 1 then 1 else w) g
  map_one' := by
    simp only [map_one, ↓reduceIte]
    exact congr_refl
  map_mul' g h := by
    have hmul : (if δ (g * h) = 1 then 1 else w) =
        (if δ g = 1 then 1 else w) * (if δ h = 1 then 1 else w) := by
      rw [map_mul]
      rcases Int.units_eq_one_or (δ g) with hg | hg <;>
        rcases Int.units_eq_one_or (δ h) with hh | hh <;> simp [hg, hh, hw]
    rw [hmul]
    exact Algebra.TensorProduct.congr_trans _ _ h g

/-- The two factors of the twisted automorphism: the involution cocycle and the original
coefficient automorphism. -/
theorem quadraticTwistAction_apply (g : M ≃ₐ[F] M) :
    w.quadraticTwistAction hw δ g = Algebra.TensorProduct.congr (if δ g = 1 then 1 else w) g :=
  (rfl)

/-- On a pure tensor the sign controls the first factor, while `g` acts on the second. -/
@[simp]
theorem quadraticTwistAction_tmul (g : M ≃ₐ[F] M) (x : A) (c : M) :
    w.quadraticTwistAction hw δ g (x ⊗ₜ[F] c) = (if δ g = 1 then x else w x) ⊗ₜ[F] g c := by
  by_cases h : δ g = 1 <;> simp [quadraticTwistAction_apply, h, congr_apply]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The twisted action is semilinear over the coefficients `M`. -/
@[simp]
theorem quadraticTwistAction_algebraMap {M : Type*} [CommSemiring M] [Algebra F M]
    (δ : (M ≃ₐ[F] M) →* ℤˣ) (g : M ≃ₐ[F] M) (c : M) :
    w.quadraticTwistAction hw δ g (algebraMap M (A ⊗[F] M) c) = algebraMap M (A ⊗[F] M) (g c) := by
  simp [right_algebraMap_apply]

/-- The original involution commutes with the twisted action after scalar extension. -/
theorem commute_quadraticTwistAction (g : M ≃ₐ[F] M) :
    Commute (w.quadraticTwistAction hw δ g) (Algebra.TensorProduct.congr w (1 : M ≃ₐ[F] M)) := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine Algebra.TensorProduct.ext' fun x c ↦ ?_
  simp [AlgEquiv.mul_apply, congr_apply, apply_ite]

/-- A map intertwining two involutions intertwines their twists by the same character. -/
theorem quadraticTwistAction_map {B : Type*} [Semiring B] [Algebra F B]
    (v : B ≃ₐ[F] B) (hv : v * v = 1) (f : A →ₐ[F] B) (hf : ∀ x, f (w x) = v (f x))
    (g : M ≃ₐ[F] M) (z : A ⊗[F] M) :
    v.quadraticTwistAction hv δ g (Algebra.TensorProduct.map f (AlgHom.id F M) z) =
      Algebra.TensorProduct.map f (AlgHom.id F M) (w.quadraticTwistAction hw δ g z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x c => simp [apply_ite, hf]

section Twist

/-- **The quadratic twist** of an algebra `A` with an involution `w` along a sign character `δ` of
the automorphisms of `M / F`: the `F`-algebra of elements of `A ⊗[F] M` invariant under the
twisted action. -/
noncomputable def quadraticTwist : Subalgebra F (A ⊗[F] M) :=
  ⨅ g, AlgHom.equalizer (w.quadraticTwistAction hw δ g : A ⊗[F] M →ₐ[F] A ⊗[F] M)
    (AlgHom.id F (A ⊗[F] M))

/-- An element lies in the quadratic twist exactly when the twisted action fixes it. -/
theorem mem_quadraticTwist_iff {z : A ⊗[F] M} :
    z ∈ w.quadraticTwist hw δ ↔ ∀ g, w.quadraticTwistAction hw δ g z = z := by
  simp [quadraticTwist, Algebra.mem_iInf]

/-- The twisted action fixes every element of the quadratic twist. -/
@[simp]
theorem quadraticTwistAction_coe (g : M ≃ₐ[F] M) (x : w.quadraticTwist hw δ) :
    w.quadraticTwistAction hw δ g x = x :=
  (w.mem_quadraticTwist_iff hw δ).1 x.property g

/-- The invariants of the involution lie in every quadratic twist. -/
theorem tmul_one_mem_quadraticTwist {x : A} (hx : w x = x) :
    x ⊗ₜ[F] (1 : M) ∈ w.quadraticTwist hw δ := by
  simp [mem_quadraticTwist_iff, hx]

/-- The quadratic twist is a field as soon as the scalar extension `A ⊗[F] M` is one: the inverse
of an invariant element is invariant. -/
theorem isField_quadraticTwist (h : IsField (A ⊗[F] M)) : IsField (w.quadraticTwist hw δ) where
  exists_pair_ne := ⟨0, 1, fun h01 ↦ by
    have := h.nontrivial
    exact zero_ne_one (α := A ⊗[F] M) congr(($h01 : A ⊗[F] M))⟩
  mul_comm x y := Subtype.ext (h.mul_comm x y)
  mul_inv_cancel {x} hx := by
    obtain ⟨y, hy⟩ := h.mul_inv_cancel (a := (x : A ⊗[F] M)) (by simpa using hx)
    refine ⟨⟨y, (w.mem_quadraticTwist_iff hw δ).2 fun g ↦ ?_⟩, Subtype.ext hy⟩
    -- Both `y` and its image are inverse to the invariant element `x`.
    have hy' := congr(w.quadraticTwistAction hw δ g $hy)
    rw [map_mul, quadraticTwistAction_coe, map_one] at hy'
    exact (left_inv_eq_right_inv ((h.mul_comm _ _).trans hy) hy').symm

/-- **Automorphisms of the quadratic twist.** An automorphism of `A ⊗[F] M` commuting with the
twisted action restricts to the quadratic twist. -/
noncomputable def quadraticTwistAut :
    Subgroup.centralizer (Set.range (w.quadraticTwistAction hw δ)) →*
      (w.quadraticTwist hw δ ≃ₐ[F] w.quadraticTwist hw δ) :=
  (AlgEquiv.algHomUnitsEquiv F _).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun τ := ((τ : A ⊗[F] M ≃ₐ[F] A ⊗[F] M).toAlgHom.comp
          (w.quadraticTwist hw δ).val).codRestrict _ fun x ↦
        (w.mem_quadraticTwist_iff hw δ).2 fun g ↦ by
          have h := DFunLike.congr_fun
            (Subgroup.mem_centralizer_iff.1 τ.property _ ⟨g, rfl⟩) (x : A ⊗[F] M)
          simpa using h
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp }

/-- The automorphism of the twist induced by `τ` is the restriction of `τ`. -/
@[simp]
theorem coe_quadraticTwistAut_apply
    (τ : Subgroup.centralizer (Set.range (w.quadraticTwistAction hw δ)))
    (x : w.quadraticTwist hw δ) :
    (w.quadraticTwistAut hw δ τ x : A ⊗[F] M) = (τ : A ⊗[F] M ≃ₐ[F] A ⊗[F] M) x := by
  rw [quadraticTwistAut, AlgEquiv.algHomUnitsEquiv_comp_toHomUnits_apply]
  simp

/-- The involution `w` acts on its own quadratic twist, through the first factor. -/
noncomputable def quadraticTwistInvolution : w.quadraticTwist hw δ ≃ₐ[F] w.quadraticTwist hw δ :=
  w.quadraticTwistAut hw δ ⟨Algebra.TensorProduct.congr w 1, Subgroup.mem_centralizer_iff.mpr <| by
    rintro _ ⟨g, rfl⟩
    exact w.commute_quadraticTwistAction hw δ g⟩

/-- The involution of the twist is the restriction of `w ⊗ 1`. -/
@[simp]
theorem coe_quadraticTwistInvolution_apply (x : w.quadraticTwist hw δ) :
    (w.quadraticTwistInvolution hw δ x : A ⊗[F] M) =
      Algebra.TensorProduct.congr w (1 : M ≃ₐ[F] M) x := by
  simp [quadraticTwistInvolution]

/-- The induced automorphism of the twist is again an involution. -/
theorem quadraticTwistInvolution_mul_self :
    w.quadraticTwistInvolution hw δ * w.quadraticTwistInvolution hw δ = 1 := by
  have h : (Algebra.TensorProduct.congr w (1 : M ≃ₐ[F] M)).toAlgHom.comp
      (Algebra.TensorProduct.congr w (1 : M ≃ₐ[F] M)).toAlgHom = AlgHom.id F (A ⊗[F] M) :=
    Algebra.TensorProduct.ext' fun x c ↦ by simp [← AlgEquiv.mul_apply w w, hw]
  ext x
  simpa using DFunLike.congr_fun h (x : A ⊗[F] M)

variable {B : Type*} [Semiring B] [Algebra F B] (v : B ≃ₐ[F] B) (hv : v * v = 1)

/-- **Functoriality of the quadratic twist.** An algebra map intertwining two involutions induces
a map between their twists along the same character. -/
noncomputable def quadraticTwistMap (f : A →ₐ[F] B) (hf : ∀ x, f (w x) = v (f x)) :
    w.quadraticTwist hw δ →ₐ[F] v.quadraticTwist hv δ :=
  ((Algebra.TensorProduct.map f (AlgHom.id F M)).comp (w.quadraticTwist hw δ).val).codRestrict _
    fun x ↦ (v.mem_quadraticTwist_iff hv δ).2 fun g ↦ by
      simp [w.quadraticTwistAction_map hw δ v hv f hf]

/-- The map of twists is the restriction of the scalar extension of the original map. -/
@[simp]
theorem coe_quadraticTwistMap_apply (f : A →ₐ[F] B) (hf : ∀ x, f (w x) = v (f x))
    (x : w.quadraticTwist hw δ) :
    (w.quadraticTwistMap hw δ v hv f hf x : B ⊗[F] M) =
      Algebra.TensorProduct.map f (AlgHom.id F M) x :=
  (rfl)

/-- The identity induces the identity of the twist. -/
@[simp]
theorem quadraticTwistMap_id :
    w.quadraticTwistMap hw δ w hw (AlgHom.id F A) (fun _ ↦ by simp) = AlgHom.id F _ := by
  ext x
  simp

/-- The map of twists induced by a composite is the composite of the maps of twists. -/
theorem quadraticTwistMap_comp_quadraticTwistMap {C : Type*} [Semiring C] [Algebra F C]
    (u : C ≃ₐ[F] C) (hu : u * u = 1) (f : A →ₐ[F] B) (hf : ∀ x, f (w x) = v (f x))
    (f' : B →ₐ[F] C) (hf' : ∀ x, f' (v x) = u (f' x)) :
    (v.quadraticTwistMap hv δ u hu f' hf').comp (w.quadraticTwistMap hw δ v hv f hf) =
      w.quadraticTwistMap hw δ u hu (f'.comp f) (fun x ↦ by simp [hf, hf']) := by
  ext x
  simp only [AlgHom.comp_apply, coe_quadraticTwistMap_apply]
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]

/-- An isomorphism of algebras intertwining two involutions induces an isomorphism of their
twists along the same character. -/
noncomputable def quadraticTwistCongr (f : A ≃ₐ[F] B) (hf : ∀ x, f (w x) = v (f x)) :
    w.quadraticTwist hw δ ≃ₐ[F] v.quadraticTwist hv δ :=
  have hf₁ (x : A) : (f : A →ₐ[F] B) (w x) = v ((f : A →ₐ[F] B) x) := hf x
  have hf₂ (x : B) : (f.symm : B →ₐ[F] A) (v x) = w ((f.symm : B →ₐ[F] A) x) := by
    simp [symm_apply_eq, hf]
  .ofAlgHom (w.quadraticTwistMap hw δ v hv f hf₁) (v.quadraticTwistMap hv δ w hw f.symm hf₂)
    (by simp [quadraticTwistMap_comp_quadraticTwistMap])
    (by simp [quadraticTwistMap_comp_quadraticTwistMap])

/-- The isomorphism of twists is the restriction of the scalar extension of the original
isomorphism. -/
@[simp]
theorem coe_quadraticTwistCongr_apply (f : A ≃ₐ[F] B) (hf : ∀ x, f (w x) = v (f x))
    (x : w.quadraticTwist hw δ) :
    (w.quadraticTwistCongr hw δ v hv f hf x : B ⊗[F] M) =
      Algebra.TensorProduct.map (f : A →ₐ[F] B) (AlgHom.id F M) x :=
  (rfl)

/-- The inverse of the isomorphism of twists induced by `f` is induced by `f.symm`. -/
@[simp]
theorem quadraticTwistCongr_symm (f : A ≃ₐ[F] B) (hf : ∀ x, f (w x) = v (f x)) :
    (w.quadraticTwistCongr hw δ v hv f hf).symm =
      v.quadraticTwistCongr hv δ w hw f.symm fun x ↦ by simp [symm_apply_eq, hf] :=
  AlgEquiv.ext fun x ↦ (symm_apply_eq _).2 <| Subtype.ext <| by
    rw [coe_quadraticTwistCongr_apply, coe_quadraticTwistCongr_apply, ← AlgHom.comp_apply,
      ← Algebra.TensorProduct.map_comp]
    simp

/-- A map of twists commutes with the induced involutions. -/
theorem quadraticTwistInvolution_comp_quadraticTwistMap (f : A →ₐ[F] B)
    (hf : ∀ x, f (w x) = v (f x)) :
    (v.quadraticTwistInvolution hv δ).toAlgHom.comp (w.quadraticTwistMap hw δ v hv f hf) =
      (w.quadraticTwistMap hw δ v hv f hf).comp (w.quadraticTwistInvolution hw δ).toAlgHom := by
  have h : (Algebra.TensorProduct.congr v (1 : M ≃ₐ[F] M)).toAlgHom.comp
      (Algebra.TensorProduct.map f (AlgHom.id F M)) =
        (Algebra.TensorProduct.map f (AlgHom.id F M)).comp
          (Algebra.TensorProduct.congr w (1 : M ≃ₐ[F] M)).toAlgHom :=
    Algebra.TensorProduct.ext' fun x c ↦ by simp [hf]
  ext x
  simpa using DFunLike.congr_fun h (x : A ⊗[F] M)

/-- The isomorphism of twists commutes with the induced involutions. -/
theorem quadraticTwistCongr_quadraticTwistInvolution (f : A ≃ₐ[F] B)
    (hf : ∀ x, f (w x) = v (f x)) (x : w.quadraticTwist hw δ) :
    w.quadraticTwistCongr hw δ v hv f hf (w.quadraticTwistInvolution hw δ x) =
      v.quadraticTwistInvolution hv δ (w.quadraticTwistCongr hw δ v hv f hf x) :=
  Subtype.ext <| by
    have hf' (x : A) : (f : A →ₐ[F] B) (w x) = v ((f : A →ₐ[F] B) x) := hf x
    simpa using congrArg Subtype.val (DFunLike.congr_fun
      (w.quadraticTwistInvolution_comp_quadraticTwistMap hw δ v hv f hf') x).symm

/-- An element of the twist of `B` comes from the twist of `A` as soon as it comes from the scalar
extension of `A`. -/
theorem mem_range_quadraticTwistMap_iff (f : A →ₐ[F] B) (hf : ∀ x, f (w x) = v (f x))
    (hinj : Function.Injective (Algebra.TensorProduct.map f (AlgHom.id F M)))
    (x : v.quadraticTwist hv δ) :
    x ∈ (w.quadraticTwistMap hw δ v hv f hf).range ↔
      (x : B ⊗[F] M) ∈ (Algebra.TensorProduct.map f (AlgHom.id F M)).range := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, by simp⟩
  · rw [AlgHom.mem_range]
    rintro ⟨z, hz⟩
    have hmem : z ∈ w.quadraticTwist hw δ := (w.mem_quadraticTwist_iff hw δ).2 fun g ↦ hinj <| by
      rw [← w.quadraticTwistAction_map hw δ v hv f hf, hz, quadraticTwistAction_coe]
    exact ⟨⟨z, hmem⟩, Subtype.ext (by simpa using hz)⟩

end Twist

end Action

/-- The quadratic twist consists of the invariants of the twisted action, so `A ⊗[F] M` is integral
over it when `M / F` has finitely many automorphisms. -/
theorem isIntegral_quadraticTwist {F A M : Type*} [CommRing F] [CommRing A] [Algebra F A]
    [CommRing M] [Algebra F M] [Finite (M ≃ₐ[F] M)] (w : A ≃ₐ[F] A) (hw : w * w = 1)
    (δ : (M ≃ₐ[F] M) →* ℤˣ) : Algebra.IsIntegral (w.quadraticTwist hw δ) (A ⊗[F] M) := by
  have : Finite (w.quadraticTwistAction hw δ).range :=
    Set.finite_range (w.quadraticTwistAction hw δ)
  have : Algebra.IsInvariant (w.quadraticTwist hw δ) (A ⊗[F] M)
      (w.quadraticTwistAction hw δ).range := ⟨fun z hz ↦
    ⟨⟨z, (w.mem_quadraticTwist_iff hw δ).2 fun g ↦ hz ⟨_, g, rfl⟩⟩, rfl⟩⟩
  exact Algebra.IsInvariant.isIntegral _ _ (w.quadraticTwistAction hw δ).range

/-- When `A ⊗[F] M` is a field, the quadratic twist is the fixed field of the twisted action. -/
theorem toSubalgebra_fixedField_quadraticTwistAction {F A M : Type*} [Field F] [Ring A]
    [Algebra F A] [Ring M] [Algebra F M] (w : A ≃ₐ[F] A) (hw : w * w = 1)
    (δ : (M ≃ₐ[F] M) →* ℤˣ) (h : IsField (A ⊗[F] M)) :
    letI := h.toField
    (IntermediateField.fixedField (w.quadraticTwistAction hw δ).range).toSubalgebra =
      w.quadraticTwist hw δ := by
  let _ := h.toField
  ext z
  simp [IntermediateField.mem_fixedField_iff, mem_quadraticTwist_iff]

section Descent

variable {F A M : Type*} [Field F] [Ring A] [Algebra F A] [Field M] [Algebra F M] [IsGalois F M]
  (w : A ≃ₐ[F] A) (hw : w * w = 1) (δ : (M ≃ₐ[F] M) →* ℤˣ)

omit [IsGalois F M] in
/-- Multiplication of the twist by the constants. -/
private noncomputable def quadraticTwistLift : w.quadraticTwist hw δ ⊗[F] M →ₐ[F] A ⊗[F] M :=
  Algebra.TensorProduct.lift (w.quadraticTwist hw δ).val includeRight fun x c ↦ by
    simpa using commute_one_tmul_algebraMap (S := M) (x : A ⊗[F] M) c

omit [IsGalois F M] in
private theorem quadraticTwistLift_tmul (x : w.quadraticTwist hw δ) (c : M) :
    w.quadraticTwistLift hw δ (x ⊗ₜ[F] c) = (x : A ⊗[F] M) * ((1 : A) ⊗ₜ[F] c) := by
  simp [quadraticTwistLift]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- Galois descent for the twisted action: `A ⊗[F] M` is freely generated over `M` by the twist. -/
private theorem bijective_quadraticTwistLift [FiniteDimensional F M] :
    Function.Bijective (w.quadraticTwistLift hw δ) := by
  -- `A ⊗[F] M` is an `M`-module through its second factor; give it the twisted action.
  have hsmulM (c : M) (z : A ⊗[F] M) : c • z = z * ((1 : A) ⊗ₜ[F] c) := by
    rw [Algebra.smul_def, Algebra.commutes, right_algebraMap_apply]
  let _ : MulSemiringAction (M ≃ₐ[F] M) (A ⊗[F] M) :=
    MulSemiringAction.compHom _ (w.quadraticTwistAction hw δ)
  -- `MulSemiringAction.compHom` acts through the given homomorphism by definition.
  have hsmul (g : M ≃ₐ[F] M) (z : A ⊗[F] M) : g • z = w.quadraticTwistAction hw δ g z := rfl
  have : SMulCommClass (M ≃ₐ[F] M) F (A ⊗[F] M) := ⟨fun g c z ↦ by simp [hsmul]⟩
  have : SMulDistribClass (M ≃ₐ[F] M) M (A ⊗[F] M) := ⟨fun g c z ↦ by simp [hsmul, hsmulM]⟩
  obtain ⟨-, _, hfree⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp
    (inferInstance : TauCeti.Algebra.IsFiniteEtaleTorsor (M ≃ₐ[F] M) F M)
  have hfix : (Representation.ofDistribMulAction F (M ≃ₐ[F] M) (A ⊗[F] M)).invariants =
      Subalgebra.toSubmodule (w.quadraticTwist hw δ) := by
    ext z
    simp [mem_quadraticTwist_iff, hsmul]
  let e := (TensorProduct.comm F (w.quadraticTwist hw δ) M).trans <|
    ((LinearEquiv.ofEq _ _ hfix.symm).lTensor M).trans <|
      (TauCeti.MulSemiringAction.baseChangeInvariantsEquiv F M (M ≃ₐ[F] M) (A ⊗[F] M)
        hfree).restrictScalars F
  have he : (w.quadraticTwistLift hw δ).toLinearMap = e.toLinearMap :=
    TensorProduct.ext' fun x c ↦ by simp [e, hsmulM, quadraticTwistLift_tmul]
  exact congrArg DFunLike.coe he ▸ e.bijective

/-- **The quadratic twist is a form of `A`.** For a finite Galois extension `M / F`, extending the
scalars of the twist to `M` gives `A ⊗[F] M`, by `x ⊗ c ↦ x * (1 ⊗ c)`. This is an isomorphism of
`M`-algebras, where `M` acts through the second factors (`Algebra.TensorProduct.rightAlgebra`). -/
noncomputable def quadraticTwistBaseChangeEquiv [FiniteDimensional F M] :
    w.quadraticTwist hw δ ⊗[F] M ≃ₐ[M] A ⊗[F] M :=
  .ofCommutes (e := (AlgEquiv.ofBijective _ (w.bijective_quadraticTwistLift hw δ)).toRingEquiv)
    fun c ↦ (w.quadraticTwistLift_tmul hw δ 1 c).trans (one_mul _)

/-- The identification over `M` multiplies an element of the twist by a constant. -/
@[simp]
theorem quadraticTwistBaseChangeEquiv_tmul [FiniteDimensional F M] (x : w.quadraticTwist hw δ)
    (c : M) :
    w.quadraticTwistBaseChangeEquiv hw δ (x ⊗ₜ[F] c) =
      (x : A ⊗[F] M) * ((1 : A) ⊗ₜ[F] c) :=
  w.quadraticTwistLift_tmul hw δ x c

/-- **The cocycle of the twist.** The identification over `M` carries the coefficient action on
the scalar extension of the twist to the twisted action on `A ⊗[F] M`. -/
theorem quadraticTwistBaseChangeEquiv_tensorProductCongr [FiniteDimensional F M] (g : M ≃ₐ[F] M)
    (z : w.quadraticTwist hw δ ⊗[F] M) :
    w.quadraticTwistBaseChangeEquiv hw δ (Algebra.TensorProduct.congr (1 : _ ≃ₐ[F] _) g z) =
      w.quadraticTwistAction hw δ g (w.quadraticTwistBaseChangeEquiv hw δ z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x c => simp [congr_apply]

/-- **The twist along the trivial character is the algebra itself**, embedded by
`x ↦ x ⊗ 1`. -/
theorem quadraticTwist_one :
    w.quadraticTwist hw 1 = (includeLeft : A →ₐ[F] A ⊗[F] M).range := by
  have hle : (includeLeft : A →ₐ[F] A ⊗[F] M).range ≤ w.quadraticTwist hw 1 := by
    rintro _ ⟨x, rfl⟩
    simp [mem_quadraticTwist_iff]
  refine le_antisymm (fun z hz ↦ ?_) hle
  -- The coordinates of `z` in a basis of `A` over `F` are fixed by the Galois group.
  classical
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := M) (Module.Basis.ofVectorSpace F A)
  have he (g : M ≃ₐ[F] M) (t : A ⊗[F] M) (i) :
      e (w.quadraticTwistAction hw 1 g t) i = g (e t i) := by
    induction t with
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
    | tmul x c => simp [e]
  have hrange (i) : e z i ∈ Set.range (algebraMap F M) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun g ↦ by
      rw [← he, (w.mem_quadraticTwist_iff hw 1).1 hz g]
  rw [← e.symm_apply_apply z, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  refine sum_mem fun i _ ↦ ?_
  obtain ⟨c, hc⟩ := hrange i
  exact ⟨c • Module.Basis.ofVectorSpace F A i, by simp [← hc, Algebra.algebraMap_eq_smul_one]⟩

section Unique

variable {B : Type*} [Ring B] [Algebra F B]

/-- **Recognition of the quadratic twist.** If `B ⊗[F] M` is isomorphic to `A ⊗[F] M` by a map
carrying the coefficient action to the twisted action, then `B` is isomorphic to the quadratic
twist of `A`, by `b ↦ ψ (b ⊗ 1)`. -/
noncomputable def equivQuadraticTwist (ψ : B ⊗[F] M ≃ₐ[F] A ⊗[F] M)
    (hψ : ∀ (g : M ≃ₐ[F] M) (z : B ⊗[F] M),
      ψ (Algebra.TensorProduct.congr (1 : B ≃ₐ[F] B) g z) = w.quadraticTwistAction hw δ g (ψ z)) :
    B ≃ₐ[F] w.quadraticTwist hw δ :=
  .ofBijective
    ((ψ.toAlgHom.comp (includeLeft : B →ₐ[F] B ⊗[F] M)).codRestrict (w.quadraticTwist hw δ)
      fun b ↦ (w.mem_quadraticTwist_iff hw δ).2 fun g ↦ by simp [← hψ, congr_apply]) <| by
    refine ⟨fun b c h ↦ ?_, fun z ↦ ?_⟩
    · exact includeLeft_injective (S := F) (algebraMap F M).injective
        (ψ.injective (congrArg Subtype.val h))
    · -- The preimage of `z` in `B ⊗[F] M` is fixed by the coefficient action, so it lies in `B`.
      have hz : ψ.symm z ∈ (1 : B ≃ₐ[F] B).quadraticTwist (one_mul 1) (1 : (M ≃ₐ[F] M) →* ℤˣ) :=
        (mem_quadraticTwist_iff _ _ _).2 fun g ↦ ψ.injective <| by
          rw [quadraticTwistAction_apply, ite_self, hψ, ψ.apply_symm_apply,
            quadraticTwistAction_coe]
      rw [quadraticTwist_one] at hz
      obtain ⟨b, hb⟩ := hz
      exact ⟨b, Subtype.ext (ψ.symm_apply_eq.1 hb.symm).symm⟩

/-- The isomorphism with the quadratic twist sends `b` to `ψ (b ⊗ 1)`. -/
@[simp]
theorem coe_equivQuadraticTwist_apply (ψ : B ⊗[F] M ≃ₐ[F] A ⊗[F] M)
    (hψ : ∀ (g : M ≃ₐ[F] M) (z : B ⊗[F] M),
      ψ (Algebra.TensorProduct.congr (1 : B ≃ₐ[F] B) g z) = w.quadraticTwistAction hw δ g (ψ z))
    (b : B) : (w.equivQuadraticTwist hw δ ψ hψ b : A ⊗[F] M) = ψ (b ⊗ₜ[F] 1) :=
  (rfl)

/-- **Uniqueness of the quadratic twist.** Let `ψ` be an isomorphism of `M`-algebras from
`B ⊗[F] M` to `A ⊗[F] M` carrying the coefficient action to the twisted action. Then there is
exactly one isomorphism of `B` with the quadratic twist that induces `ψ` over `M`. -/
theorem existsUnique_equiv_quadraticTwist [FiniteDimensional F M] (ψ : B ⊗[F] M ≃ₐ[M] A ⊗[F] M)
    (hψ : ∀ (g : M ≃ₐ[F] M) (z : B ⊗[F] M),
      ψ (Algebra.TensorProduct.congr (1 : B ≃ₐ[F] B) g z) = w.quadraticTwistAction hw δ g (ψ z)) :
    ∃! e : B ≃ₐ[F] w.quadraticTwist hw δ, ∀ z,
      w.quadraticTwistBaseChangeEquiv hw δ
        (Algebra.TensorProduct.congr e (1 : M ≃ₐ[F] M) z) = ψ z := by
  have hcoe (b : B) :
      (w.equivQuadraticTwist hw δ (ψ.restrictScalars F) hψ b : A ⊗[F] M) = ψ (b ⊗ₜ[F] 1) :=
    w.coe_equivQuadraticTwist_apply hw δ (ψ.restrictScalars F) hψ b
  refine ⟨w.equivQuadraticTwist hw δ (ψ.restrictScalars F) hψ, fun z ↦ ?_, fun e he ↦ ?_⟩
  · induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b c =>
      have hc : ψ ((1 : B) ⊗ₜ[F] c) = (1 : A) ⊗ₜ[F] c := ψ.commutes c
      calc w.quadraticTwistBaseChangeEquiv hw δ (Algebra.TensorProduct.congr
            (w.equivQuadraticTwist hw δ (ψ.restrictScalars F) hψ) (1 : M ≃ₐ[F] M) (b ⊗ₜ[F] c))
        _ = ψ (b ⊗ₜ[F] 1) * (1 : A) ⊗ₜ[F] c := by
          simp only [congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
            AlgEquiv.one_apply, quadraticTwistBaseChangeEquiv_tmul, hcoe]
        _ = ψ (b ⊗ₜ[F] 1) * ψ (1 ⊗ₜ[F] c) := by rw [hc]
        _ = ψ (b ⊗ₜ[F] c) := by rw [← map_mul, tmul_mul_tmul, mul_one, one_mul]
  · refine AlgEquiv.ext fun b ↦ Subtype.ext ?_
    rw [hcoe, ← he]
    simp [congr_apply, ← one_def]

end Unique

section Invariants

/-- **The invariants of the involution of the twist** are the invariants of `w` in `A`, embedded
by `a ↦ a ⊗ 1`: twisting by `w` does not change the quotient by `w`. -/
theorem quadraticTwistInvolution_eq_self_iff (x : w.quadraticTwist hw δ) :
    w.quadraticTwistInvolution hw δ x = x ↔ ∃ a : A, w a = a ∧ a ⊗ₜ[F] (1 : M) = x := by
  rw [Subtype.ext_iff, coe_quadraticTwistInvolution_apply]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · -- An element fixed by `w` and by the twisted action is fixed by the coefficient action.
    have hx1 : (x : A ⊗[F] M) ∈ w.quadraticTwist hw 1 :=
      (w.mem_quadraticTwist_iff hw 1).2 fun g ↦ by
        have hg := w.quadraticTwistAction_coe hw δ g x
        rcases Int.units_eq_one_or (δ g) with h | h
        · simpa [quadraticTwistAction_apply, h] using hg
        · have hcomp : Algebra.TensorProduct.congr w g (x : A ⊗[F] M) =
              Algebra.TensorProduct.congr (1 : A ≃ₐ[F] A) g
                (Algebra.TensorProduct.congr w (1 : M ≃ₐ[F] M) x) := by
            -- `w.trans 1` is `w` and `(1 : M ≃ₐ[F] M).trans g` is `g` by definition.
            rw [← AlgEquiv.trans_apply, ← Algebra.TensorProduct.congr_trans]
            rfl
          simpa [quadraticTwistAction_apply, h, hcomp, hx] using hg
    rw [quadraticTwist_one] at hx1
    obtain ⟨a, ha⟩ := hx1
    refine ⟨a, includeLeft_injective (S := F) (B := M) (algebraMap F M).injective ?_, ha⟩
    simpa [← ha, congr_apply] using hx
  · rintro ⟨a, ha, h⟩
    simp [← h, congr_apply, ha]

/-- **Twisting by `w` does not change the quotient by `w`.** The algebra of invariants of `w` in
`A` is isomorphic to the algebra of invariants of the induced involution in the quadratic twist, by
`a ↦ a ⊗ 1`. -/
noncomputable def quadraticTwistInvariantsEquiv :
    AlgHom.equalizer (w : A →ₐ[F] A) (AlgHom.id F A) ≃ₐ[F]
      AlgHom.equalizer (w.quadraticTwistInvolution hw δ : _ →ₐ[F] w.quadraticTwist hw δ)
        (AlgHom.id F _) :=
  .ofBijective
    ((((includeLeft : A →ₐ[F] A ⊗[F] M).comp (Subalgebra.val _)).codRestrict
      (w.quadraticTwist hw δ) fun a ↦ w.tmul_one_mem_quadraticTwist hw δ a.property).codRestrict _
        fun a ↦ (w.quadraticTwistInvolution_eq_self_iff hw δ _).2 ⟨a, a.property, rfl⟩) <| by
    refine ⟨fun a b h ↦ Subtype.ext ?_, fun x ↦ ?_⟩
    · exact includeLeft_injective (S := F) (B := M) (algebraMap F M).injective
        congr((($h : w.quadraticTwist hw δ) : A ⊗[F] M))
    · obtain ⟨a, ha, hx⟩ := (w.quadraticTwistInvolution_eq_self_iff hw δ x).1 x.property
      exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext hx)⟩

/-- The identification of invariants is `a ↦ a ⊗ 1`. -/
@[simp]
theorem coe_quadraticTwistInvariantsEquiv_apply
    (a : AlgHom.equalizer (w : A →ₐ[F] A) (AlgHom.id F A)) :
    ((w.quadraticTwistInvariantsEquiv hw δ a : w.quadraticTwist hw δ) : A ⊗[F] M) =
      (a : A) ⊗ₜ[F] (1 : M) :=
  (rfl)

end Invariants

end Descent

end AlgEquiv
