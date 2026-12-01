/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Intertwining.Tprod
public import TauCeti.RepresentationTheory.LinearCharacter.WeightSpace

/-!
# Intertwining maps between tensor products of lines

Let `χ : G →* kˣ` be a linear character and `Representation.ofLinearCharacter χ` its line. An
intertwining map out of the line of `χ` into a representation `τ` is determined by the image of
`1`, which is a vector on which `G` acts through `χ`; conversely every such vector `u` gives the
intertwining map `c ↦ c • u`. So `Hom_G(χ, τ)` is the weight space of `χ` in `τ`.

The tensor product of the lines of `χ₁` and `χ₂` is the line of `χ₁ χ₂`, along the multiplication
`k ⊗ k ≃ k`. Combining the two, the intertwining maps `χ₁ ⊗ χ₂ → τ` are identified with the
weight space of `χ₁ χ₂` in `τ` by evaluation at `1 ⊗ 1`. For a third line `ψ` this is the
simplest model space `Hom_G(χ₁ ⊗ χ₂, ψ)` of a restriction problem:

* if `χ₁ χ₂ = ψ`, evaluation at `1 ⊗ 1` is a linear equivalence with `k`, whose inverse sends `c`
  to `x ⊗ y ↦ x * y * c`; in particular the model has rank `1`;
* if `χ₁ χ₂ ≠ ψ` and `k` has no zero divisors, the model is zero.

For instance, the circle group `U(1)` acting on two lines by `z` and `z⁻¹` has a one-dimensional
space of invariant functionals on their tensor product, while acting by `z` on both lines it has
none. More generally, for any representations `ρ` and `σ`, an intertwining map `ρ ⊗ σ → ψ` vanishes
on `v ⊗ w` as soon as some `g` fixes `v` and `w` while `ψ g ≠ 1`.

## Main definitions

* `Representation.intertwiningMapOfLinearCharacterEquiv`: `Hom_G(χ, τ)` is the weight space of
  `χ` in `τ`, by evaluation at `1`.
* `Representation.ofLinearCharacterTprodEquiv`: the tensor product of the lines of `χ₁` and `χ₂`
  is the line of `χ₁ χ₂`.
* `Representation.intertwiningMapOfLinearCharacterTprodEquiv`: `Hom_G(χ₁ ⊗ χ₂, τ)` is the weight
  space of `χ₁ χ₂` in `τ`, by evaluation at `1 ⊗ 1`.
* `Representation.intertwiningMapOfLinearCharacterTprodEquivOfMulEq`: for `χ₁ χ₂ = ψ`,
  `Hom_G(χ₁ ⊗ χ₂, ψ)` is `k`, by evaluation at `1 ⊗ 1`.

## Main results

* `Representation.subsingleton_intertwiningMap_ofLinearCharacter_tprod`: for `χ₁ χ₂ ≠ ψ`, the
  only intertwining map `χ₁ ⊗ χ₂ → ψ` is zero.
* `Representation.finrank_intertwiningMap_ofLinearCharacter_tprod`: over a commutative domain, the
  space of intertwining maps `χ₁ ⊗ χ₂ → ψ` has rank `1` if `χ₁ χ₂ = ψ` and `0` otherwise.
* `Representation.IntertwiningMap.apply_tmul_eq_zero_of_apply_eq_self`: an intertwining map into
  the line of `ψ` vanishes on `v ⊗ w` when some `g` with `ψ g ≠ 1` fixes `v` and `w`.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §14.
-/

public section

open Module TensorProduct

namespace Representation

variable {k G U : Type*} [Monoid G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid U] [Module k U]

/-- **Intertwining maps out of a line are weight vectors.** An intertwining map from the line of a
linear character `χ` to a representation `τ` is determined by the image of `1`, which lies in the
weight space of `χ`; the inverse sends a weight vector `u` to `c ↦ c • u`. -/
noncomputable def intertwiningMapOfLinearCharacterEquiv (χ : G →* kˣ)
    (τ : Representation k G U) :
    IntertwiningMap (ofLinearCharacter χ) τ ≃ₗ[k] τ.weightSpace ((Units.coeHom k).comp χ) where
  toFun f := ⟨f 1, mem_weightSpace.2 fun g ↦ by
    rw [← f.isIntertwining, ofLinearCharacter_apply, mul_one, MonoidHom.comp_apply,
      Units.coeHom_apply]
    simpa using f.toLinearMap.map_smul (χ g : k) 1⟩
  invFun u := (LinearMap.toSpanSingleton k U u).intertwiningMap_of_isIntertwiningMap _ _
    fun g c ↦ by
      have hu := mem_weightSpace.1 u.property g
      simp only [MonoidHom.comp_apply, Units.coeHom_apply] at hu
      simp [map_smul, hu, smul_smul, mul_comm]
  map_add' f f' := rfl
  map_smul' c f := rfl
  left_inv f := IntertwiningMap.ext <| LinearMap.ext fun c ↦ by
    simp [← map_smul]
  right_inv u := Subtype.ext (by simp)

@[simp]
theorem coe_intertwiningMapOfLinearCharacterEquiv_apply (χ : G →* kˣ)
    (τ : Representation k G U) (f : IntertwiningMap (ofLinearCharacter χ) τ) :
    (intertwiningMapOfLinearCharacterEquiv χ τ f : U) = f 1 :=
  (rfl)

@[simp]
theorem intertwiningMapOfLinearCharacterEquiv_symm_apply_apply (χ : G →* kˣ)
    (τ : Representation k G U) (u : τ.weightSpace ((Units.coeHom k).comp χ)) (c : k) :
    (intertwiningMapOfLinearCharacterEquiv χ τ).symm u c = c • (u : U) :=
  (rfl)

/-- **The tensor product of two lines is the line of the product character**, along the
multiplication `TensorProduct.lid k k : k ⊗ k ≃ k`. This is the unbundled form of
`FDRep.ofTensorOfIso`, over any commutative semiring. -/
noncomputable def ofLinearCharacterTprodEquiv (χ₁ χ₂ : G →* kˣ) :
    ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)).Equiv (ofLinearCharacter (χ₁ * χ₂)) :=
  .mk (_root_.TensorProduct.lid k k) fun g ↦ LinearMap.ext fun x ↦ by
    simpa [mul_assoc] using lid_ofLinearCharacter_tprod_apply χ₁ (ofLinearCharacter χ₂) g x

@[simp]
theorem ofLinearCharacterTprodEquiv_tmul (χ₁ χ₂ : G →* kˣ) (x y : k) :
    ofLinearCharacterTprodEquiv χ₁ χ₂ (x ⊗ₜ y) = x * y :=
  (rfl)

@[simp]
theorem ofLinearCharacterTprodEquiv_symm_apply (χ₁ χ₂ : G →* kˣ) (x : k) :
    (ofLinearCharacterTprodEquiv χ₁ χ₂).symm x = 1 ⊗ₜ x :=
  (rfl)

/-- **Intertwining maps out of a tensor product of two lines are weight vectors.** Evaluation at
`1 ⊗ 1` identifies the intertwining maps from the tensor product of the lines of `χ₁` and `χ₂` to
a representation `τ` with the weight space of `χ₁ χ₂` in `τ`. -/
noncomputable def intertwiningMapOfLinearCharacterTprodEquiv (χ₁ χ₂ : G →* kˣ)
    (τ : Representation k G U) :
    IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) τ ≃ₗ[k]
      τ.weightSpace ((Units.coeHom k).comp (χ₁ * χ₂)) :=
  (Equiv.intertwiningMapCongr (ofLinearCharacterTprodEquiv χ₁ χ₂) (Equiv.refl τ)).trans
    (intertwiningMapOfLinearCharacterEquiv (χ₁ * χ₂) τ)

@[simp]
theorem coe_intertwiningMapOfLinearCharacterTprodEquiv_apply (χ₁ χ₂ : G →* kˣ)
    (τ : Representation k G U)
    (f : IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) τ) :
    (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ τ f : U) = f (1 ⊗ₜ 1) := by
  simp [intertwiningMapOfLinearCharacterTprodEquiv]

@[simp]
theorem intertwiningMapOfLinearCharacterTprodEquiv_symm_apply_tmul (χ₁ χ₂ : G →* kˣ)
    (τ : Representation k G U) (u : τ.weightSpace ((Units.coeHom k).comp (χ₁ * χ₂))) (x y : k) :
    (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ τ).symm u (x ⊗ₜ y) = (x * y) • (u : U) := by
  simp only [intertwiningMapOfLinearCharacterTprodEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, Equiv.intertwiningMapCongr_symm_apply,
    intertwiningMapOfLinearCharacterEquiv_symm_apply_apply, ofLinearCharacterTprodEquiv_tmul,
    map_smul]
  -- Mathlib has no `simp` lemma for `(Equiv.refl τ).symm`; `apply_symm_apply` removes it.
  rw [← Equiv.refl_apply (ρ := τ) ((Equiv.refl τ).symm u), Equiv.apply_symm_apply]

/-- **The model `Hom_G(χ₁ ⊗ χ₂, ψ)` is a line when `χ₁ χ₂ = ψ`.** Evaluation at `1 ⊗ 1` identifies
the intertwining maps from the tensor product of the lines of `χ₁` and `χ₂` to the line of `ψ`
with `k`; the inverse sends `c` to the map `x ⊗ y ↦ x * y * c`. -/
noncomputable def intertwiningMapOfLinearCharacterTprodEquivOfMulEq {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ = ψ) :
    IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) (ofLinearCharacter ψ)
      ≃ₗ[k] k :=
  (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ (ofLinearCharacter ψ)).trans
    (LinearEquiv.ofTop _ (h ▸ weightSpace_ofLinearCharacter_self (χ₁ * χ₂)))

@[simp]
theorem intertwiningMapOfLinearCharacterTprodEquivOfMulEq_apply {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ = ψ)
    (f : IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂))
      (ofLinearCharacter ψ)) :
    intertwiningMapOfLinearCharacterTprodEquivOfMulEq h f = f (1 ⊗ₜ 1) := by
  simp [intertwiningMapOfLinearCharacterTprodEquivOfMulEq]

@[simp]
theorem intertwiningMapOfLinearCharacterTprodEquivOfMulEq_symm_apply_tmul {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ = ψ) (c x y : k) :
    (intertwiningMapOfLinearCharacterTprodEquivOfMulEq h).symm c (x ⊗ₜ y) = x * y * c := by
  simp [intertwiningMapOfLinearCharacterTprodEquivOfMulEq, LinearEquiv.ofTop_symm_apply]

end CommSemiring

section CommRing

variable [CommRing k] [NoZeroDivisors k]

/-- **The model `Hom_G(χ₁ ⊗ χ₂, ψ)` is zero when `χ₁ χ₂ ≠ ψ`**, over a commutative ring without zero
divisors: the image of `1 ⊗ 1` would be a nonzero vector of the line of `ψ` on which `G` acts
through `χ₁ χ₂`. -/
theorem subsingleton_intertwiningMap_ofLinearCharacter_tprod {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ ≠ ψ) :
    Subsingleton
      (IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂))
        (ofLinearCharacter ψ)) := by
  have : Subsingleton
      ((ofLinearCharacter ψ).weightSpace ((Units.coeHom k).comp (χ₁ * χ₂))) := by
    rw [weightSpace_ofLinearCharacter_eq_bot (Ne.symm h)]
    infer_instance
  exact
    (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ (ofLinearCharacter ψ)).toEquiv.subsingleton

/-- **Equivariant functionals vanish on vectors fixed by an element acting nontrivially on the
target line.** If `g` fixes `v` and `w` and `ψ g ≠ 1`, every intertwining map from `ρ ⊗ σ` to the
line of `ψ` vanishes on `v ⊗ w`. -/
theorem IntertwiningMap.apply_tmul_eq_zero_of_apply_eq_self {V W : Type*} [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} {ψ : G →* kˣ}
    (f : IntertwiningMap (ρ.tprod σ) (ofLinearCharacter ψ)) {g : G} (hψ : ψ g ≠ 1) {v : V}
    {w : W} (hv : ρ g v = v) (hw : σ g w = w) : f (v ⊗ₜ w) = 0 := by
  have h := f.isIntertwining_tmul g v w
  rw [hv, hw, ofLinearCharacter_apply] at h
  have h' : ((ψ g : k) - 1) * f (v ⊗ₜ w) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 fun h1 ↦ hψ (Units.val_eq_one.1 h1))

end CommRing

/-- **The dimension of the model `Hom_G(χ₁ ⊗ χ₂, ψ)`.** Over a commutative domain, the
intertwining maps from the tensor product of the lines of `χ₁` and `χ₂` to the line of `ψ` form a
free module of rank `1` if `χ₁ χ₂ = ψ`, and the zero module otherwise. -/
theorem finrank_intertwiningMap_ofLinearCharacter_tprod [CommRing k] [IsDomain k]
    (χ₁ χ₂ ψ : G →* kˣ)
    [Decidable (χ₁ * χ₂ = ψ)] :
    finrank k
        (IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂))
          (ofLinearCharacter ψ)) =
      if χ₁ * χ₂ = ψ then 1 else 0 := by
  split_ifs with h
  · rw [(intertwiningMapOfLinearCharacterTprodEquivOfMulEq h).finrank_eq, finrank_self]
  · have := subsingleton_intertwiningMap_ofLinearCharacter_tprod h
    exact finrank_zero_of_subsingleton

end Representation
