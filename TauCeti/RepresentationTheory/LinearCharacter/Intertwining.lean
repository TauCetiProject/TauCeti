/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.LinearCharacter.WeightSpace
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Intertwining maps between tensor products of lines

Let `χ : G →* kˣ` be a linear character and `Representation.ofLinearCharacter χ` its line. An
intertwining map out of the line of `χ` into a representation `τ` is determined by the image of
`1`, which is a vector on which `G` acts through `χ`; conversely every such vector `u` gives the
intertwining map `c ↦ c • u`. So `Hom_G(χ, τ)` is the weight space of `χ` in `τ`.

The tensor product of the lines of `χ₁` and `χ₂` is the line of `χ₁ χ₂`, along the multiplication
`k ⊗ k ≃ k` (`Representation.ofLinearCharacterTprodEquiv`). Combining the two, the intertwining
maps `χ₁ ⊗ χ₂ → τ` are identified with the weight space of `χ₁ χ₂` in `τ` by evaluation at
`1 ⊗ 1`. For a third line `ψ` this is the simplest model space `Hom_G(χ₁ ⊗ χ₂, ψ)` of a
restriction problem:

* if `χ₁ χ₂ = ψ`, evaluation at `1 ⊗ 1` is a linear equivalence with `k`, whose inverse sends `c`
  to `x ⊗ y ↦ x * y * c`; in particular the model has rank `1`;
* if `χ₁ χ₂ ≠ ψ` and `k` has no zero divisors, the model is zero.

For instance, the circle group `U(1)` acting on two lines by `z` and `z⁻¹` has a one-dimensional
space of invariant functionals on their tensor product, while acting by `z` on both lines it has
none. More generally, over a commutative ring without zero divisors, an intertwining map from
any representation to the line of `ψ` vanishes on every vector fixed by some `g` with `ψ g ≠ 1`;
in particular an intertwining map `ρ ⊗ σ → ψ` vanishes on `v ⊗ w` as soon as some such `g` fixes
`v` and `w`.

Dually, for a representation `ρ` of a group, an intertwining map from `ρ` to the line of `χ` is a
linear form `ℓ` with `ℓ (ρ g v) = χ g * ℓ v`, that is, a `χ⁻¹`-eigenvector of the contragredient
of `ρ`.

## Main definitions

* `Representation.intertwiningMapOfLinearCharacterEquiv`: `Hom_G(χ, τ)` is the weight space of
  `χ` in `τ`, by evaluation at `1`.
* `Representation.dualCharEigenspaceEquiv`: `Hom_G(ρ, χ)` is the `χ⁻¹`-eigenspace of the
  contragredient of `ρ`.
* `Representation.intertwiningMapOfLinearCharacterTprodEquiv`: `Hom_G(χ₁ ⊗ χ₂, τ)` is the weight
  space of `χ₁ χ₂` in `τ`, by evaluation at `1 ⊗ 1`.
* `Representation.intertwiningMapOfLinearCharacterTprodEquivOfMulEq`: for `χ₁ χ₂ = ψ`,
  `Hom_G(χ₁ ⊗ χ₂, ψ)` is `k`, by evaluation at `1 ⊗ 1`.

## Main results

* `Representation.subsingleton_intertwiningMap_ofLinearCharacter_tprod`: for `χ₁ χ₂ ≠ ψ`, the
  only intertwining map `χ₁ ⊗ χ₂ → ψ` is zero.
* `Representation.finrank_intertwiningMap_ofLinearCharacter_tprod`: over a commutative domain, the
  space of intertwining maps `χ₁ ⊗ χ₂ → ψ` has `finrank` `1` if `χ₁ χ₂ = ψ` and `0` otherwise.
* `Representation.IntertwiningMap.apply_eq_zero_of_apply_eq_self`: an intertwining map into the
  line of `ψ` vanishes on every vector fixed by some `g` with `ψ g ≠ 1`;
  `Representation.IntertwiningMap.apply_tmul_eq_zero_of_apply_eq_self` is its form on `v ⊗ w`.
* `Representation.nontrivial_intertwiningMap_ofLinearCharacter_iff`: over a domain, there is a
  nonzero intertwining map between two lines exactly when their characters agree.
* `Representation.exists_equiv_ofLinearCharacter_of_finrank_eq_one`: a representation on a free
  module of rank one is the line of a linear character.
* `Representation.isIrreducible_iff_of_finrank_le_three`: a representation of dimension `2` or `3`
  is irreducible exactly when it has no nonzero intertwining map from or to a line.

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
  toFun f := ⟨f 1, mem_weightSpace.2 fun g ↦ by simp [← f.isIntertwining, ← map_smul]⟩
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
  simp [intertwiningMapOfLinearCharacterTprodEquiv]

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
target line.** If `g` fixes `x` and `ψ g ≠ 1`, every intertwining map from `ρ` to the line of `ψ`
vanishes on `x`. -/
theorem IntertwiningMap.apply_eq_zero_of_apply_eq_self {V : Type*} [AddCommMonoid V] [Module k V]
    {ρ : Representation k G V} {ψ : G →* kˣ} (f : IntertwiningMap ρ (ofLinearCharacter ψ))
    {g : G} (hψ : ψ g ≠ 1) {x : V} (hx : ρ g x = x) : f x = 0 := by
  have h := IntertwiningMap.isIntertwining _ _ f g x
  rw [hx, ofLinearCharacter_apply] at h
  have h' : ((ψ g : k) - 1) * f x = 0 := by linear_combination -h
  exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 fun h1 ↦ hψ (Units.val_eq_one.1 h1))

/-- **Equivariant functionals on a tensor product vanish on pure tensors of fixed vectors.** If `g`
fixes `v` and `w` and `ψ g ≠ 1`, every intertwining map from `ρ ⊗ σ` to the line of `ψ` vanishes
on `v ⊗ w`. -/
theorem IntertwiningMap.apply_tmul_eq_zero_of_apply_eq_self {V W : Type*} [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} {ψ : G →* kˣ}
    (f : IntertwiningMap (ρ.tprod σ) (ofLinearCharacter ψ)) {g : G} (hψ : ψ g ≠ 1) {v : V}
    {w : W} (hv : ρ g v = v) (hw : σ g w = w) : f (v ⊗ₜ w) = 0 :=
  f.apply_eq_zero_of_apply_eq_self hψ (by rw [tprod_apply, map_tmul, hv, hw])

end CommRing

/-- **The dimension of the model `Hom_G(χ₁ ⊗ χ₂, ψ)`.** Over a commutative domain, the
intertwining maps from the tensor product of the lines of `χ₁` and `χ₂` to the line of `ψ` have
`finrank` `1` if `χ₁ χ₂ = ψ` and `0` otherwise. -/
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

section Dual

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- **Equivariant functionals are eigenvectors of the contragredient.** The linear forms `ℓ` with
`ℓ (ρ g v) = χ g * ℓ v` are the intertwining maps from `ρ` to the line of `χ`. -/
def dualCharEigenspaceEquiv (ρ : Representation k G V) (χ : G →* kˣ) :
    ρ.dual.charEigenspace χ⁻¹ ≃ₗ[k] IntertwiningMap ρ (ofLinearCharacter χ) where
  toFun ℓ := (ℓ : Dual k V).intertwiningMap_of_isIntertwiningMap _ _ fun g v ↦ by
    simpa using (mem_charEigenspace_dual_iff ρ χ⁻¹).1 ℓ.property g v
  invFun f := ⟨f.toLinearMap, (mem_charEigenspace_dual_iff ρ χ⁻¹).2 fun g v ↦ by
    simpa using f.isIntertwining _ _ g v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem dualCharEigenspaceEquiv_apply_apply (ρ : Representation k G V) (χ : G →* kˣ)
    (ℓ : ρ.dual.charEigenspace χ⁻¹) (v : V) :
    dualCharEigenspaceEquiv ρ χ ℓ v = (ℓ : Dual k V) v :=
  (rfl)

@[simp]
theorem coe_dualCharEigenspaceEquiv_symm_apply (ρ : Representation k G V) (χ : G →* kˣ)
    (f : IntertwiningMap ρ (ofLinearCharacter χ)) :
    ((dualCharEigenspaceEquiv ρ χ).symm f : Dual k V) = f.toLinearMap :=
  (rfl)

end Dual

/-- **Two lines over a domain have a nonzero intertwining map between them exactly when their
characters agree.** -/
theorem nontrivial_intertwiningMap_ofLinearCharacter_iff [CommSemiring k] [IsCancelMulZero k]
    [Nontrivial k] {χ ψ : G →* kˣ} :
    Nontrivial (IntertwiningMap (ofLinearCharacter χ) (ofLinearCharacter ψ)) ↔ χ = ψ := by
  rw [(intertwiningMapOfLinearCharacterEquiv χ (ofLinearCharacter ψ)).toEquiv.nontrivial_congr,
    Submodule.nontrivial_iff_ne_bot, ne_eq, weightSpace_ofLinearCharacter_eq_bot_iff, not_not,
    eq_comm]

/-- **A representation of a group on a free module of rank one is the line of a linear
character.** -/
theorem exists_equiv_ofLinearCharacter_of_finrank_eq_one {k G V : Type*} [CommSemiring k]
    [StrongRankCondition k] [Group G] [AddCommMonoid V] [Module k V] [Module.Free k V]
    (ρ : Representation k G V) (h : finrank k V = 1) :
    ∃ χ : G →* kˣ, Nonempty (ρ.Equiv (ofLinearCharacter χ)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one h
  choose c hc using fun g ↦ (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (ρ g)).exists
  have hc1 (g : G) : e.symm (ρ g (e 1)) = c g := by simp [hc g]
  let χ : G →* k :=
    { toFun := c
      map_one' := by simp [← hc1]
      map_mul' g g' := by rw [← hc1, map_mul, hc g, hc g']; simp [mul_comm] }
  exact ⟨χ.toHomUnits, ⟨.mk e.symm fun g ↦ LinearMap.ext fun a ↦ by
    simp [hc g, χ]⟩⟩

section Field

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **Irreducibility in dimensions two and three.** A representation of dimension `2` or `3` is
irreducible exactly when it has no nonzero intertwining map from a line and none to a line. Indeed a
proper nonzero invariant subspace is then a line or has codimension one. -/
theorem isIrreducible_iff_of_finrank_le_three (h1 : 1 < finrank k V) (h3 : finrank k V ≤ 3) :
    ρ.IsIrreducible ↔ ∀ ψ : G →* kˣ, Subsingleton (IntertwiningMap (ofLinearCharacter ψ) ρ) ∧
      Subsingleton (IntertwiningMap ρ (ofLinearCharacter ψ)) := by
  have : Module.Finite k V := Module.finite_of_finrank_pos (by lia)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by lia)
  refine ⟨fun h ψ ↦ ⟨subsingleton_of_forall_eq 0 fun f ↦ of_not_not fun hf ↦ ?_,
    subsingleton_of_forall_eq 0 fun f ↦ of_not_not fun hf ↦ ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨e⟩ := IsIrreducible.nonempty_equiv_of_ne_zero f hf
    simp [← e.toLinearEquiv.finrank_eq] at h1
  · obtain ⟨e⟩ := IsIrreducible.nonempty_equiv_of_ne_zero f hf
    simp [e.toLinearEquiv.finrank_eq] at h1
  refine ⟨fun σ ↦ or_iff_not_imp_left.2 fun hbot ↦ of_not_not fun htop ↦ ?_⟩
  -- A proper nonzero invariant subspace of a space of dimension at most three is a line or has
  -- codimension one.
  have hpos : finrank k σ.toSubmodule ≠ 0 := fun h0 ↦
    hbot (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.1 h0))
  have hlt : finrank k σ.toSubmodule < finrank k V := Submodule.finrank_lt fun h ↦
    htop (Subrepresentation.toSubmodule_injective h)
  have hadd := σ.toSubmodule.finrank_quotient_add_finrank
  obtain h' | h' : finrank k σ.toSubmodule = 1 ∨ finrank k (V ⧸ σ.toSubmodule) = 1 := by lia
  · obtain ⟨ψ, ⟨e⟩⟩ := exists_equiv_ofLinearCharacter_of_finrank_eq_one σ.toRepresentation h'
    have := (h ψ).1
    have h0 := DFunLike.congr_fun
      (Subsingleton.elim (σ.subtype.comp e.symm.toIntertwiningMap) 0) 1
    simp at h0
  · obtain ⟨ψ, ⟨e⟩⟩ := exists_equiv_ofLinearCharacter_of_finrank_eq_one σ.quotient h'
    have := (h ψ).2
    obtain ⟨v, hv⟩ := (e.surjective.comp σ.mkQ_surjective) 1
    have h0 := DFunLike.congr_fun (Subsingleton.elim (e.toIntertwiningMap.comp σ.mkQ) 0) v
    exact one_ne_zero (α := k) (hv.symm.trans (by simpa using h0))

end Field

end Representation
