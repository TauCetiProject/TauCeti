/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map

/-!
# Twisting the completed group algebra by a continuous character, and its involution

Let `R` be a compact, Hausdorff, totally disconnected commutative ring, such as `ℤ_p` or the ring
of integers `O` of a finite extension of `ℚ_p`, and let `Γ` be a compact group. A continuous
character `κ : Γ →ₜ* Rˣ` defines the **twist** `Tw_κ`, the unique continuous `R`-algebra
automorphism of the completed group algebra `R[[Γ]]` with

```text
Tw_κ(γ) = κ(γ) γ.
```

It is the continuous lift (`TauCeti.completedGroupAlgebra.continuousLift`) of the homomorphism
`γ ↦ κ(γ) γ`; reading `R[[Γ]]` as the algebra of `R`-valued measures on `Γ`, it multiplies a
measure by the function `κ`. The levelwise universal property
`TauCeti.completedGroupAlgebra.lift` does not produce `Tw_κ` unless `κ` factors through a finite
quotient of `Γ`, which fails for instance for the cyclotomic character. The twists compose like
the characters, `Tw_κ ∘ Tw_κ' = Tw_{κκ'}` and `Tw_1 = id`, so the inverse of `Tw_κ` is
`Tw_{κ⁻¹}`. Twisting the coefficients of Iwasawa cohomology by `κ` makes it
`Tw_κ`-semilinear, which is how Iwasawa modules of twisted Galois representations are compared.

For commutative `Γ`, inversion `γ ↦ γ⁻¹` is a continuous automorphism and induces the
**involution** `ι` of `R[[Γ]]`, with `ι(γ) = γ⁻¹` and `ι ∘ ι = id`; it is the `R`-algebra
automorphism along which Iwasawa duality and the Pontryagin duals of Iwasawa modules are twisted.
Conjugating a twist by the involution inverts the character: `ι ∘ Tw_κ ∘ ι = Tw_{κ⁻¹}`.

## Main definitions

* `TauCeti.completedGroupAlgebra.charTwist κ`: the twist `Tw_κ : R[[Γ]] ≃ₐ[R] R[[Γ]]` by a
  continuous character `κ : Γ →ₜ* Rˣ`.
* `TauCeti.completedGroupAlgebra.involution R`: the involution `ι : R[[Γ]] ≃ₐ[R] R[[Γ]]` of a
  commutative `Γ`, induced by inversion.

## Main results

* `TauCeti.completedGroupAlgebra.charTwist_of`, `TauCeti.completedGroupAlgebra.continuous_charTwist`
  and `TauCeti.completedGroupAlgebra.eq_charTwist`: `Tw_κ(γ) = κ(γ) γ`, `Tw_κ` is continuous, and
  it is the only continuous `R`-algebra endomorphism with this property.
* `TauCeti.completedGroupAlgebra.charTwist_charTwist`, `TauCeti.completedGroupAlgebra.charTwist_one`
  and `TauCeti.completedGroupAlgebra.charTwist_symm`: the twists compose like the characters.
* `TauCeti.completedGroupAlgebra.involution_of`,
  `TauCeti.completedGroupAlgebra.involution_involution` and
  `TauCeti.completedGroupAlgebra.continuous_involution`: `ι(γ) = γ⁻¹`, and `ι` is a continuous
  involution.
* `TauCeti.completedGroupAlgebra.involution_charTwist_involution`: `ι ∘ Tw_κ ∘ ι = Tw_{κ⁻¹}`.

## References

* J. Nekovář, *Selmer complexes*, Astérisque 310 (2006), §§8.4.1–8.4.2, for the twists `Tw_κ` and
  the involution `ι` of an Iwasawa algebra.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §15, and J. Johnson-Leung, G. Kings, *On the equivariant and the non-equivariant main
  conjecture for imaginary quadratic fields*, J. reine angew. Math. 653 (2011), Lemma 4.7, for
  twisting Iwasawa cohomology by characters.
-/

public section

namespace TauCeti

namespace completedGroupAlgebra

universe u v

section CharTwist

variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [TotallyDisconnectedSpace R]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]

/-- The group elements scaled by a character, `γ ↦ κ(γ) γ`, as a homomorphism into the
completed group algebra. -/
private noncomputable def twistedOf (κ : Γ →ₜ* Rˣ) : Γ →* completedGroupAlgebra R Γ where
  toFun γ := (κ γ : R) • of R Γ γ
  map_one' := by rw [map_one, map_one, Units.val_one, one_smul]
  map_mul' γ δ := by simp only [map_mul, Units.val_mul, smul_mul_smul_comm]

omit [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
  [SeparatelyContinuousMul Γ] [CompactSpace Γ] in
private theorem twistedOf_apply (κ : Γ →ₜ* Rˣ) (γ : Γ) :
    twistedOf κ γ = (κ γ : R) • of R Γ γ :=
  (rfl)

omit [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] [CompactSpace Γ] in
private theorem continuous_twistedOf (κ : Γ →ₜ* Rˣ) : Continuous (twistedOf κ) :=
  (Units.continuous_val.comp κ.continuous).smul (continuous_of R Γ)

/-- The twist by `κ` as an algebra endomorphism: the continuous lift of `γ ↦ κ(γ) γ`. -/
private noncomputable def charTwistAlgHom (κ : Γ →ₜ* Rˣ) :
    completedGroupAlgebra R Γ →ₐ[R] completedGroupAlgebra R Γ :=
  continuousLift (isCompactModule R Γ) (twistedOf κ) (continuous_twistedOf κ)

private theorem charTwistAlgHom_of (κ : Γ →ₜ* Rˣ) (γ : Γ) :
    charTwistAlgHom κ (of R Γ γ) = (κ γ : R) • of R Γ γ := by
  rw [charTwistAlgHom, continuousLift_of, twistedOf_apply]

private theorem continuous_charTwistAlgHom (κ : Γ →ₜ* Rˣ) : Continuous (charTwistAlgHom κ) :=
  continuous_continuousLift _ _ _

/-- Twisting by `κ'` and then by `κ` is twisting by `κ * κ'`: both are continuous and agree on
the group elements. -/
private theorem charTwistAlgHom_comp (κ κ' : Γ →ₜ* Rˣ) :
    (charTwistAlgHom κ).comp (charTwistAlgHom κ') = charTwistAlgHom (κ * κ') :=
  eq_continuousLift _ _ _ ((continuous_charTwistAlgHom κ).comp (continuous_charTwistAlgHom κ'))
    fun γ ↦ by
      rw [AlgHom.comp_apply, charTwistAlgHom_of, map_smul, charTwistAlgHom_of, smul_smul,
        twistedOf_apply, ContinuousMonoidHom.mul_apply, Units.val_mul, mul_comm]

/-- Twisting by the trivial character is the identity. -/
private theorem charTwistAlgHom_one :
    charTwistAlgHom (1 : Γ →ₜ* Rˣ) = AlgHom.id R (completedGroupAlgebra R Γ) :=
  (eq_continuousLift _ _ _ continuous_id fun γ ↦ by
    rw [AlgHom.id_apply, twistedOf_apply, ContinuousMonoidHom.coe_one, Pi.one_apply,
      Units.val_one, one_smul]).symm

/-- **The twist by a continuous character.** For a continuous character `κ : Γ →ₜ* Rˣ`, the
`R`-algebra automorphism `Tw_κ` of the completed group algebra sending each group element `γ` to
`κ(γ) γ` (`charTwist_of`). It is continuous (`continuous_charTwist`), it is the only continuous
`R`-algebra endomorphism with these values (`eq_charTwist`), and its inverse is the twist by
`κ⁻¹` (`charTwist_symm`). -/
noncomputable def charTwist (κ : Γ →ₜ* Rˣ) :
    completedGroupAlgebra R Γ ≃ₐ[R] completedGroupAlgebra R Γ :=
  AlgEquiv.ofAlgHom (charTwistAlgHom κ) (charTwistAlgHom κ⁻¹)
    (by rw [charTwistAlgHom_comp, mul_inv_cancel, charTwistAlgHom_one])
    (by rw [charTwistAlgHom_comp, inv_mul_cancel, charTwistAlgHom_one])

/-- The twist by `κ` sends the group element `γ` to `κ(γ) γ`. -/
@[simp]
theorem charTwist_of (κ : Γ →ₜ* Rˣ) (γ : Γ) :
    charTwist κ (of R Γ γ) = (κ γ : R) • of R Γ γ :=
  charTwistAlgHom_of κ γ

/-- The twist by a continuous character is continuous. -/
theorem continuous_charTwist (κ : Γ →ₜ* Rˣ) : Continuous (charTwist κ) :=
  continuous_charTwistAlgHom κ

/-- **Uniqueness of the twist.** A continuous `R`-algebra endomorphism of `R[[Γ]]` sending every
group element `γ` to `κ(γ) γ` is the twist by `κ`. -/
theorem eq_charTwist (κ : Γ →ₜ* Rˣ)
    {φ : completedGroupAlgebra R Γ →ₐ[R] completedGroupAlgebra R Γ} (hφ : Continuous φ)
    (h : ∀ γ : Γ, φ (of R Γ γ) = (κ γ : R) • of R Γ γ) : φ = (charTwist κ : _ →ₐ[R] _) :=
  eq_continuousLift _ _ _ hφ h

/-- Twists compose like the characters: twisting by `κ'` and then by `κ` is twisting by
`κ * κ'`. -/
@[simp]
theorem charTwist_charTwist (κ κ' : Γ →ₜ* Rˣ) (x : completedGroupAlgebra R Γ) :
    charTwist κ (charTwist κ' x) = charTwist (κ * κ') x :=
  congr($(charTwistAlgHom_comp κ κ') x)

/-- The twist by the trivial character is the identity. -/
@[simp]
theorem charTwist_one : charTwist (1 : Γ →ₜ* Rˣ) = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ congr($(charTwistAlgHom_one (R := R) (Γ := Γ)) x)

/-- The inverse of the twist by `κ` is the twist by `κ⁻¹`. -/
@[simp]
theorem charTwist_symm (κ : Γ →ₜ* Rˣ) : (charTwist κ).symm = charTwist κ⁻¹ :=
  (rfl)

end CharTwist

section Involution

variable (R : Type u) [CommRing R] {Γ : Type v} [CommGroup Γ] [TopologicalSpace Γ]
  [ContinuousInv Γ]

/-- Inversion induces an involution of `R[[Γ]]`: inverting twice is the identity. -/
private theorem map_inv_comp_map_inv :
    (map R (invMonoidHom : Γ →* Γ) continuous_inv).comp (map R invMonoidHom continuous_inv) =
      AlgHom.id R (completedGroupAlgebra R Γ) :=
  (map_comp R (invMonoidHom : Γ →* Γ) continuous_inv invMonoidHom continuous_inv).symm.trans <| by
    convert map_id R (Γ := Γ) using 2
    exact MonoidHom.ext inv_inv

/-- **The involution of the completed group algebra.** For a commutative group `Γ` with continuous
inversion, the `R`-algebra automorphism `ι` of `R[[Γ]]` induced by inversion, sending each group
element `γ` to `γ⁻¹` (`involution_of`). It is its own inverse (`involution_involution`). -/
noncomputable def involution : completedGroupAlgebra R Γ ≃ₐ[R] completedGroupAlgebra R Γ :=
  AlgEquiv.ofAlgHom (map R invMonoidHom continuous_inv) (map R invMonoidHom continuous_inv)
    (map_inv_comp_map_inv R) (map_inv_comp_map_inv R)

/-- The involution sends the group element `γ` to `γ⁻¹`. -/
@[simp]
theorem involution_of (γ : Γ) : involution R (of R Γ γ) = of R Γ γ⁻¹ :=
  map_of R _ _ γ

/-- The involution is involutive. -/
@[simp]
theorem involution_involution (x : completedGroupAlgebra R Γ) :
    involution R (involution R x) = x :=
  congr($(map_inv_comp_map_inv R) x)

/-- The involution is its own inverse. -/
@[simp]
theorem involution_symm : (involution R).symm = involution R (Γ := Γ) :=
  (rfl)

/-- The involution is continuous when the open normal quotients of `Γ` are finite. -/
theorem continuous_involution [TopologicalSpace R] [ContinuousAdd R]
    [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)] : Continuous (involution R (Γ := Γ)) :=
  continuous_map R _ _

end Involution

section InvolutionCharTwist

variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [TotallyDisconnectedSpace R]
  {Γ : Type v} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

/-- **Conjugating a twist by the involution inverts the character:** `ι ∘ Tw_κ ∘ ι = Tw_{κ⁻¹}`.
Both sides are continuous and send `γ` to `κ(γ)⁻¹ γ`. -/
theorem involution_charTwist_involution (κ : Γ →ₜ* Rˣ) (x : completedGroupAlgebra R Γ) :
    involution R (charTwist κ (involution R x)) = charTwist κ⁻¹ x := by
  let φ : completedGroupAlgebra R Γ →ₐ[R] completedGroupAlgebra R Γ :=
    (involution R (Γ := Γ)).toAlgHom.comp
      ((charTwist κ).toAlgHom.comp (involution R (Γ := Γ)).toAlgHom)
  have hφ : φ = (charTwist κ⁻¹ : _ →ₐ[R] _) :=
    eq_charTwist κ⁻¹ ((continuous_involution R).comp
      ((continuous_charTwist κ).comp (continuous_involution R))) fun γ ↦ by
        simp only [φ, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, involution_of,
          charTwist_of, map_inv, map_smul, inv_inv, ContinuousMonoidHom.inv_apply]
  exact congr($hφ x)

end InvolutionCharTwist

end completedGroupAlgebra

end TauCeti
