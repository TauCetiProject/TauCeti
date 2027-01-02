/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character

/-!
# Twisting the Hecke algebra by a linear character

Let `K` be a subgroup of a group `G` and `χ : G →* Aˣ` a linear character that is trivial on `K`.
Multiplication by `χ` is an automorphism `f ↦ χ f` of the algebra of Hecke functions at `K`, and it
multiplies the indicator of `K g K` by `χ g`. On the vectors fixed by `K`, which are the same for a
representation `π` and its twist `π ⊗ χ`, the function `f` acts on `π ⊗ χ` as `χ f` acts on `π`. So
`π ⊗ χ` has the spherical character `θ(χ ·)` exactly if `π` has the spherical character `θ`.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.charTwist`: the automorphism `f ↦ χ f`.

## Main results

* `Subgroup.HeckeFunctionAlgebra.charTwist_indicatorDoubleCoset`: its value on the indicator of a
  double coset.
* `Representation.heckeOp_charTwist`: Hecke operators on a twist.
* `Representation.hasSphericalCharacter_charTwist_iff`: spherical characters of a twist.
-/

public section

open TauCeti
open scoped Pointwise

variable {G : Type*} [Group G] {K : Subgroup G} {A : Type*} [CommSemiring A]

/-- The product of a linear character trivial on `K` and a Hecke function at `K` is a Hecke
function. -/
theorem Subgroup.IsHeckeFunction.linearCharacter_mul {f : G → A} (hf : K.IsHeckeFunction f)
    {χ : G →* Aˣ} (hχ : K ≤ χ.ker) : K.IsHeckeFunction fun g ↦ χ g * f g :=
  Subgroup.isHeckeFunction_iff.2 ⟨hf.finite_support.subset fun _ ↦ right_ne_zero_of_mul,
    fun g k hk ↦ ⟨by simp [hf.mul_left g hk, MonoidHom.mem_ker.1 (hχ hk)],
      by simp [hf.mul_right g hk, MonoidHom.mem_ker.1 (hχ hk)]⟩⟩

namespace Subgroup.HeckeFunctionAlgebra

variable {χ ψ : G →* Aˣ}

/-- Multiplication by `χ` as a linear automorphism of the algebra of Hecke functions. -/
private noncomputable def charTwistLinearEquiv (χ : G →* Aˣ) (hχ : K ≤ χ.ker) :
    K.HeckeFunctionAlgebra A ≃ₗ[A] K.HeckeFunctionAlgebra A where
  toFun f := ⟨fun g ↦ χ g * f g, f.isHeckeFunction.linearCharacter_mul hχ⟩
  invFun f := ⟨fun g ↦ (χ⁻¹ g : Aˣ) * f g,
    f.isHeckeFunction.linearCharacter_mul (hχ.trans fun _ h ↦ by simpa using h)⟩
  left_inv f := ext fun g ↦ by simp
  right_inv f := ext fun g ↦ by simp
  map_add' f f' := ext fun g ↦ by simp [mul_add]
  map_smul' c f := ext fun g ↦ by simp [mul_left_comm]

private theorem charTwistLinearEquiv_apply (hχ : K ≤ χ.ker) (f : K.HeckeFunctionAlgebra A)
    (g : G) : charTwistLinearEquiv χ hχ f g = χ g * f g :=
  rfl

/-- **The twist of the Hecke algebra** by a linear character `χ` that is trivial on `K`: the
automorphism `f ↦ χ f`. -/
noncomputable def charTwist (χ : G →* Aˣ) (hχ : K ≤ χ.ker) :
    K.HeckeFunctionAlgebra A ≃ₐ[A] K.HeckeFunctionAlgebra A :=
  .ofLinearEquiv (charTwistLinearEquiv χ hχ) fun f f' ↦ ext fun g ↦ by
    simp only [charTwistLinearEquiv_apply, mul_apply]
    rw [mul_finsum' _ _ (f.isHeckeFunction.finite_support.subset
      fun q hq ↦ left_ne_zero_of_mul hq)]
    refine finsum_congr fun q ↦ ?_
    rw [mul_mul_mul_comm, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]

@[simp]
theorem charTwist_apply (hχ : K ≤ χ.ker) (f : K.HeckeFunctionAlgebra A) (g : G) :
    charTwist χ hχ f g = χ g * f g := by
  rw [charTwist, AlgEquiv.ofLinearEquiv_apply, charTwistLinearEquiv_apply]

@[simp]
theorem charTwist_symm_apply (hχ : K ≤ χ.ker) (f : K.HeckeFunctionAlgebra A) (g : G) :
    (charTwist χ hχ).symm f g = ((χ g)⁻¹ : Aˣ) * f g := by
  obtain ⟨f, rfl⟩ := (charTwist χ hχ).surjective f
  simp

/-- The twist by the trivial character is the identity. -/
@[simp]
theorem charTwist_one (h : K ≤ (1 : G →* Aˣ).ker) : charTwist (1 : G →* Aˣ) h = .refl :=
  AlgEquiv.ext fun f ↦ ext fun g ↦ by simp

/-- The twist by `χ`, followed by the twist by `ψ`, is the twist by `χ ψ`. -/
theorem charTwist_trans_charTwist (hχ : K ≤ χ.ker) (hψ : K ≤ ψ.ker) (h : K ≤ (χ * ψ).ker) :
    (charTwist χ hχ).trans (charTwist ψ hψ) = charTwist (χ * ψ) h :=
  AlgEquiv.ext fun f ↦ ext fun g ↦ by simp [mul_left_comm, mul_assoc]

/-- The inverse of the twist by `χ` is the twist by `χ⁻¹`. -/
theorem charTwist_symm (hχ : K ≤ χ.ker) (h : K ≤ χ⁻¹.ker) :
    (charTwist χ hχ).symm = charTwist χ⁻¹ h :=
  AlgEquiv.ext fun f ↦ ext fun g ↦ by simp

/-- The twist by `χ` multiplies the indicator of `K g K` by `χ g`. -/
@[simp]
theorem charTwist_indicatorDoubleCoset (hχ : K ≤ χ.ker) (g : G)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    charTwist χ hχ (indicatorDoubleCoset K A g) = (χ g : A) • indicatorDoubleCoset K A g := by
  ext x
  rw [charTwist_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coe_indicatorDoubleCoset]
  by_cases hx : x ∈ DoubleCoset.doubleCoset g K K
  · obtain ⟨k, hk, l, hl, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
    simp [MonoidHom.mem_ker.1 (hχ hk), MonoidHom.mem_ker.1 (hχ hl)]
  · simp [hx]

end Subgroup.HeckeFunctionAlgebra

namespace Representation

open Subgroup.HeckeFunctionAlgebra

variable {V : Type*} [AddCommMonoid V] [Module A V] {π : Representation A G V} {χ : G →* Aˣ}

/-- **Hecke operators on a twist**: `f` acts on `π ⊗ χ` as `χ f` acts on `π`. -/
theorem heckeOp_charTwist (f : G → A) (v : V) :
    (charTwist χ π).heckeOp K f v = π.heckeOp K (fun g ↦ χ g * f g) v := by
  simp only [heckeOp_def, charTwist_apply_apply, smul_smul, mul_comm]

/-- **Spherical characters of a twist.** For `χ` trivial on `K`, the twist `π ⊗ χ` has the spherical
character `θ` exactly if `π` has the spherical character `f ↦ θ (χ⁻¹ f)`. -/
theorem hasSphericalCharacter_charTwist_iff (hχ : K ≤ χ.ker)
    {θ : K.HeckeFunctionAlgebra A →ₐ[A] A} :
    (charTwist χ π).HasSphericalCharacter K θ ↔
      π.HasSphericalCharacter K (θ.comp (Subgroup.HeckeFunctionAlgebra.charTwist χ hχ).symm) := by
  rw [hasSphericalCharacter_iff, hasSphericalCharacter_iff, charTwist_comp_subtype_of_le_ker χ π hχ]
  refine and_congr_right fun _ ↦
    (Subgroup.HeckeFunctionAlgebra.charTwist χ hχ).toEquiv.forall_congr fun f ↦
      forall₂_congr fun v _ ↦ ?_
  simp [heckeOp_charTwist, funext (Subgroup.HeckeFunctionAlgebra.charTwist_apply hχ f)]

end Representation
