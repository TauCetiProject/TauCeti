/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.RepresentationTheory.Whittaker.Function
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Reversal
import TauCeti.RepresentationTheory.Intertwining.Conj

/-!
# Whittaker functions and the inverse transpose

Let `ρ` be a representation of `GLₙ₊₁(R)` for a commutative ring `R`, and let `ρ'` be the
representation `g ↦ ρ(ᵗg⁻¹)` on the same space. Let `w` be the permutation matrix of `i ↦ n - i`,
which represents the longest element of the Weyl group. Then `u ↦ w ᵗu⁻¹ w⁻¹` is an automorphism of
the group of upper unitriangular matrices, and it carries the character `ψ(u₀₁ + u₁₂ + ⋯)` to its
inverse. So `ℓ ↦ ℓ ∘ ρ(w)` is an isomorphism from the `ψ`-Whittaker functionals of `ρ` to the
`ψ⁻¹`-Whittaker functionals of `ρ'`, and on Whittaker functions it is `W ↦ W'` with

`W'(g) = W(w ᵗg⁻¹)`.

For an irreducible admissible representation over a nonarchimedean local field, `ρ'` is the
contragredient of `ρ`, and `W'` is the function on the other side of the functional equation of the
Rankin–Selberg integrals.

## Main definitions

* `Representation.whittakerFunctionalsCompInverseTransposeEquiv`: the isomorphism `ℓ ↦ ℓ ∘ ρ(w)`.

## Main results

* `TauCeti.IsWhittakerFunction.comp_inverseTranspose`: if `W` is a Whittaker function for `ψ`, then
  `W'` is a Whittaker function for `ψ⁻¹`.
* `Representation.isWhittakerGeneric_comp_inverseTranspose_iff`: `ρ'` is generic if and only if `ρ`
  is.
* `Representation.whittakerMap_whittakerFunctionalsCompInverseTransposeEquiv_apply`,
  `Representation.mem_whittakerModel_whittakerFunctionalsCompInverseTransposeEquiv_iff`: the
  Whittaker functions of `ρ'` are the functions `W'`, for the Whittaker functions `W` of `ρ`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lectures 4 and 6.
-/

public section

open Matrix Matrix.GeneralLinearGroup Module TauCeti TauCeti.UpperUnitriangularGroup

namespace TauCeti

/-- If `W` is a Whittaker function for `ψ`, then `g ↦ W(w ᵗg⁻¹)` is a Whittaker function for `ψ⁻¹`,
where `w` is the permutation matrix of `i ↦ n - i`. -/
theorem IsWhittakerFunction.comp_inverseTranspose {R : Type*} [CommRing R] {n : ℕ}
    {ψ : AddChar R ℂ} {W : GL (Fin (n + 1)) R → ℂ} (hW : IsWhittakerFunction ψ W) :
    IsWhittakerFunction ψ⁻¹ fun g ↦ W (permutationGL Fin.revPerm * inverseTranspose g) :=
  isWhittakerFunction_iff.2 fun u g ↦ by
    have h := isWhittakerFunction_iff.1 hW (reversal R (n + 1) u)
      (permutationGL Fin.revPerm * inverseTranspose g)
    rwa [adjacentChar_one_reversal, coe_reversal_eq_permutationGL_mul_mul_inv, ← mul_assoc,
      inv_mul_cancel_right, mul_assoc, ← map_mul] at h

end TauCeti

namespace Representation

variable {R k V : Type*} [CommRing R] [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
  {ρ : Representation k (GL (Fin (n + 1)) R) V} {ψ : AddChar R kˣ}

local notation "θ" => ((inverseTranspose : GL (Fin (n + 1)) R ≃* GL (Fin (n + 1)) R) :
  GL (Fin (n + 1)) R →* GL (Fin (n + 1)) R)

variable (ρ ψ) in
/-- **The Whittaker functionals of `g ↦ ρ(ᵗg⁻¹)`**: the isomorphism `ℓ ↦ ℓ ∘ ρ(w)` from the
Whittaker functionals of `ρ` for `ψ` to those of `g ↦ ρ(ᵗg⁻¹)` for `ψ⁻¹`, where `w` is the
permutation matrix of `i ↦ n - i`. -/
noncomputable def whittakerFunctionalsCompInverseTransposeEquiv :
    ρ.whittakerFunctionals ψ ≃ₗ[k] whittakerFunctionals (V := V) (ρ.comp θ) ψ⁻¹ :=
  let N := (upperUnitriangularGroup (Fin (n + 1)) R).subtype
  let τ := (reversal R (n + 1)).toMonoidHom
  have hN : (MulAut.conj (permutationGL (k := R) Fin.revPerm)).toMonoidHom.comp
      (MonoidHom.comp θ N) = N.comp τ := by
    ext1 u
    simp [N, τ, coe_reversal_eq_permutationGL_mul_mul_inv]
  -- `ρ w` intertwines the restriction of `ρ ∘ θ` to `N` with that of `ρ`, composed with `τ`.
  let e₁ := (ρ.compConjEquiv (MonoidHom.comp θ N) (permutationGL Fin.revPerm)).trans
    (.ofEq (by rw [hN, ← MonoidHom.comp_assoc]))
  let e₂ : Equiv (ofLinearCharacter (adjacentChar ψ⁻¹ 1))
      ((ofLinearCharacter (adjacentChar ψ 1)).comp τ) :=
    .ofEq (by
      rw [ofLinearCharacter_comp]
      exact congrArg _ (MonoidHom.ext fun u ↦ (adjacentChar_one_reversal ψ u).symm))
  (whittakerFunctionalsIntertwiningMapEquiv ρ ψ).trans <|
    (IntertwiningMap.resLinearEquivOfSurjective τ
      (by simpa [τ] using (reversal R (n + 1)).surjective)).trans <|
    (e₁.intertwiningMapCongr e₂).symm.trans <|
    (whittakerFunctionalsIntertwiningMapEquiv (V := V) (ρ.comp θ) ψ⁻¹).symm

/-- The isomorphism from the Whittaker functionals of `ρ` to those of `g ↦ ρ(ᵗg⁻¹)` is
`ℓ ↦ ℓ ∘ ρ(w)`. -/
@[simp]
theorem coe_whittakerFunctionalsCompInverseTransposeEquiv_apply (ℓ : ρ.whittakerFunctionals ψ)
    (v : V) : (whittakerFunctionalsCompInverseTransposeEquiv ρ ψ ℓ : Dual k V) v =
      (ℓ : Dual k V) (ρ (permutationGL Fin.revPerm) v) := by
  -- Rewriting `toMonoidHom` to a coercion would change the types of the equivalences.
  simp only [whittakerFunctionalsCompInverseTransposeEquiv, LinearEquiv.trans_apply]
  refine (LinearMap.congr_fun (coe_whittakerFunctionalsIntertwiningMapEquiv_symm_apply
    (V := V) (ρ := ρ.comp θ) _) v).trans ?_
  simp [-MulEquiv.toMonoidHom_eq_coe]

/-- The inverse of the isomorphism from the Whittaker functionals of `ρ` to those of `g ↦ ρ(ᵗg⁻¹)`
is also `ℓ ↦ ℓ ∘ ρ(w)`, as `w` is an involution. -/
@[simp]
theorem coe_whittakerFunctionalsCompInverseTransposeEquiv_symm_apply
    (ℓ : whittakerFunctionals (V := V) (ρ.comp θ) ψ⁻¹) (v : V) :
    ((whittakerFunctionalsCompInverseTransposeEquiv ρ ψ).symm ℓ : Dual k V) v =
      (ℓ : Dual k V) (ρ (permutationGL Fin.revPerm) v) := by
  obtain ⟨ℓ, rfl⟩ := (whittakerFunctionalsCompInverseTransposeEquiv ρ ψ).surjective ℓ
  have h : permutationGL (k := R) Fin.revPerm * permutationGL Fin.revPerm =
      (1 : GL (Fin (n + 1)) R) := by
    rw [← map_mul, Fin.revPerm_mul_self, map_one]
  rw [LinearEquiv.symm_apply_apply, coe_whittakerFunctionalsCompInverseTransposeEquiv_apply,
    ← mul_apply_eq_comp, ← map_mul, h, map_one, one_apply_eq_self]

/-- The representation `g ↦ ρ(ᵗg⁻¹)` is generic if and only if `ρ` is. -/
@[simp]
theorem isWhittakerGeneric_comp_inverseTranspose_iff :
    IsWhittakerGeneric (V := V) (ρ.comp θ) ψ ↔ ρ.IsWhittakerGeneric ψ := by
  rw [← isWhittakerGeneric_inv_iff]
  simp only [isWhittakerGeneric_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact (whittakerFunctionalsCompInverseTransposeEquiv ρ ψ).symm.toEquiv.nontrivial_congr

/-- **The Whittaker functions of `g ↦ ρ(ᵗg⁻¹)`**: if `W` is the Whittaker function of `v` for the
functional `ℓ` of `ρ`, the one for the corresponding functional of `g ↦ ρ(ᵗg⁻¹)` is
`g ↦ W(w ᵗg⁻¹)`. -/
theorem whittakerMap_whittakerFunctionalsCompInverseTransposeEquiv_apply
    (ℓ : ρ.whittakerFunctionals ψ) (v : V) (g : GL (Fin (n + 1)) R) :
    (whittakerMap (whittakerFunctionalsCompInverseTransposeEquiv ρ ψ ℓ) v).val g =
      (whittakerMap ℓ v).val (permutationGL Fin.revPerm * inverseTranspose g) := by
  simp

/-- The Whittaker model of `g ↦ ρ(ᵗg⁻¹)` consists of the functions `g ↦ W(w ᵗg⁻¹)`, for `W` in the
Whittaker model of `ρ`. -/
theorem mem_whittakerModel_whittakerFunctionalsCompInverseTransposeEquiv_iff
    {ℓ : ρ.whittakerFunctionals ψ} {W : (ofLinearCharacter (adjacentChar ψ⁻¹ 1)).coindV
      (upperUnitriangularGroup (Fin (n + 1)) R).subtype} :
    W ∈ whittakerModel (whittakerFunctionalsCompInverseTransposeEquiv ρ ψ ℓ) ↔
      ∃ W' ∈ whittakerModel ℓ,
        ∀ g, W.val g = W'.val (permutationGL Fin.revPerm * inverseTranspose g) := by
  simp only [whittakerModel_eq_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, whittakerMap_whittakerFunctionalsCompInverseTransposeEquiv_apply ℓ v⟩
  · rintro ⟨_, ⟨v, rfl⟩, h⟩
    exact ⟨v, Subtype.ext (funext fun g ↦
      (whittakerMap_whittakerFunctionalsCompInverseTransposeEquiv_apply ℓ v g).trans (h g).symm)⟩

end Representation
