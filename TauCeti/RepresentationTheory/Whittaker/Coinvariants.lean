/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.RepresentationTheory.Coinvariants.Whittaker
public import TauCeti.RepresentationTheory.Whittaker.Model
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo

/-!
# Whittaker coinvariants of representations of `GLₙ`

Let `R` be a ring and `ψ` an additive character of `R`. The Whittaker functionals of a
representation `V` of `GLₙ₊₁(R)` are the linear forms on the Whittaker coinvariants `V_{U,ψ}`
(`Representation.WhittakerCoinvariants`) for the group `U` of upper unitriangular matrices and its
character `u ↦ ψ (∑ᵢ uᵢ,ᵢ₊₁)`. So over a field, `V` is generic if and only if `V_{U,ψ}` is nonzero.

The exactness of Whittaker coinvariants on smooth representations, and Frobenius reciprocity with
smooth induction, hold for more general groups. They are in
`TauCeti.RepresentationTheory.Smooth.Coinvariants.Whittaker`.

## Main definitions

* `Representation.whittakerFunctionalsEquivDual`: the Whittaker functionals of a
  representation of `GLₙ₊₁(R)` are the linear forms on its Whittaker coinvariants.

## Main results

* `Representation.isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants`: over a field, a
  representation of `GLₙ₊₁(R)` is generic exactly when its Whittaker coinvariants are nonzero.
* `Representation.isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants_upperRightHom`: for `GL₂`
  over any ring, with coefficients in a field, genericity in terms of the Whittaker coinvariants for
  the additive group.
* `Representation.finrank_whittakerFunctionals`: over a field, the spaces of Whittaker functionals
  and of Whittaker coinvariants have the same `finrank`, which is `0` in infinite dimension.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer (2006), §8 and §36.
-/

public section

open Matrix.GeneralLinearGroup Module TauCeti

namespace Representation

variable {R k V : Type*} [Ring R] {n : ℕ}

open UpperUnitriangularGroup

/-- **Whittaker functionals are the linear forms on the Whittaker coinvariants**, for a
representation of `GLₙ₊₁(R)` and an additive character `ψ` of `R`. The coinvariants are those of
the group of upper unitriangular matrices for the character `u ↦ ψ (∑ᵢ uᵢ,ᵢ₊₁)`. -/
def whittakerFunctionalsEquivDual [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ) :
    ρ.whittakerFunctionals ψ ≃ₗ[k]
      Dual k (WhittakerCoinvariants (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype)
        (adjacentChar ψ 1)) :=
  (whittakerFunctionalsIntertwiningMapEquiv ρ ψ).trans (WhittakerCoinvariants.dualEquiv _ _).symm

/-- The linear form of a Whittaker functional `ℓ` sends the class of `v` to `ℓ v`. -/
@[simp]
theorem whittakerFunctionalsEquivDual_apply_mk [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ)
    (ℓ : ρ.whittakerFunctionals ψ) (v : V) :
    ρ.whittakerFunctionalsEquivDual ψ ℓ (WhittakerCoinvariants.mk _ _ v) = (ℓ : Dual k V) v := by
  simp [whittakerFunctionalsEquivDual]

/-- The Whittaker functional of a linear form `f` on the Whittaker coinvariants sends `v` to the
value of `f` at the class of `v`. -/
@[simp]
theorem coe_whittakerFunctionalsEquivDual_symm_apply [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ)
    (f : Dual k (WhittakerCoinvariants
      (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype) (adjacentChar ψ 1))) (v : V) :
    ((ρ.whittakerFunctionalsEquivDual ψ).symm f : Dual k V) v =
      f (WhittakerCoinvariants.mk _ _ v) := by
  simp [whittakerFunctionalsEquivDual]

variable [Field k] [AddCommGroup V] [Module k V]
  {ρ : Representation k (GL (Fin (n + 1)) R) V} {ψ : AddChar R kˣ}

/-- Over a field, a representation of `GLₙ₊₁(R)` is generic exactly when its Whittaker coinvariants
are nonzero. -/
theorem isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants :
    ρ.IsWhittakerGeneric ψ ↔
      Nontrivial (WhittakerCoinvariants
        (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype) (adjacentChar ψ 1)) := by
  rw [isWhittakerGeneric_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    (ρ.whittakerFunctionalsEquivDual ψ).toEquiv.nontrivial_congr, nontrivial_dual_iff]

/-- For `GL₂`, genericity can be read off from the additive group of `R`, acting through the
matrices `!![1, x; 0, 1]`: a representation over a field is generic for `ψ` exactly when the largest
quotient on which `!![1, x; 0, 1]` acts as `ψ x` is nonzero. -/
theorem isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants_upperRightHom
    {ρ : Representation k (GL (Fin 2) R) V} :
    ρ.IsWhittakerGeneric (n := 1) ψ ↔
      Nontrivial (WhittakerCoinvariants (ρ.comp (upperRightHom (R := R)).toMonoidHom)
        ψ.toMonoidHom) := by
  let e : Multiplicative R →* upperUnitriangularGroup (Fin (1 + 1)) R :=
    (upperRightHom (R := R)).toMonoidHom.codRestrict _ fun x ↦
      upperRightHom_mem_upperUnitriangularGroup x.toAdd
  have he : Function.Surjective e := fun u ↦
    ⟨finTwoCoord u, Subtype.ext (upperRightHom_toAdd_finTwoCoord u)⟩
  have hψ : ψ.toMonoidHom = (adjacentChar (n := 1) ψ 1).comp e := by
    ext x
    simp [adjacentChar_apply, e, upperRightHom]
  have h : charTwist ψ.toMonoidHom⁻¹ (ρ.comp (upperRightHom (R := R)).toMonoidHom) =
      (charTwist (adjacentChar (n := 1) ψ 1)⁻¹
        (ρ.comp (upperUnitriangularGroup (Fin (1 + 1)) R).subtype)).comp e := by
    rw [charTwist_comp, hψ, MonoidHom.inv_comp]
    -- By definition `e x` is the matrix `upperRightHom x`, as an element of the subgroup.
    rfl
  rw [isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants, ← not_subsingleton_iff_nontrivial,
    ← not_subsingleton_iff_nontrivial, Coinvariants.subsingleton_iff, Coinvariants.subsingleton_iff,
    h, coinvariantsKer_comp_of_surjective _ _ he]

variable (ρ ψ) in
/-- Over a field, the spaces of Whittaker functionals and of Whittaker coinvariants have the same
`finrank`. If the coinvariants are finite-dimensional, this is an equality of dimensions. Otherwise
both sides are `0` by convention, although the space of functionals, being the dual of the
coinvariants, has the larger dimension. -/
theorem finrank_whittakerFunctionals :
    finrank k (ρ.whittakerFunctionals ψ) =
      finrank k (WhittakerCoinvariants
        (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype) (adjacentChar ψ 1)) := by
  rw [(ρ.whittakerFunctionalsEquivDual ψ).finrank_eq, Subspace.dual_finrank_eq]

end Representation
