/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Algebra
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental

/-!
# The reversal of the quasisymmetric functions

Reversing the order of the variables, `x_i ↦ x_(d - 1 - i)` in the alphabet `Fin d`, sends
quasisymmetric polynomials to quasisymmetric polynomials, and on them it commutes with setting the
last variable to zero (`MvPolynomial.IsQuasisymmetric.aeval_snoc_zero_rename_rev`). So reversing the
variables in every finite alphabet sends compatible families to compatible families. This is an
involutive algebra automorphism `ρ` of the ring `QSym_R` of quasisymmetric functions over a
commutative semiring `R`, the **reversal** `TauCeti.QuasisymmetricFunction.reverse R`. It preserves
the degree, and in degree `n` it is the linear automorphism
`TauCeti.stableQuasisymmetricReverse R n`.

The reversal sends the monomial quasisymmetric function `M_α` to `M_(αʳ)`, where `αʳ` is the
composition `α` with its parts in the opposite order, and likewise the fundamental quasisymmetric
function `F_α` to `F_(αʳ)`. So it permutes the monomial basis of `QSym_R` and, over a commutative
ring, the fundamental basis. In particular it is not the identity on `QSym_R` for a nontrivial
`R`, since it exchanges `M_((2,1))` and `M_((1,2))`. It fixes every symmetric function: symmetric
polynomials do not change when the variables are permuted.

The infinite alphabet `x_0, x_1, …` has a first letter and no last one, so its order cannot be
reversed; `ρ` is defined through the finite alphabets.

## Main definitions

* `TauCeti.stableQuasisymmetricReverse R n`: the reversal of the quasisymmetric functions of
  degree `n`, as a linear automorphism.
* `TauCeti.QuasisymmetricFunction.reverse R`: the reversal `ρ` of the ring of quasisymmetric
  functions, as an algebra automorphism.

## Main results

* `TauCeti.QuasisymmetricFunction.specialization_reverse`: in every finite alphabet, `ρ` reverses
  the order of the variables.
* `TauCeti.QuasisymmetricFunction.reverse_reverse`: `ρ` is an involution.
* `TauCeti.stableQuasisymmetricReverse_stableMonomialQuasisymmetric`: `ρ(M_α) = M_(αʳ)`.
* `TauCeti.stableQuasisymmetricReverse_stableFundamentalQuasisymmetric`: `ρ(F_α) = F_(αʳ)`.
* `TauCeti.QuasisymmetricFunction.reverse_monomialBasis`,
  `TauCeti.QuasisymmetricFunction.reverse_fundamentalBasis`: the same on the monomial and the
  fundamental basis of `QSym_R`.
* `TauCeti.QuasisymmetricFunction.reverse_toQuasisymmetricFunction`: `ρ` fixes the symmetric
  functions.

## References

* K. Luoto, S. Mykytiuk and S. van Willigenburg, *An Introduction to Quasisymmetric Schur
  Functions*, §3.6, where `ρ` is one of the automorphisms of `QSym`.
-/

public section

namespace TauCeti

open MvPolynomial DirectSum

section Degree

variable (R : Type*) [CommSemiring R] (n : ℕ)

/-- The reversal of the quasisymmetric functions of degree `n`, before it is known to be an
involution. -/
private noncomputable def stableQuasisymmetricReverseAux :
    stableQuasisymmetricSubmodule R n →ₗ[R] stableQuasisymmetricSubmodule R n :=
  LinearMap.codRestrict _
    (LinearMap.pi fun d => (rename Fin.rev).toLinearMap ∘ₗ stableQuasisymmetricProj R n d)
    fun f => mem_stableQuasisymmetricSubmodule.mpr fun d =>
      ⟨(isQuasisymmetric_stableQuasisymmetricProj d f).rename_of_strictAnti Fin.rev_strictAnti
        Fin.rev_surjective,
      (isHomogeneous_stableQuasisymmetricProj d f).rename_isHomogeneous, by
        simpa only [LinearMap.pi_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          aeval_snoc_zero_stableQuasisymmetricProj] using
          (isQuasisymmetric_stableQuasisymmetricProj (d + 1) f).aeval_snoc_zero_rename_rev⟩

private theorem stableQuasisymmetricProj_stableQuasisymmetricReverseAux (d : ℕ)
    (f : stableQuasisymmetricSubmodule R n) :
    stableQuasisymmetricProj R n d (stableQuasisymmetricReverseAux R n f) =
      rename Fin.rev (stableQuasisymmetricProj R n d f) := by
  simp only [stableQuasisymmetricProj_apply, stableQuasisymmetricReverseAux,
    LinearMap.codRestrict_apply, LinearMap.pi_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]

private theorem involutive_stableQuasisymmetricReverseAux :
    Function.Involutive (stableQuasisymmetricReverseAux R n) := fun f =>
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [stableQuasisymmetricProj_stableQuasisymmetricReverseAux, rename_rename,
      Fin.rev_involutive.comp_self]

/-- **The reversal of the quasisymmetric functions of degree `n`**: the linear automorphism
reversing the order of the variables in the member of a compatible family in each finite alphabet
(`TauCeti.stableQuasisymmetricProj_stableQuasisymmetricReverse`). It is its own inverse
(`TauCeti.stableQuasisymmetricReverse_symm`). -/
noncomputable def stableQuasisymmetricReverse :
    stableQuasisymmetricSubmodule R n ≃ₗ[R] stableQuasisymmetricSubmodule R n :=
  .ofInvolutive (stableQuasisymmetricReverseAux R n)
    (involutive_stableQuasisymmetricReverseAux R n)

variable {R n}

/-- **The reversal is computed in each finite alphabet** by reversing the order of the
variables. -/
@[simp]
theorem stableQuasisymmetricProj_stableQuasisymmetricReverse (d : ℕ)
    (f : stableQuasisymmetricSubmodule R n) :
    stableQuasisymmetricProj R n d (stableQuasisymmetricReverse R n f) =
      rename Fin.rev (stableQuasisymmetricProj R n d f) := by
  rw [stableQuasisymmetricReverse, LinearEquiv.coe_ofInvolutive,
    stableQuasisymmetricProj_stableQuasisymmetricReverseAux]

/-- The reversal of the quasisymmetric functions of degree `n` is an involution. -/
@[simp]
theorem stableQuasisymmetricReverse_stableQuasisymmetricReverse
    (f : stableQuasisymmetricSubmodule R n) :
    stableQuasisymmetricReverse R n (stableQuasisymmetricReverse R n f) = f := by
  simpa only [stableQuasisymmetricReverse, LinearEquiv.coe_ofInvolutive] using
    involutive_stableQuasisymmetricReverseAux R n f

variable (R n) in
/-- The reversal of the quasisymmetric functions of degree `n` is its own inverse. -/
@[simp]
theorem stableQuasisymmetricReverse_symm :
    (stableQuasisymmetricReverse R n).symm = stableQuasisymmetricReverse R n :=
  LinearEquiv.ext fun f => (LinearEquiv.symm_apply_eq _).mpr
    (stableQuasisymmetricReverse_stableQuasisymmetricReverse f).symm

/-- **The reversal sends `M_α` to `M_(αʳ)`**, for the reversed composition `αʳ`. -/
@[simp]
theorem stableQuasisymmetricReverse_stableMonomialQuasisymmetric (α : Composition n) :
    stableQuasisymmetricReverse R n (stableMonomialQuasisymmetric R α) =
      stableMonomialQuasisymmetric R α.reverse :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [rename_monomialQuasisymmetric_of_strictAnti Fin.rev_strictAnti Fin.rev_surjective]

/-- **The reversal sends `F_α` to `F_(αʳ)`**, for the reversed composition `αʳ`. -/
@[simp]
theorem stableQuasisymmetricReverse_stableFundamentalQuasisymmetric (α : Composition n) :
    stableQuasisymmetricReverse R n (stableFundamentalQuasisymmetric R α) =
      stableFundamentalQuasisymmetric R α.reverse :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [rename_fundamentalQuasisymmetric_of_strictAnti Fin.rev_strictAnti Fin.rev_surjective]

/-- **The reversal fixes the symmetric functions of degree `n`.** -/
@[simp]
theorem stableQuasisymmetricReverse_stableSymmetricToQuasisymmetric
    (f : stableSymmetricSubmodule R n) :
    stableQuasisymmetricReverse R n (stableSymmetricToQuasisymmetric R n f) =
      stableSymmetricToQuasisymmetric R n f :=
  stableQuasisymmetricSubmodule_ext fun d => by
    have hrev : ⇑(Fin.revPerm (n := d)) = Fin.rev := funext Fin.revPerm_apply
    simpa [hrev] using
      (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).prop).1 Fin.revPerm

end Degree

namespace QuasisymmetricFunction

variable {R : Type*} [CommSemiring R] {n : ℕ}

private theorem specialization_congrLinearEquiv_stableQuasisymmetricReverse (d : ℕ)
    (x : QuasisymmetricFunction R) :
    specialization R d (DirectSum.congrLinearEquiv (stableQuasisymmetricReverse R) x) =
      rename Fin.rev (specialization R d x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f => simp [DirectSum.coe_congrLinearEquiv]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (R) in
/-- **The reversal `ρ` of the ring of quasisymmetric functions**: the algebra automorphism of
`QSym_R` that reverses the order of the variables in every finite alphabet
(`TauCeti.QuasisymmetricFunction.specialization_reverse`). It is its own inverse
(`TauCeti.QuasisymmetricFunction.reverse_symm`). -/
noncomputable def reverse : QuasisymmetricFunction R ≃ₐ[R] QuasisymmetricFunction R :=
  .ofLinearEquiv (DirectSum.congrLinearEquiv (stableQuasisymmetricReverse R))
    fun x y => ext_specialization fun d => by
      simp only [specialization_congrLinearEquiv_stableQuasisymmetricReverse, map_mul]

/-- **`ρ` reverses the order of the variables in every finite alphabet.** -/
@[simp]
theorem specialization_reverse (d : ℕ) (x : QuasisymmetricFunction R) :
    specialization R d (reverse R x) = rename Fin.rev (specialization R d x) := by
  rw [reverse, AlgEquiv.ofLinearEquiv_apply,
    specialization_congrLinearEquiv_stableQuasisymmetricReverse]

/-- `ρ` acts on each degree by `TauCeti.stableQuasisymmetricReverse`. -/
@[simp]
theorem reverse_apply (x : QuasisymmetricFunction R) (n : ℕ) :
    reverse R x n = stableQuasisymmetricReverse R n (x n) := by
  rw [reverse, AlgEquiv.ofLinearEquiv_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_apply, LinearEquiv.coe_toLinearMap]

/-- `ρ` sends a quasisymmetric function of degree `n` to its reversal in degree `n`. -/
@[simp]
theorem reverse_of (f : stableQuasisymmetricSubmodule R n) :
    reverse R (DirectSum.of _ n f) = DirectSum.of _ n (stableQuasisymmetricReverse R n f) :=
  ext_specialization fun d => by simp

/-- **`ρ` is an involution.** -/
@[simp]
theorem reverse_reverse (x : QuasisymmetricFunction R) : reverse R (reverse R x) = x :=
  DirectSum.ext fun n => by simp

variable (R) in
/-- `ρ` is its own inverse. -/
@[simp]
theorem reverse_symm : (reverse R).symm = reverse R :=
  AlgEquiv.ext fun x => (AlgEquiv.symm_apply_eq _).mpr (reverse_reverse x).symm

/-- **`ρ` fixes the symmetric functions**: it restricts to the identity along the inclusion
`ι : Λ_R → QSym_R`. -/
@[simp]
theorem reverse_toQuasisymmetricFunction (x : SymmetricFunction R) :
    reverse R (SymmetricFunction.toQuasisymmetricFunction R x) =
      SymmetricFunction.toQuasisymmetricFunction R x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **`ρ` permutes the monomial basis**: it sends `M_α` to `M_(αʳ)`, for the reversed composition
`αʳ`. -/
theorem reverse_monomialBasis (α : Σ n : ℕ, Composition n) :
    reverse R (monomialBasis R α) = monomialBasis R ⟨α.1, α.2.reverse⟩ := by
  simp

end QuasisymmetricFunction

/-- **`ρ` permutes the fundamental basis**: over a commutative ring, it sends `F_α` to `F_(αʳ)`,
for the reversed composition `αʳ`. -/
theorem QuasisymmetricFunction.reverse_fundamentalBasis {R : Type*} [CommRing R]
    (α : Σ n : ℕ, Composition n) :
    QuasisymmetricFunction.reverse R (QuasisymmetricFunction.fundamentalBasis R α) =
      QuasisymmetricFunction.fundamentalBasis R ⟨α.1, α.2.reverse⟩ := by
  simp

end TauCeti
