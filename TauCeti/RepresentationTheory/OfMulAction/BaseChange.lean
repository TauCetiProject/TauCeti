/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.ScalarExtension
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.OfMulAction
import TauCeti.RepresentationTheory.Invariants

/-!
# Change of coefficients for permutation representations

Extending the coefficients `R[X] → S[X]` along an algebra `R → S` commutes with the permutation
action of a monoid on `X` (`TauCeti.monoidAlgebraScalarMap_ofMulAction`), and it computes the
identification `S ⊗_R R[X] ≅ S[X]` of representations on pure tensors
(`TauCeti.baseChangeOfMulActionEquiv_tmul`).

Let a group `I` act on a set `X`. Over a commutative ring `k`, the invariants of the permutation
representation `k[X]` are free on the finite orbits, with the orbit sums as basis
(`TauCeti.invariantFiniteOrbitSumBasis`). Hence for every commutative `k`-algebra `B`, flat or
not, the comparison map `B ⊗_k k[X]^I → (B ⊗_k k[X])^I` (`Representation.invariantsBaseChangeMap`)
is bijective (`Representation.invariantsBaseChangeMap_ofMulAction_bijective`): after identifying
`B ⊗_k k[X]` with `B[X]` (`TauCeti.baseChangeOfMulActionEquiv`), it sends the base change of the
orbit-sum basis over `k` to the orbit-sum basis over `B`. For subgroups `U, U'` of a group `G`
this gives `B ⊗ A[G/U']^U ≅ (B ⊗ A[G/U'])^U`, the permutation-module case of change of
coefficients for smooth representations.

## Main results

* `TauCeti.monoidAlgebraScalarMap_ofMulAction`: extending coefficients commutes with the
  permutation action.
* `TauCeti.baseChangeOfMulActionEquiv_tmul`: the identification `S ⊗_R R[X] ≅ S[X]` sends `a ⊗ v`
  to `a` times `v` with extended coefficients.
* `Representation.invariantsBaseChangeMap_ofMulAction_bijective`: for any commutative
  `k`-algebra `B`, `B ⊗_k k[X]^I → (B ⊗_k k[X])^I` is bijective.
-/

public section

open MonoidAlgebra MulAction TensorProduct TauCeti

namespace TauCeti

section ScalarMap

variable {R : Type*} (S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
  {G X : Type*} [Monoid G] [MulAction G X]

/-- Extending coefficients along `R → S` commutes with the permutation action of a monoid on `X`. -/
@[simp]
theorem monoidAlgebraScalarMap_ofMulAction (g : G) (v : MonoidAlgebra R X) :
    monoidAlgebraScalarMap R S X (Representation.ofMulAction R G X g v) =
      Representation.ofMulAction S G X g (monoidAlgebraScalarMap R S X v) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single x a => simp

variable {S} (G) in
/-- The identification `S ⊗_R R[X] ≅ S[X]` of `TauCeti.baseChangeOfMulActionEquiv` sends `a ⊗ v` to
`a` times `v` with its coefficients extended along `R → S`. -/
theorem baseChangeOfMulActionEquiv_tmul (a : S) (v : MonoidAlgebra R X) :
    baseChangeOfMulActionEquiv R S G X (a ⊗ₜ[R] v) = a • monoidAlgebraScalarMap R S X v := by
  -- The case `a = 1` is `coeff_baseChangeOfMulActionEquiv_one_tmul`, read coefficientwise; the
  -- general case follows by `S`-linearity.
  have h : baseChangeOfMulActionEquiv R S G X (1 ⊗ₜ[R] v) = monoidAlgebraScalarMap R S X v := by
    ext x
    rw [coeff_baseChangeOfMulActionEquiv_one_tmul, coeff_monoidAlgebraScalarMap]
  rw [← h, ← map_smul, smul_tmul', smul_eq_mul, mul_one]

end ScalarMap

end TauCeti

namespace Representation

variable {k B I X : Type*} [CommRing k] [CommRing B] [Algebra k B] [Group I] [MulAction I X]

/-- **Change of coefficients commutes with the invariants of a permutation representation.**
For a group `I` acting on a set `X` and any commutative `k`-algebra `B`, flat or not, the
comparison map `B ⊗_k k[X]^I → (B ⊗_k k[X])^I` is bijective: both sides are free on the finite
orbits, and the map matches the orbit sums. -/
theorem invariantsBaseChangeMap_ofMulAction_bijective :
    Function.Bijective (invariantsBaseChangeMap (A := B) (ofMulAction k I X)) := by
  let e := (baseChangeOfMulActionEquiv k B I X).invariantsLinearEquiv
  let β := (invariantFiniteOrbitSumBasis k I X).baseChange B
  let f := β.equiv (invariantFiniteOrbitSumBasis B I X) (_root_.Equiv.refl _)
  -- After `e`, the comparison map is the identification of the two orbit-sum bases.
  have h : e.toLinearMap ∘ₗ invariantsBaseChangeMap (ofMulAction k I X) = f.toLinearMap := by
    refine β.ext fun ω ↦ ?_
    simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      Module.Basis.equiv_apply, _root_.Equiv.refl_apply]
    ext x
    simp only [e, β, Module.Basis.baseChange_apply, Equiv.coe_invariantsLinearEquiv_apply,
      coe_invariantsBaseChangeMap_tmul, coeff_baseChangeOfMulActionEquiv_one_tmul,
      coeff_invariantFiniteOrbitSumBasis]
    by_cases hx : x ∈ ω.val.orbit <;> simp [hx]
  have hb : Function.Bijective (e.toLinearMap ∘ₗ invariantsBaseChangeMap (ofMulAction k I X)) := by
    rw [h]
    exact f.bijective
  exact (e.bijective.of_comp_iff' _).1 hb

end Representation
