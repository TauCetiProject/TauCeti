/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HopfAlgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PsumScale.Basic
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Scaling the power sums is a morphism of Hopf algebras

Let `R` be a `ℚ`-algebra and `c : ℕ → R` a weight. The positive power sums `pᵣ` are primitive
elements of the Hopf algebra `Λ_R`, and any multiple of a primitive element is primitive, so the
algebra endomorphism `TauCeti.SymmetricFunction.psumScale c`, `pᵣ ↦ c(r) pᵣ`, commutes with the
comultiplication and the counit on the power sums. Since the power sums generate `Λ_R` as an
algebra, it commutes with them everywhere. It is therefore a morphism of bialgebras, and hence
commutes with the antipode.

This is what makes the skewing operators `f^⊥_c` of a weighted Hall inner product
(`TauCeti.SymmetricFunction.weightedSkew`) satisfy the same Leibniz rule as the Hall skewing
operators.

## Main definitions

* `TauCeti.SymmetricFunction.psumScaleBialgHom c`: `psumScale c` as a morphism of bialgebras.

## Main results

* `TauCeti.SymmetricFunction.comul_psumScale`, `TauCeti.SymmetricFunction.counit_psumScale`,
  `TauCeti.SymmetricFunction.antipode_psumScale`: `psumScale c` commutes with the
  comultiplication, the counit and the antipode, so it is a morphism of Hopf algebras.

## Implementation notes

The statements and the bundling follow `TauCeti.SymmetricFunction.comul_adams`,
`TauCeti.SymmetricFunction.counit_adams`, `TauCeti.SymmetricFunction.adamsBialgHom` and
`TauCeti.SymmetricFunction.antipode_adams` for the Adams operations.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Example 25: the comultiplication of `Λ`, for which the power sums are primitive;
  Chapter VI, Section 2: the endomorphisms of `Λ` scaling each power sum `pᵣ`.
-/

public section

open TensorProduct

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Scaling the power sums commutes with the comultiplication**:
`Δ(psumScale c f) = (psumScale c ⊗ psumScale c)(Δ f)`. -/
@[simp]
theorem comul_psumScale (c : ℕ → R) (x : SymmetricFunction R) :
    Coalgebra.comul (R := R) (psumScale c x) =
      Algebra.TensorProduct.map (psumScale c) (psumScale c) (Coalgebra.comul (R := R) x) := by
  -- Both sides are algebra homomorphisms, and they agree on the primitive power sums.
  have h : (Bialgebra.comulAlgHom R (SymmetricFunction R)).comp (psumScale c) =
      (Algebra.TensorProduct.map (psumScale c) (psumScale c)).comp
        (Bialgebra.comulAlgHom R (SymmetricFunction R)) :=
    algHom_ext_of_stablePsum fun r => by
      simp [comul_of_stablePsum, smul_tmul', tmul_smul]
  exact AlgHom.congr_fun h x

/-- **Scaling the power sums commutes with the counit**: `ε(psumScale c f) = ε(f)`. -/
@[simp]
theorem counit_psumScale (c : ℕ → R) (x : SymmetricFunction R) :
    Coalgebra.counit (R := R) (psumScale c x) = Coalgebra.counit (R := R) x := by
  -- Both sides are algebra homomorphisms, and they vanish on the positive power sums.
  have h : (Bialgebra.counitAlgHom R (SymmetricFunction R)).comp (psumScale c) =
      Bialgebra.counitAlgHom R (SymmetricFunction R) :=
    algHom_ext_of_stablePsum fun r => by simp [counit_of_ne_zero]
  exact AlgHom.congr_fun h x

/-- **Scaling the power sums by a weight `c`, as a morphism of bialgebras.** -/
noncomputable def psumScaleBialgHom (c : ℕ → R) :
    SymmetricFunction R →ₐc[R] SymmetricFunction R :=
  BialgHom.ofAlgHom (psumScale c) (AlgHom.ext fun x => counit_psumScale c x)
    (AlgHom.ext fun x => (comul_psumScale c x).symm)

/-- The bialgebra morphism `TauCeti.SymmetricFunction.psumScaleBialgHom` is the scaling of the
power sums. -/
@[simp]
theorem psumScaleBialgHom_apply (c : ℕ → R) (x : SymmetricFunction R) :
    psumScaleBialgHom c x = psumScale c x :=
  (rfl)

/-- The algebra homomorphism underlying `TauCeti.SymmetricFunction.psumScaleBialgHom` is the
scaling of the power sums. -/
@[simp]
theorem psumScaleBialgHom_toAlgHom (c : ℕ → R) :
    (psumScaleBialgHom c : SymmetricFunction R →ₐ[R] SymmetricFunction R) = psumScale c :=
  AlgHom.ext (psumScaleBialgHom_apply c)

/-- **Scaling the power sums commutes with the antipode**: `S(psumScale c f) = psumScale c (S f)`,
so `psumScale c` is a morphism of Hopf algebras. -/
@[simp]
theorem antipode_psumScale (c : ℕ → R) (x : SymmetricFunction R) :
    HopfAlgebra.antipode R (psumScale c x) = psumScale c (HopfAlgebra.antipode R x) := by
  rw [← psumScaleBialgHom_apply, ← psumScaleBialgHom_apply, BialgHomClass.map_antipode]

end TauCeti.SymmetricFunction
