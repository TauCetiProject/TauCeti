/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Eigenspace
public import TauCeti.RingTheory.TotallySplit

/-!
# Embedding eigenspaces over a splitting ring

Suppose a commutative algebra `A` over `K` becomes a finite product of copies of `Ω` over a ring `Ω`
with preconnected prime spectrum, for instance a splitting field or a domain. Let `T` be a
commutative `Ω`-algebra with a compatible `K`-algebra structure. Every module over `T ⊗[K] A` is the
internal direct sum over `T` of the joint eigenspaces indexed by the `K`-algebra maps
`φ : A →ₐ[K] Ω`. The summand at `φ` consists of vectors on which `1 ⊗ a` acts by the image of `φ a`
in `T`. This applies in particular to finite separable extensions and to finite étale algebras over
a separably closed extension.

The decomposition is induced by the coordinate idempotents of the split algebra. This gives
the embedding components of a scalar-extended module along with their projections.
The coordinate idempotents themselves are compatible with scalar maps and automorphisms
by `TauCeti.Algebra.IsFiniteSplit.map_tensorProductEquivPiBaseChange_symm_single_one`.

## Main results

* `TauCeti.Algebra.IsFiniteSplit.jointEigenspace_liftEquivRight_eq_smul_top` computes the
  summand cut out by a coordinate idempotent.
* `TauCeti.Algebra.IsFiniteSplit.isInternal_jointEigenspace_liftEquivRight` gives the internal
  direct sum.
* `coe_ofBijective_coeLinearMap_symm_apply_jointEigenspace_liftEquivRight`
  computes an embedding component by the corresponding coordinate idempotent.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §2.1, proof of Lemma 2.1.
-/

public section

open scoped TensorProduct DirectSum Pointwise
open Algebra.TensorProduct

namespace TauCeti.Algebra.IsFiniteSplit

variable {K Ω A T : Type*} [CommSemiring K] [CommRing Ω] [PreconnectedSpace (PrimeSpectrum Ω)]
  [CommSemiring A] [CommRing T]
  [Algebra K Ω] [Algebra K A] [Algebra K T] [Algebra Ω T] [IsScalarTower K Ω T]
  [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)]

variable {M : Type*} [AddCommMonoid M] [Module T M] [Module (T ⊗[K] A) M]
  [IsScalarTower T (T ⊗[K] A) M]

/-- If the prime spectrum of `Ω` is preconnected and `Ω` splits `A`, the embedding eigenspace over
`T` is the image of the corresponding coordinate idempotent of `T ⊗[K] A`. -/
theorem jointEigenspace_liftEquivRight_eq_smul_top [DecidableEq (A →ₐ[K] Ω)]
    (φ : A →ₐ[K] Ω) :
    (liftEquivRight K T A T ((IsScalarTower.toAlgHom K Ω T).comp φ)).jointEigenspace T M =
      (tensorProductEquivPiBaseChange K Ω A T).symm (Pi.single φ 1) •
        (⊤ : Submodule T M) := by
  rw [← evalAlgHom_comp_tensorProductEquivPiBaseChange]
  exact (tensorProductEquivPiBaseChange K Ω A T).jointEigenspace_evalAlgHom_comp_eq_smul_top φ

/-- If the prime spectrum of `Ω` is preconnected and `Ω` splits `A`, the embedding eigenspaces of a
module over `T ⊗[K] A` form an internal direct sum over `T`, acting by restriction along the algebra
map `T → T ⊗[K] A`. -/
theorem isInternal_jointEigenspace_liftEquivRight [DecidableEq (A →ₐ[K] Ω)] :
    DirectSum.IsInternal (fun φ : A →ₐ[K] Ω ↦
      (liftEquivRight K T A T ((IsScalarTower.toAlgHom K Ω T).comp φ)).jointEigenspace T M) := by
  let := finite_algHom K Ω A
  simp_rw [← evalAlgHom_comp_tensorProductEquivPiBaseChange]
  exact (tensorProductEquivPiBaseChange K Ω A T).isInternal_jointEigenspace_evalAlgHom_comp

/-- If the prime spectrum of `Ω` is preconnected and `Ω` splits `A`, the component at `φ` in the
embedding eigenspace decomposition is the action of its coordinate idempotent. -/
@[simp↓]
theorem coe_ofBijective_coeLinearMap_symm_apply_jointEigenspace_liftEquivRight
    [DecidableEq (A →ₐ[K] Ω)] (x : M) (φ : A →ₐ[K] Ω) :
    (((LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun ψ : A →ₐ[K] Ω ↦
        (liftEquivRight K T A T ((IsScalarTower.toAlgHom K Ω T).comp ψ)).jointEigenspace T M))
        isInternal_jointEigenspace_liftEquivRight).symm x φ) : M) =
      (tensorProductEquivPiBaseChange K Ω A T).symm (Pi.single φ 1) • x := by
  let := finite_algHom K Ω A
  let e := tensorProductEquivPiBaseChange K Ω A T
  -- Generalize the summand family together with its dependent internality proof.
  have h (P : (A →ₐ[K] Ω) → Submodule T M)
      (hP : P = fun ψ ↦ ((Pi.evalAlgHom T _ ψ).comp e.toAlgHom).jointEigenspace T M)
      (hI : DirectSum.IsInternal P) :
      (((LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hI).symm x φ) : M) =
        e.symm (Pi.single φ 1) • x := by
    subst P
    exact e.coe_ofBijective_coeLinearMap_symm_apply_jointEigenspace_evalAlgHom_comp x φ
  refine h _ (funext fun ψ ↦ ?_) _
  dsimp only [e]
  rw [evalAlgHom_comp_tensorProductEquivPiBaseChange]

end TauCeti.Algebra.IsFiniteSplit
