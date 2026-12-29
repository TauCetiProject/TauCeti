/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.Algebra.CharP.Frobenius.PowRingHom

/-!
# Relative Frobenius on the perfection tower

Let `R` be a perfect ring of prime characteristic `p`, `B` a commutative `R`-algebra and `t : R`.
At the `n`th stage `B ⊗[R,F⁻ⁿ] R`, write `tensor` for a pure tensor and `parameter` for `1 ⊗ t`.
The `transition` raises the first factor to the power `p`. The `liftEquiv` goes in the opposite
direction and raises the second factor to the power `p`. Thus `quotientLift` identifies the next
stage modulo the parameter with the current one modulo its `p`th power.

The two composites on quotients are computed in `quotientMap_comp_quotientLift` and
`quotientLift_comp_quotientMap`. These give the control equations for the relative Frobenius tower.

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*,
  Definition III.2.18 (perfection) and the proof of Corollary III.2.19 (relative Frobenius).
-/

public noncomputable section

open Ideal TensorProduct

namespace TauCeti.RelativeFrobeniusTower

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
  (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p] (n : ℕ)

/-- The right copy of the base ring, with scalar action twisted by inverse Frobenius. -/
def Scalars (R : Type*) (_p _n : ℕ) := R

/-- The twist does not change ring operations. -/
instance : CommRing (Scalars R p n) := inferInstanceAs (CommRing R)

/-- The identification of the underlying rings, before twisting the scalar action. -/
def scalarEquiv : R ≃+* Scalars R p n := RingEquiv.refl R

/-- Scalars act through inverse iterated Frobenius. -/
instance : Algebra R (Scalars R p n) :=
  ((iterateFrobeniusEquiv R p n).symm.trans (scalarEquiv R p n)).toRingHom.toAlgebra

/-- The twisted structure map reads as inverse iterated Frobenius in the original ring. -/
@[simp]
theorem scalarEquiv_symm_algebraMap (c : R) :
    (scalarEquiv R p n).symm (algebraMap R (Scalars R p n) c) =
      (iterateFrobeniusEquiv R p n).symm c :=
  (scalarEquiv R p n).symm_apply_apply _

/-- Iterated Frobenius cancels the twist on the scalar factor. -/
@[simp]
theorem algebraMap_iterateFrobenius (c : R) :
    algebraMap R (Scalars R p n) (iterateFrobenius R p n c) = scalarEquiv R p n c :=
  congrArg (scalarEquiv R p n) ((iterateFrobeniusEquiv R p n).symm_apply_apply c)

/-- Base change along inverse iterated Frobenius. An abbreviation keeps the tensor product
instances available at each stage. -/
abbrev Stage := B ⊗[R] Scalars R p n

/-- The pure tensor with left factor `b` and right factor `c` in the twisted base change. -/
def tensor (b : B) (c : R) : Stage R B p n := b ⊗ₜ[R] scalarEquiv R p n c

private def left : B ≃+* Stage R B p n :=
  RingEquiv.ofBijective (Algebra.TensorProduct.includeLeft : B →ₐ[R] Stage R B p n)
    (Algebra.TensorProduct.includeLeft_bijective
      ((iterateFrobeniusEquiv R p n).symm.trans (scalarEquiv R p n)).bijective)

/-- Move a scalar through the balancing relation for the inverse twist. -/
private theorem tensor_eq (b : B) (c : R) :
    tensor R B p n b c = left R B p n (c ^ p ^ n • b) := by
  have hc : (c ^ p ^ n) • (1 : Scalars R p n) = scalarEquiv R p n c := by
    rw [← Algebra.algebraMap_eq_smul_one, ← iterateFrobeniusEquiv_def]
    exact algebraMap_iterateFrobenius R p n c
  simp only [tensor, left, RingEquiv.ofBijective_apply, Algebra.TensorProduct.includeLeft_apply,
    TensorProduct.smul_tmul, hc]

/-- Relative Frobenius from one twist to the next. -/
def transition : Stage R B p n →+* Stage R B p (n + 1) :=
  let h : (p : B) = 0 := by
    rw [← map_natCast (algebraMap R B), CharP.cast_eq_zero R p, map_zero]
  (left R B p (n + 1)).toRingHom.comp
    ((powRingHom B p h).comp (left R B p n).symm.toRingHom)

/-- The transition fixes the right factor. -/
@[simp]
theorem transition_tensor (b : B) (c : R) :
    transition R B p n (tensor R B p n b c) = tensor R B p (n + 1) (b ^ p) c := by
  simp [transition, tensor_eq, powRingHom_apply, smul_pow, pow_succ, pow_mul]

/-- The change of twist in the opposite direction, acting by Frobenius on scalars. -/
def liftEquiv : Stage R B p (n + 1) ≃+* Stage R B p n :=
  (left R B p (n + 1)).symm.trans (left R B p n)

/-- The lift fixes the left factor. -/
@[simp]
theorem liftEquiv_tensor (b : B) (c : R) :
    liftEquiv R B p n (tensor R B p (n + 1) b c) = tensor R B p n b (c ^ p) := by
  simp only [liftEquiv, tensor_eq, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    pow_succ', pow_mul]

/-- The inverse lift removes the power on the scalar factor. -/
@[simp]
theorem liftEquiv_symm_tensor (b : B) (c : R) :
    (liftEquiv R B p n).symm (tensor R B p n b (c ^ p)) = tensor R B p (n + 1) b c :=
  (liftEquiv R B p n).symm_apply_eq.mpr (liftEquiv_tensor R B p n b c).symm

variable (t : R)

/-- The marked element from the right scalar factor. -/
def parameter : Stage R B p n := tensor R B p n 1 t

/-- Transitions preserve the marked element. -/
@[simp]
theorem transition_parameter :
    transition R B p n (parameter R B p n t) = parameter R B p (n + 1) t := by
  simp [parameter]

/-- The lift takes the next parameter to the current parameter raised to the power `p`. -/
@[simp]
theorem liftEquiv_parameter :
    liftEquiv R B p n (parameter R B p (n + 1) t) = parameter R B p n t ^ p := by
  rw [parameter, liftEquiv_tensor, parameter]
  simp only [tensor_eq, ← map_pow, smul_pow, one_pow, ← pow_mul, mul_comm p]

/-- The change of twist modulo the parameter on the source and its power on the target. -/
def quotientLift :
    Stage R B p (n + 1) ⧸ span {parameter R B p (n + 1) t} ≃+*
      Stage R B p n ⧸ span {parameter R B p n t ^ p} :=
  quotientEquiv _ _ (liftEquiv R B p n) (by
    simp [Ideal.map_span])

/-- The quotient lift acts on representatives by the change of twist. -/
@[simp]
theorem quotientLift_mk (x : Stage R B p (n + 1)) :
    quotientLift R B p n t (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (liftEquiv R B p n x) :=
  quotientEquiv_mk _ _ _ _ x

/-- The inverse quotient lift acts on representatives by the inverse change of twist. -/
@[simp]
theorem quotientLift_symm_mk (x : Stage R B p n) :
    (quotientLift R B p n t).symm (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ ((liftEquiv R B p n).symm x) :=
  quotientEquiv_symm_mk _ _ _ _ x

/-- The parameter power divides the characteristic at every stage. -/
theorem parameter_pow_dvd :
    parameter R B p n t ^ p ∣ (p : Stage R B p n) := by
  rw [← map_natCast (algebraMap R (Stage R B p n)), CharP.cast_eq_zero R p, map_zero]
  exact dvd_zero _

/-- The lift followed by the transition on the power quotients is relative Frobenius. -/
theorem quotientMap_comp_quotientLift :
    (quotientMap (span {parameter R B p (n + 1) t ^ p}) (transition R B p n)
      (I := span {parameter R B p n t ^ p}) (by simp)).comp (quotientLift R B p n t).toRingHom =
      frobeniusModPow p (parameter_pow_dvd R B p (n + 1) t) := by
  refine Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ ?_
  simp [quotientMap_mk, transition, liftEquiv, powRingHom_apply]

/-- The next transition followed by the next lift gives the same relative Frobenius. -/
theorem quotientLift_comp_quotientMap :
    (quotientLift R B p (n + 1) t).toRingHom.comp
      (quotientMap (span {parameter R B p (n + 2) t}) (transition R B p (n + 1))
        (I := span {parameter R B p (n + 1) t}) (by simp)) =
      frobeniusModPow p (parameter_pow_dvd R B p (n + 1) t) := by
  refine Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ ?_
  simp [quotientMap_mk, transition, liftEquiv, powRingHom_apply]

end TauCeti.RelativeFrobeniusTower

