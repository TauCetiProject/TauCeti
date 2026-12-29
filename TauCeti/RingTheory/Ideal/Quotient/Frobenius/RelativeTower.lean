/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.Twist
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.Algebra.CharP.Lemmas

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

open Ideal

namespace TauCeti.RelativeFrobeniusTower

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
  (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p] (n : ℕ)

/-- Base change along inverse iterated Frobenius. The abbreviation retains the ring
and algebra instances of the twist. -/
abbrev Stage := AlgebraTwist (iterateFrobeniusEquiv R p n).symm.toRingHom B

/-- The pure tensor with left factor `b` and right factor `c` in the twisted base change. -/
def tensor (b : B) (c : R) : Stage R B p n :=
  c • AlgebraTwist.mk (iterateFrobeniusEquiv R p n).symm.toRingHom B b

/-- The next inverse twist absorbs one application of Frobenius. -/
private theorem twist_succ :
    (iterateFrobeniusEquiv R p n).symm.toRingHom =
      (iterateFrobeniusEquiv R p (n + 1)).symm.toRingHom.comp (frobenius R p) := by
  ext c
  -- Read the two ring homomorphisms as functions before cancelling the inverse.
  change (iterateFrobeniusEquiv R p n).symm c =
    (iterateFrobeniusEquiv R p (n + 1)).symm (c ^ p)
  rw [iterateFrobeniusEquiv_symm_add_apply, ← iterateFrobeniusEquiv_one_apply,
    RingEquiv.symm_apply_apply]

/-- Relative Frobenius from one twist to the next. -/
def transition : Stage R B p n →+* Stage R B p (n + 1) :=
  (AlgebraTwist.mapSemilinear (twist_succ R p n)
    (powRingHom B p (natCast_eq_zero_of_algebra (CharP.cast_eq_zero R p) B))
    (fun c ↦ by rw [powRingHom_apply, frobenius_def, map_pow])).toRingHom

/-- The transition fixes the right factor. -/
@[simp]
theorem transition_tensor (b : B) (c : R) :
    transition R B p n (tensor R B p n b c) = tensor R B p (n + 1) (b ^ p) c := by
  rw [transition, tensor, tensor, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [map_smul, AlgebraTwist.mapSemilinear_mk, powRingHom_apply]

/-- The change of twist in the opposite direction, acting by Frobenius on scalars. -/
def liftEquiv : Stage R B p (n + 1) ≃+* Stage R B p n :=
  (AlgebraTwist.untwistEquiv B (φ := (iterateFrobeniusEquiv R p (n + 1)).symm.toRingHom)
    (iterateFrobeniusEquiv R p (n + 1)).symm.bijective).trans
    (AlgebraTwist.untwistEquiv B (φ := (iterateFrobeniusEquiv R p n).symm.toRingHom)
      (iterateFrobeniusEquiv R p n).symm.bijective).symm

/-- The lift fixes the left factor. -/
@[simp]
theorem liftEquiv_tensor (b : B) (c : R) :
    liftEquiv R B p n (tensor R B p (n + 1) b c) = tensor R B p n b (c ^ p) := by
  have move (m : ℕ) (u : R) :
      tensor R B p m b u =
        AlgebraTwist.mk (iterateFrobeniusEquiv R p m).symm.toRingHom B (u ^ p ^ m • b) := by
    rw [tensor, AlgebraTwist.mk_smul, ← iterateFrobeniusEquiv_def]
    exact congrArg (fun r : R ↦ r • AlgebraTwist.mk
      (iterateFrobeniusEquiv R p m).symm.toRingHom B b)
      ((iterateFrobeniusEquiv R p m).symm_apply_apply u).symm
  rw [move, move, pow_succ' p n, pow_mul]
  let e (m : ℕ) := AlgebraTwist.untwistEquiv B
    (φ := (iterateFrobeniusEquiv R p m).symm.toRingHom)
    (iterateFrobeniusEquiv R p m).symm.bijective
  apply (e n).injective
  rw [liftEquiv, RingEquiv.trans_apply]
  refine (RingEquiv.apply_symm_apply (e n) _).trans ?_
  exact (AlgebraTwist.untwistEquiv_mk B
    (φ := (iterateFrobeniusEquiv R p (n + 1)).symm.toRingHom) _ _).trans
    (AlgebraTwist.untwistEquiv_mk B (φ := (iterateFrobeniusEquiv R p n).symm.toRingHom) _ _).symm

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
  rw [tensor, tensor, smul_pow, map_one, one_pow]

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
  rw [natCast_eq_zero_of_algebra (CharP.cast_eq_zero R p) (Stage R B p n)]
  exact dvd_zero _

/-- It suffices to check Frobenius on tensors with scalar factor one. -/
private theorem eq_frobeniusModPow_of_tensor_one
    (f : Stage R B p n ⧸ span {parameter R B p n t} →+*
      Stage R B p n ⧸ span {parameter R B p n t ^ p})
    (hf : ∀ b : B, f (Ideal.Quotient.mk _ (tensor R B p n b 1)) =
      Ideal.Quotient.mk _ (tensor R B p n (b ^ p) 1)) :
    f = frobeniusModPow p (parameter_pow_dvd R B p n t) := by
  refine Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ ?_
  obtain ⟨b, rfl⟩ := (AlgebraTwist.mk_bijective B
    (φ := (iterateFrobeniusEquiv R p n).symm.toRingHom)
    (iterateFrobeniusEquiv R p n).symm.bijective).surjective x
  have hb := hf b
  rw [tensor, tensor, one_smul, one_smul, map_pow] at hb
  exact hb.trans (frobeniusModPow_mk (p := p) (h := parameter_pow_dvd R B p n t)
    (AlgebraTwist.mk (iterateFrobeniusEquiv R p n).symm.toRingHom B b)).symm

/-- The lift followed by the transition on the power quotients is relative Frobenius. -/
theorem quotientMap_comp_quotientLift :
    (quotientMap (span {parameter R B p (n + 1) t ^ p}) (transition R B p n)
      (I := span {parameter R B p n t ^ p}) (by simp)).comp (quotientLift R B p n t).toRingHom =
      frobeniusModPow p (parameter_pow_dvd R B p (n + 1) t) := by
  apply eq_frobeniusModPow_of_tensor_one
  intro b
  simp [quotientMap_mk]

/-- The next transition followed by the next lift gives the same relative Frobenius. -/
theorem quotientLift_comp_quotientMap :
    (quotientLift R B p (n + 1) t).toRingHom.comp
      (quotientMap (span {parameter R B p (n + 2) t}) (transition R B p (n + 1))
        (I := span {parameter R B p (n + 1) t}) (by simp)) =
      frobeniusModPow p (parameter_pow_dvd R B p (n + 1) t) := by
  apply eq_frobeniusModPow_of_tensor_one
  intro b
  simp [quotientMap_mk]

end TauCeti.RelativeFrobeniusTower

