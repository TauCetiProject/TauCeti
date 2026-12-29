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
import TauCeti.RingTheory.Perfect.Basic

/-!
# Relative Frobenius on the perfection tower

Let `R` be a perfect commutative semiring of exponential characteristic `p`, let `B` be a
commutative `R`-algebra and let `t : R`. Write `tensor` for a pure tensor in the `n`th
`Stage` of the tower `B ⊗[R,F⁻ⁿ] R` and `parameter` for `ϖ = 1 ⊗ t`.
The ring isomorphism `stageSuccEquiv` from stage `n + 1` to stage `n` acts by Frobenius
on the scalar factor. When `R` is a ring, `quotientLift` identifies stage `n + 1` modulo
`ϖ` with stage `n` modulo `ϖ ^ p`.

In prime characteristic `p`, the relative Frobenius `transition` raises the first factor
to the power `p`. When `R` is also a ring, `quotientMap_comp_quotientLift` and
`quotientLift_comp_quotientMap` identify both composites with `frobeniusModPow`,
as required by `TauCeti.frobeniusModPow_bijective_of_isColimit_tower`.

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*,
  Definition III.2.18 (perfection) and the proof of Corollary III.2.19 (relative Frobenius).
-/

public noncomputable section

open Ideal

namespace TauCeti.RelativeFrobeniusTower

section Twists

variable (R B : Type*) [CommSemiring R] [CommSemiring B] [Algebra R B]
  (p : ℕ) [ExpChar R p] [PerfectRing R p] (n : ℕ)

/-- Base change along inverse iterated Frobenius. The abbreviation retains the ring
and algebra instances of the twist. -/
abbrev Stage := AlgebraTwist ((iterateFrobeniusEquiv R p n).symm : R →+* R) B

/-- The pure tensor with left factor `b` and right factor `c` in the twisted base change. -/
def tensor (b : B) (c : R) : Stage R B p n :=
  c • AlgebraTwist.mk ((iterateFrobeniusEquiv R p n).symm : R →+* R) B b

/-- A pure tensor is a scalar multiple of the tautological generator. -/
-- Keep tensor notation for the evaluation lemmas instead of expanding it in simp.
theorem tensor_eq_smul_mk (b : B) (c : R) :
    tensor R B p n b c = c • AlgebraTwist.mk ((iterateFrobeniusEquiv R p n).symm : R →+* R) B b :=
  (rfl)

-- Keep both additivity rules explicit so that simp does not expand sums into more tensors.
/-- A pure tensor is additive in the algebra factor. -/
theorem tensor_add_left (b b' : B) (c : R) :
    tensor R B p n (b + b') c = tensor R B p n b c + tensor R B p n b' c := by
  simp only [tensor_eq_smul_mk, map_add, smul_add]

/-- A pure tensor is additive in the scalar factor. -/
theorem tensor_add_right (b : B) (c c' : R) :
    tensor R B p n b (c + c') = tensor R B p n b c + tensor R B p n b c' := by
  simp only [tensor_eq_smul_mk, add_smul]

/-- A pure tensor with zero algebra factor vanishes. -/
@[simp]
theorem tensor_zero_left (c : R) : tensor R B p n 0 c = 0 := by
  rw [tensor_eq_smul_mk, map_zero, smul_zero]

/-- A pure tensor with zero scalar factor vanishes. -/
@[simp]
theorem tensor_zero_right (b : B) : tensor R B p n b 0 = 0 := by
  rw [tensor_eq_smul_mk, zero_smul]

/-- The tensor of the two units is the unit of the stage. -/
@[simp]
theorem tensor_one_one : tensor R B p n 1 1 = 1 := by
  rw [tensor_eq_smul_mk, one_smul, map_one]

/-- Scalars act on the right factor of a pure tensor. -/
@[simp]
theorem smul_tensor (r : R) (b : B) (c : R) :
    r • tensor R B p n b c = tensor R B p n b (r * c) := by
  rw [tensor_eq_smul_mk, tensor_eq_smul_mk, smul_smul]

/-- Move a scalar through the twisted tensor product. -/
@[simp]
theorem tensor_smul (r : R) (b : B) (c : R) :
    tensor R B p n (r • b) c =
      tensor R B p n b ((iterateFrobeniusEquiv R p n).symm r * c) := by
  rw [tensor_eq_smul_mk, tensor_eq_smul_mk, AlgebraTwist.mk_smul, smul_smul, mul_comm c]
  rw [RingHom.coe_coe]

/-- Multiplication of pure tensors is componentwise. -/
@[simp]
theorem tensor_mul_tensor (b b' : B) (c c' : R) :
    tensor R B p n b c * tensor R B p n b' c' = tensor R B p n (b * b') (c * c') := by
  simp only [tensor_eq_smul_mk, map_mul, smul_mul_smul_comm]

/-- Powers of a pure tensor are componentwise. -/
@[simp]
theorem tensor_pow (b : B) (c : R) (k : ℕ) :
    tensor R B p n b c ^ k = tensor R B p n (b ^ k) (c ^ k) := by
  simp only [tensor_eq_smul_mk, map_pow, smul_pow]

/-- The inverse Frobenius twist is bijective as a ring homomorphism. -/
private theorem iterateFrobeniusEquiv_symm_bijective :
    Function.Bijective ((iterateFrobeniusEquiv R p n).symm : R →+* R) := by
  rw [RingHom.coe_coe]
  exact (iterateFrobeniusEquiv R p n).symm.bijective

/-- Every stage element is a pure tensor with scalar factor one. -/
@[elab_as_elim]
theorem tensor_induction_on {motive : Stage R B p n → Prop} (x : Stage R B p n)
    (h : ∀ b : B, motive (tensor R B p n b 1)) : motive x := by
  obtain ⟨b, rfl⟩ := (AlgebraTwist.mk_bijective B
    (φ := ((iterateFrobeniusEquiv R p n).symm : R →+* R))
    (iterateFrobeniusEquiv_symm_bijective R p n)).surjective x
  simpa only [tensor_eq_smul_mk, one_smul] using h b

/-- The change of twist in the opposite direction, acting by Frobenius on scalars. -/
def stageSuccEquiv : Stage R B p (n + 1) ≃+* Stage R B p n :=
  (AlgebraTwist.untwistEquiv B (φ := ((iterateFrobeniusEquiv R p (n + 1)).symm : R →+* R))
    (iterateFrobeniusEquiv_symm_bijective R p (n + 1))).trans
    (AlgebraTwist.untwistEquiv B (φ := ((iterateFrobeniusEquiv R p n).symm : R →+* R))
      (iterateFrobeniusEquiv_symm_bijective R p n)).symm

/-- The stage equivalence fixes the tautological generators. -/
@[simp]
theorem stageSuccEquiv_mk (b : B) :
    stageSuccEquiv R B p n
      (AlgebraTwist.mk ((iterateFrobeniusEquiv R p (n + 1)).symm : R →+* R) B b) =
      AlgebraTwist.mk ((iterateFrobeniusEquiv R p n).symm : R →+* R) B b := by
  rw [stageSuccEquiv, RingEquiv.trans_apply, AlgebraTwist.untwistEquiv_mk,
    AlgebraTwist.untwistEquiv_symm_apply]

/-- The change of twist acts by Frobenius on the scalar factor. -/
@[simp]
theorem stageSuccEquiv_tensor (b : B) (c : R) :
    stageSuccEquiv R B p n (tensor R B p (n + 1) b c) = tensor R B p n b (c ^ p) := by
  obtain ⟨r, rfl⟩ := (iterateFrobeniusEquiv R p (n + 1)).symm.surjective c
  simpa only [tensor_eq_smul_mk, AlgebraTwist.mk_smul, RingHom.coe_coe,
    iterateFrobeniusEquiv_symm_succ_pow] using stageSuccEquiv_mk R B p n (r • b)

/-- The change of twist intertwines scalar maps with Frobenius. -/
@[simp]
theorem stageSuccEquiv_algebraMap (c : R) :
    stageSuccEquiv R B p n (algebraMap R (Stage R B p (n + 1)) c) =
      algebraMap R (Stage R B p n) (c ^ p) := by
  simpa only [tensor_eq_smul_mk, map_one, Algebra.algebraMap_eq_smul_one] using
    stageSuccEquiv_tensor R B p n 1 c

/-- The change of twist is Frobenius-semilinear. -/
@[simp]
theorem stageSuccEquiv_smul (c : R) (x : Stage R B p (n + 1)) :
    stageSuccEquiv R B p n (c • x) = c ^ p • stageSuccEquiv R B p n x := by
  rw [Algebra.smul_def, map_mul, stageSuccEquiv_algebraMap, Algebra.smul_def]

/-- The inverse change of twist fixes the tautological generators. -/
@[simp]
theorem stageSuccEquiv_symm_mk (b : B) :
    (stageSuccEquiv R B p n).symm
      (AlgebraTwist.mk ((iterateFrobeniusEquiv R p n).symm : R →+* R) B b) =
      AlgebraTwist.mk ((iterateFrobeniusEquiv R p (n + 1)).symm : R →+* R) B b :=
  (stageSuccEquiv R B p n).symm_apply_eq.mpr (stageSuccEquiv_mk R B p n b).symm

/-- The inverse change of twist takes the Frobenius root of the scalar factor. -/
@[simp]
theorem stageSuccEquiv_symm_tensor (b : B) (c : R) :
    (stageSuccEquiv R B p n).symm (tensor R B p n b c) =
      tensor R B p (n + 1) b ((frobeniusEquiv R p).symm c) := by
  rw [RingEquiv.symm_apply_eq, stageSuccEquiv_tensor, frobeniusEquiv_symm_pow_p]

/-- The inverse change of twist acts by inverse Frobenius on the scalar map. -/
@[simp]
theorem stageSuccEquiv_symm_algebraMap (c : R) :
    (stageSuccEquiv R B p n).symm (algebraMap R (Stage R B p n) c) =
      algebraMap R (Stage R B p (n + 1)) ((frobeniusEquiv R p).symm c) := by
  rw [RingEquiv.symm_apply_eq, stageSuccEquiv_algebraMap, frobeniusEquiv_symm_pow_p]

/-- The inverse change of twist is semilinear over inverse Frobenius. -/
@[simp]
theorem stageSuccEquiv_symm_smul (c : R) (x : Stage R B p n) :
    (stageSuccEquiv R B p n).symm (c • x) =
      (frobeniusEquiv R p).symm c • (stageSuccEquiv R B p n).symm x := by
  rw [Algebra.smul_def, map_mul, stageSuccEquiv_symm_algebraMap, Algebra.smul_def]

variable (t : R)

/-- The marked element from the right scalar factor. -/
def parameter : Stage R B p n := tensor R B p n 1 t

/-- The parameter is the pure tensor with left factor one. -/
-- The tensor and algebra-map descriptions are alternative rewrites, not simp rules.
theorem parameter_eq_tensor : parameter R B p n t = tensor R B p n 1 t := (rfl)

/-- The parameter is the image of the marked scalar. -/
theorem parameter_eq_algebraMap :
    parameter R B p n t = algebraMap R (Stage R B p n) t := by
  rw [parameter_eq_tensor, tensor_eq_smul_mk, map_one, Algebra.algebraMap_eq_smul_one]

/-- The lift takes the next parameter to the current parameter raised to the power `p`. -/
@[simp]
theorem stageSuccEquiv_parameter :
    stageSuccEquiv R B p n (parameter R B p (n + 1) t) = parameter R B p n t ^ p := by
  rw [parameter_eq_algebraMap, parameter_eq_algebraMap, stageSuccEquiv_algebraMap, map_pow]

/-- The inverse change of twist marks the next stage by the Frobenius root of `t`. -/
@[simp]
theorem stageSuccEquiv_symm_parameter :
    (stageSuccEquiv R B p n).symm (parameter R B p n t) =
      parameter R B p (n + 1) ((frobeniusEquiv R p).symm t) := by
  rw [parameter_eq_algebraMap, parameter_eq_algebraMap, stageSuccEquiv_symm_algebraMap]

end Twists

section Transitions

variable (R B : Type*) [CommSemiring R] [CommSemiring B] [Algebra R B]
  (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p] (n : ℕ)

/-- Relative Frobenius from one twist to the next, linear over the scalar factor. -/
def transition : Stage R B p n →ₐ[R] Stage R B p (n + 1) :=
  AlgebraTwist.mapSemilinear (σ := frobenius R p) (by
    ext c
    rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe]
    rw [frobenius_def, map_pow, iterateFrobeniusEquiv_symm_succ_pow])
    (powRingHom B p (natCast_eq_zero_of_algebra (CharP.cast_eq_zero R p) B))
    (fun c ↦ by rw [powRingHom_apply, frobenius_def, map_pow])

/-- Relative Frobenius raises the tautological generator to the power `p`. -/
@[simp]
theorem transition_mk (b : B) :
    transition R B p n (AlgebraTwist.mk ((iterateFrobeniusEquiv R p n).symm : R →+* R) B b) =
      AlgebraTwist.mk ((iterateFrobeniusEquiv R p (n + 1)).symm : R →+* R) B (b ^ p) := by
  rw [transition, AlgebraTwist.mapSemilinear_mk, powRingHom_apply]

/-- The transition fixes the right factor. -/
@[simp]
theorem transition_tensor (b : B) (c : R) :
    transition R B p n (tensor R B p n b c) = tensor R B p (n + 1) (b ^ p) c := by
  rw [tensor_eq_smul_mk, tensor_eq_smul_mk, map_smul, transition_mk]

variable (t : R)

/-- Transitions preserve the marked element. -/
@[simp]
theorem transition_parameter :
    transition R B p n (parameter R B p n t) = parameter R B p (n + 1) t := by
  rw [parameter_eq_algebraMap, parameter_eq_algebraMap, AlgHom.commutes]

/-- The parameter power divides the characteristic at every stage. -/
theorem parameter_pow_dvd_natCast :
    parameter R B p n t ^ p ∣ (p : Stage R B p n) := by
  rw [natCast_eq_zero_of_algebra (CharP.cast_eq_zero R p) (Stage R B p n)]
  exact dvd_zero _

end Transitions

section Quotients

variable (R B : Type*) [CommRing R] [CommSemiring B] [Algebra R B]
  (p : ℕ) [ExpChar R p] [PerfectRing R p] (n : ℕ) (t : R)

/-- The change of twist modulo the parameter on the source and its power on the target. -/
def quotientLift :
    Stage R B p (n + 1) ⧸ span {parameter R B p (n + 1) t} ≃+*
      Stage R B p n ⧸ span {parameter R B p n t ^ p} :=
  quotientEquiv _ _ (stageSuccEquiv R B p n) (by
    simp [Ideal.map_span])

/-- The quotient lift acts on representatives by the change of twist. -/
@[simp]
theorem quotientLift_mk (x : Stage R B p (n + 1)) :
    quotientLift R B p n t (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (stageSuccEquiv R B p n x) :=
  quotientEquiv_mk _ _ _ _ x

/-- The inverse quotient lift acts on representatives by the inverse change of twist. -/
@[simp]
theorem quotientLift_symm_mk (x : Stage R B p n) :
    (quotientLift R B p n t).symm (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ ((stageSuccEquiv R B p n).symm x) :=
  quotientEquiv_symm_mk _ _ _ _ x

end Quotients

section Composites

variable (R B : Type*) [CommRing R] [CommSemiring B] [Algebra R B]
  (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p] (n : ℕ) (t : R)

/-- It suffices to check Frobenius on tensors with scalar factor one. -/
private theorem eq_frobeniusModPow_of_tensor_one
    (f : Stage R B p n ⧸ span {parameter R B p n t} →+*
      Stage R B p n ⧸ span {parameter R B p n t ^ p})
    (hf : ∀ b : B, f (Ideal.Quotient.mk _ (tensor R B p n b 1)) =
      Ideal.Quotient.mk _ (tensor R B p n (b ^ p) 1)) :
    f = frobeniusModPow p (parameter_pow_dvd_natCast R B p n t) := by
  refine Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ ?_
  refine tensor_induction_on R B p n (motive := fun y ↦
    f (Ideal.Quotient.mk _ y) =
      frobeniusModPow p (parameter_pow_dvd_natCast R B p n t) (Ideal.Quotient.mk _ y)) x ?_
  intro b
  rw [hf, frobeniusModPow_mk, tensor_pow, one_pow]

/-- On stage `n + 1`, the quotient lift followed by the transition is the power map
`[x] ↦ [x ^ p]` from the quotient by `ϖ` to the quotient by `ϖ ^ p`. -/
theorem quotientMap_comp_quotientLift :
    (quotientMap (span {parameter R B p (n + 1) t ^ p}) (transition R B p n).toRingHom
      (I := span {parameter R B p n t ^ p}) (by simp)).comp (quotientLift R B p n t).toRingHom =
      frobeniusModPow p (parameter_pow_dvd_natCast R B p (n + 1) t) := by
  apply eq_frobeniusModPow_of_tensor_one
  intro b
  simp [quotientMap_mk]

/-- On stage `n`, the transition followed by the quotient lift is the power map
`[x] ↦ [x ^ p]` from the quotient by `ϖ` to the quotient by `ϖ ^ p`. -/
theorem quotientLift_comp_quotientMap :
    (quotientLift R B p n t).toRingHom.comp
      (quotientMap (span {parameter R B p (n + 1) t}) (transition R B p n).toRingHom
        (I := span {parameter R B p n t}) (by simp)) =
      frobeniusModPow p (parameter_pow_dvd_natCast R B p n t) := by
  apply eq_frobeniusModPow_of_tensor_one
  intro b
  simp [quotientMap_mk]

end Composites

end TauCeti.RelativeFrobeniusTower

