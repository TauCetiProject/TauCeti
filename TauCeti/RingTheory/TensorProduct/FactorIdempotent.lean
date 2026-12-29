/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.TotallySplit
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Finite
import TauCeti.Algebra.Algebra.Pi

/-!
# The idempotent of a scalar extension at a point

Let `A` be a commutative `K`-algebra and `φ : A →ₐ[K] L` a point of `A` in a commutative
`K`-algebra `L`. The point defines an evaluation `L ⊗[K] A → L`, `c ⊗ a ↦ c * φ a`. This file
studies the case where the evaluation is the projection onto a direct factor of `L ⊗[K] A`
(`AlgHom.IsBaseChangeFactor`): there is an element `p` of `L ⊗[K] A` with value `1` at `φ` on which
`1 ⊗ a` acts as `φ a`. Such an element is unique, and is an idempotent
(`AlgHom.factorIdempotent`).

There are two sources of such points.

* If `L` is a domain and `L ⊗[K] A` is a finite product of copies of `L`, every point is a direct
  factor, and the idempotent is the coordinate idempotent.
* If `A` is unramified over `K` and essentially of finite type, for instance a finite separable
  field extension of `K`, every point in every `L` is a direct factor, although `L ⊗[K] A` need not
  be a product of copies of `L`. For `K = ℚ` and `A = L = ℚ(∛2)`, the identity is such a point.

## Main definitions

* `AlgHom.IsBaseChangeFactor`: the evaluation of `L ⊗[K] A` at `φ` is the projection onto a direct
  factor.
* `AlgHom.factorIdempotent`: the idempotent of that factor.

## Main results

* `AlgHom.mul_factorIdempotent`: every `t` acts on the idempotent as its value at `φ`.
* `AlgHom.eq_factorIdempotent`: the uniqueness of the idempotent.
* `AlgHom.isBaseChangeFactor_of_formallyUnramified`, `AlgHom.isBaseChangeFactor_of_isSeparable`:
  every point of an unramified algebra essentially of finite type, in particular of a finite
  separable field extension, is a direct factor.
* `AlgHom.liftEquivRight_factorIdempotent_of_ne`: over a domain, the idempotent at `φ` has value `0`
  at every other point.
* `TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi_symm_single_one`: over a splitting domain the
  idempotent is the coordinate idempotent.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

namespace AlgHom

variable {K A L : Type*} [CommRing K] [CommRing A] [Algebra K A] [CommRing L] [Algebra K L]

/-- The evaluation `L ⊗[K] A → L`, `c ⊗ a ↦ c * φ a`, at a point `φ : A →ₐ[K] L` is the projection
onto a direct factor of `L ⊗[K] A`: some element with value `1` is multiplied by `φ a` under
`1 ⊗ a`. -/
class IsBaseChangeFactor (φ : A →ₐ[K] L) : Prop where
  /-- There is an element with value `1` at `φ` on which `1 ⊗ a` acts as `φ a`. -/
  exists_one_tmul_mul_eq : ∃ p : L ⊗[K] A,
    (∀ a, (1 : L) ⊗ₜ[K] a * p = φ a • p) ∧ liftEquivRight K L A L φ p = 1

variable (φ : A →ₐ[K] L)

private theorem mul_eq_liftEquivRight_smul {φ : A →ₐ[K] L} {p : L ⊗[K] A}
    (hp : ∀ a, (1 : L) ⊗ₜ[K] a * p = φ a • p) (t : L ⊗[K] A) :
    t * p = liftEquivRight K L A L φ t • p := by
  induction t with
  | add t u ht hu => rw [add_mul, ht, hu, map_add, add_smul]
  | tmul c a =>
    have hc : c ⊗ₜ[K] a = c • ((1 : L) ⊗ₜ[K] a) := by simp [TensorProduct.smul_tmul']
    rw [hc, smul_mul_assoc, hp, map_smul, smul_assoc]
    simp

section Idempotent

variable [φ.IsBaseChangeFactor]

/-- The idempotent of `L ⊗[K] A` whose factor is the evaluation at `φ`. -/
noncomputable def factorIdempotent : L ⊗[K] A :=
  (IsBaseChangeFactor.exists_one_tmul_mul_eq (φ := φ)).choose

/-- The idempotent at `φ` has value `1` at `φ`. -/
theorem liftEquivRight_factorIdempotent :
    liftEquivRight K L A L φ φ.factorIdempotent = 1 :=
  (IsBaseChangeFactor.exists_one_tmul_mul_eq (φ := φ)).choose_spec.2

/-- An element of `L ⊗[K] A` acts on the idempotent at `φ` as its value at `φ`. -/
theorem mul_factorIdempotent (t : L ⊗[K] A) :
    t * φ.factorIdempotent = liftEquivRight K L A L φ t • φ.factorIdempotent :=
  mul_eq_liftEquivRight_smul (IsBaseChangeFactor.exists_one_tmul_mul_eq (φ := φ)).choose_spec.1 t

/-- `1 ⊗ a` acts on the idempotent at `φ` as `φ a`. -/
theorem one_tmul_mul_factorIdempotent (a : A) :
    (1 : L) ⊗ₜ[K] a * φ.factorIdempotent = φ a • φ.factorIdempotent := by
  simp [mul_factorIdempotent]

/-- The element `φ.factorIdempotent` is idempotent. -/
theorem isIdempotentElem_factorIdempotent : IsIdempotentElem φ.factorIdempotent := by
  rw [IsIdempotentElem, mul_factorIdempotent, liftEquivRight_factorIdempotent, one_smul]

variable {φ} in
/-- The idempotent at `φ` is the only element with value `1` at `φ` on which every `1 ⊗ a` acts as
`φ a`. -/
theorem eq_factorIdempotent {p : L ⊗[K] A} (hp : ∀ a, (1 : L) ⊗ₜ[K] a * p = φ a • p)
    (hp' : liftEquivRight K L A L φ p = 1) : p = φ.factorIdempotent := by
  have h := mul_eq_liftEquivRight_smul hp φ.factorIdempotent
  rwa [mul_comm, mul_factorIdempotent, hp', liftEquivRight_factorIdempotent, one_smul, one_smul,
    eq_comm] at h

variable {φ} in
/-- Over a domain, the idempotent at `φ` has value `0` at every other point. -/
theorem liftEquivRight_factorIdempotent_of_ne [IsDomain L] {ψ : A →ₐ[K] L} (h : φ ≠ ψ) :
    liftEquivRight K L A L ψ φ.factorIdempotent = 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 h
  have h := congrArg (liftEquivRight K L A L ψ) (φ.one_tmul_mul_factorIdempotent a)
  rw [map_mul, map_smul, smul_eq_mul, liftEquivRight_apply, lift_tmul, map_one, one_mul,
    ← sub_eq_zero, ← sub_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 ha.symm)

end Idempotent

/-- **Every point of an unramified algebra is a direct factor.** If `A` is unramified over `K` and
essentially of finite type, for instance a finite separable field extension of `K`, then the
evaluation of `L ⊗[K] A` at a point in any `K`-algebra `L` is the projection onto a direct
factor. -/
instance isBaseChangeFactor_of_formallyUnramified [Algebra.FormallyUnramified K A]
    [Algebra.EssFiniteType K A] : φ.IsBaseChangeFactor := by
  -- The idempotent of the locus where `a ↦ 1 ⊗ a` and `a ↦ φ a ⊗ 1` agree.
  let f : A →ₐ[K] L ⊗[K] A := includeRight
  let g : A →ₐ[K] L ⊗[K] A := includeLeft.comp φ
  refine ⟨Algebra.FormallyUnramified.equalizerIdempotent f g, fun a ↦ ?_, ?_⟩
  · refine (Algebra.FormallyUnramified.apply_mul_equalizerIdempotent f g a).trans ?_
    simp [g, Algebra.smul_def]
  · let e := (liftEquivRight K L A L φ).restrictScalars K
    have h : e.comp f = e.comp g := by ext; simp [e, f, g]
    exact (Algebra.FormallyUnramified.map_equalizerIdempotent f g e).trans <| by
      rw [h, Algebra.FormallyUnramified.equalizerIdempotent_self]

/-- **Every embedding of a finite separable field extension is a direct factor.** -/
instance isBaseChangeFactor_of_isSeparable {F E L : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsSeparable F E] [Algebra.EssFiniteType F E] [CommRing L] [Algebra F L]
    (φ : E →ₐ[F] L) : φ.IsBaseChangeFactor :=
  have := Algebra.FormallyUnramified.of_isSeparable F E
  φ.isBaseChangeFactor_of_formallyUnramified

end AlgHom

namespace TauCeti.Algebra.IsFiniteSplit

variable {K A L : Type*} [CommRing K] [CommRing A] [Algebra K A] [CommRing L] [IsDomain L]
  [Algebra K L] [_root_.Algebra.IsFiniteSplit L (L ⊗[K] A)] (φ : A →ₐ[K] L)

/-- The `φ`-coordinate of the splitting is the evaluation at `φ`. -/
theorem tensorProductEquivPi_apply (t : L ⊗[K] A) :
    tensorProductEquivPi K L A t φ = liftEquivRight K L A L φ t := by
  induction t with
  | add t u ht hu => simp only [map_add, Pi.add_apply, ht, hu]
  | tmul c a => simp

private theorem one_tmul_mul_tensorProductEquivPi_symm_single_one [DecidableEq (A →ₐ[K] L)]
    (a : A) : (1 : L) ⊗ₜ[K] a * (tensorProductEquivPi K L A).symm (Pi.single φ 1) =
      φ a • (tensorProductEquivPi K L A).symm (Pi.single φ 1) := by
  rw [AlgEquiv.mul_symm_single_one, tensorProductEquivPi_tmul, one_mul, ← _root_.Algebra.smul_def]

/-- **Over a splitting domain every point is a direct factor.** -/
instance isBaseChangeFactor : φ.IsBaseChangeFactor := by
  classical
  exact ⟨_, one_tmul_mul_tensorProductEquivPi_symm_single_one φ, by
    rw [← tensorProductEquivPi_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same]⟩

/-- Over a splitting domain, the idempotent at `φ` is the coordinate idempotent at `φ`. -/
@[simp]
theorem tensorProductEquivPi_symm_single_one [DecidableEq (A →ₐ[K] L)] :
    (tensorProductEquivPi K L A).symm (Pi.single φ 1) = φ.factorIdempotent :=
  AlgHom.eq_factorIdempotent (one_tmul_mul_tensorProductEquivPi_symm_single_one φ) <| by
    rw [← tensorProductEquivPi_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same]

end TauCeti.Algebra.IsFiniteSplit
