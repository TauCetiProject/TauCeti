/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
public import TauCeti.RingTheory.TotallySplit
public import TauCeti.RingTheory.Unramified.Section.Representable
import Mathlib.RingTheory.Unramified.Field
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.Eigenspace.TensorProduct.JointEigenspace
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# The idempotent of a scalar extension at a point

Let `A` be a commutative `K`-algebra and `φ : A →ₐ[K] L` a point of `A` in a commutative
`K`-algebra `L`. The point defines an evaluation `L ⊗[K] A → L`, `c ⊗ a ↦ c * φ a`. This file
studies the case where the evaluation is the projection onto a direct factor of `L ⊗[K] A`
(`AlgHom.IsBaseChangeFactor`): there is an element `p` of `L ⊗[K] A` with value `1` at `φ` on which
`1 ⊗ a` acts as `φ a`. Such an element is unique, and is an idempotent
(`AlgHom.factorIdempotent`).

Every point of `A` in `L` is a direct factor if `L ⊗[K] A` is unramified over `L` and essentially of
finite type. There are two main cases.

* `L ⊗[K] A` is a finite product of copies of `L`. If moreover the prime spectrum of `L` is
  preconnected, for instance if `L` is a domain, the idempotent is the coordinate idempotent.
* `A` is unramified over `K` and essentially of finite type, for instance a finite separable
  field extension of `K`, this applies to every `L`, although `L ⊗[K] A` need not be a product of
  copies of `L`. For `K = ℚ` and `A = L = ℚ(∛2)`, the identity is such a point.

`AlgHom.graphIdempotent` is the corresponding idempotent of `A ⊗[K] L`, for `A` unramified over `K`
and essentially of finite type. Here `A` need not be unramified over `K`, and `K` and `A` need not
be rings. The existence of the idempotent when `L ⊗[K] A` is unramified over `L` is deduced from
`AlgHom.graphIdempotent` over the base `L`.

## Main definitions

* `AlgHom.IsBaseChangeFactor`: the evaluation of `L ⊗[K] A` at `φ` is the projection onto a direct
  factor.
* `AlgHom.factorIdempotent`: the idempotent of that factor.

## Main results

* `AlgHom.mul_factorIdempotent`: every `t` acts on the idempotent as its value at `φ`.
* `AlgHom.eq_factorIdempotent`: the uniqueness of the idempotent.
* `AlgHom.isBaseChangeFactor_of_formallyUnramified_tensorProduct`: every point is a direct factor if
  `L ⊗[K] A` is unramified over `L` and essentially of finite type.
* `AlgHom.isBaseChangeFactor_of_isFiniteSplit`: every point is a direct factor if `L ⊗[K] A` is a
  finite product of copies of `L`.
* `AlgHom.isBaseChangeFactor_of_formallyUnramified`, `AlgHom.isBaseChangeFactor_of_isSeparable`:
  every point of an unramified algebra essentially of finite type, in particular of a finite
  separable field extension, is a direct factor.
* `AlgHom.comm_graphIdempotent`, `AlgHom.comm_symm_factorIdempotent`: for such an algebra, the
  idempotent is the idempotent `AlgHom.graphIdempotent` of the graph of the point, with the tensor
  factors swapped.
* `AlgHom.liftEquivRight_factorIdempotent_of_ne`: if the prime spectrum of `L` is preconnected, the
  idempotent at `φ` has value `0` at every other point.
* `AlgHom.factorIdempotent_smul_eq_zero_iff`: for the structure map `A → L` and an `A`-module `M`,
  the idempotent kills exactly the kernel of the canonical map `L ⊗[K] M → L ⊗[A] M`.
* `AlgHom.tensorProductEquivPi_symm_single_one`: over a splitting ring with preconnected prime
  spectrum, the idempotent is the coordinate idempotent.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

namespace AlgHom

section Semiring

variable {K A L : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] [CommRing L] [Algebra K L]

/-- The evaluation `L ⊗[K] A → L`, `c ⊗ a ↦ c * φ a`, at a point `φ : A →ₐ[K] L` is the projection
onto a direct factor of `L ⊗[K] A`: some element with value `1` is multiplied by `φ a` under
`1 ⊗ a`. -/
class IsBaseChangeFactor (φ : A →ₐ[K] L) : Prop where
  /-- There is an element with value `1` at `φ` on which `1 ⊗ a` acts as `φ a`. -/
  exists_one_tmul_mul_eq : ∃ p : L ⊗[K] A,
    (∀ a, (1 : L) ⊗ₜ[K] a * p = φ a • p) ∧ liftEquivRight K L A L φ p = 1

variable (φ : A →ₐ[K] L)

section Idempotent

variable [φ.IsBaseChangeFactor]

/-- The idempotent of `L ⊗[K] A` whose factor is the evaluation at `φ`. -/
noncomputable def factorIdempotent : L ⊗[K] A :=
  (IsBaseChangeFactor.exists_one_tmul_mul_eq (φ := φ)).choose

-- Run before `liftEquivRight` is unfolded to `Algebra.TensorProduct.lift`.
/-- The idempotent at `φ` has value `1` at `φ`. -/
@[simp↓]
theorem liftEquivRight_factorIdempotent :
    liftEquivRight K L A L φ φ.factorIdempotent = 1 :=
  (IsBaseChangeFactor.exists_one_tmul_mul_eq (φ := φ)).choose_spec.2

/-- An element of `L ⊗[K] A` acts on the idempotent at `φ` as its value at `φ`. -/
theorem mul_factorIdempotent (t : L ⊗[K] A) :
    t * φ.factorIdempotent = liftEquivRight K L A L φ t • φ.factorIdempotent :=
  (mem_jointEigenspace _).1 ((mem_jointEigenspace_liftEquivRight_iff φ).2
    (IsBaseChangeFactor.exists_one_tmul_mul_eq (φ := φ)).choose_spec.1) t

/-- `1 ⊗ a` acts on the idempotent at `φ` as `φ a`. -/
@[simp]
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
  -- Both elements act on each other as their value `1` at `φ`.
  have h : φ.factorIdempotent * p = p := by
    simpa using (mem_jointEigenspace _).1
      ((mem_jointEigenspace_liftEquivRight_iff φ).2 hp) φ.factorIdempotent
  calc p = p * φ.factorIdempotent := by rw [mul_comm, h]
    _ = φ.factorIdempotent := by rw [mul_factorIdempotent, hp', one_smul]

variable {φ} in
-- Run before `liftEquivRight` is unfolded to `Algebra.TensorProduct.lift`.
/-- If the prime spectrum of `L` is preconnected, for instance if `L` is a domain, the idempotent at
`φ` has value `0` at every other point. -/
@[simp↓]
theorem liftEquivRight_factorIdempotent_of_ne [PreconnectedSpace (PrimeSpectrum L)]
    {ψ : A →ₐ[K] L} (h : φ ≠ ψ) : liftEquivRight K L A L ψ φ.factorIdempotent = 0 := by
  -- The value is an idempotent of `L`. If it is `1`, then `ψ a = φ a` for all `a`.
  refine (φ.isIdempotentElem_factorIdempotent.map
    (liftEquivRight K L A L ψ)).eq_zero_or_eq_one_of_preconnectedSpace.resolve_right fun h₁ ↦
      h (AlgHom.ext fun a ↦ ?_)
  have ha := congrArg (liftEquivRight K L A L ψ) (φ.one_tmul_mul_factorIdempotent a)
  rw [map_mul, map_smul, h₁] at ha
  simpa using ha.symm

end Idempotent

/-- **Every point is a direct factor if the scalar extension is unramified.** If `L ⊗[K] A` is
unramified over `L` and essentially of finite type, then its evaluation at a point `φ` of `A` in `L`
is the projection onto a direct factor. Nothing is assumed of `A` over `K`, or of the prime spectrum
of `L`. -/
theorem isBaseChangeFactor_of_formallyUnramified_tensorProduct
    [Algebra.FormallyUnramified L (L ⊗[K] A)] [Algebra.EssFiniteType L (L ⊗[K] A)] :
    φ.IsBaseChangeFactor := by
  -- The graph idempotent of the evaluation `e`, read in `L ⊗[K] A` through `(L ⊗[K] A) ⊗[L] L`.
  let e : L ⊗[K] A →ₐ[L] L := liftEquivRight K L A L φ
  let r : (L ⊗[K] A) ⊗[L] L ≃ₐ[L] L ⊗[K] A := Algebra.TensorProduct.rid L L (L ⊗[K] A)
  have h : e.comp r.toAlgHom = productMap e (AlgHom.id L L) := by ext; simp [r]
  refine ⟨r e.graphIdempotent, fun a ↦ ?_, ?_⟩
  · simpa [r, e, Algebra.smul_def] using congrArg r (e.tmul_one_mul_graphIdempotent (1 ⊗ₜ a))
  · refine (DFunLike.congr_fun h e.graphIdempotent).trans ?_
    rw [productMap_graphIdempotent, AlgHom.id_comp,
      Algebra.FormallyUnramified.equalizerIdempotent_self]

/-- **Over a splitting ring every point is a direct factor.** The prime spectrum of `L` need not be
preconnected. -/
instance isBaseChangeFactor_of_isFiniteSplit [Algebra.IsFiniteSplit L (L ⊗[K] A)] :
    φ.IsBaseChangeFactor :=
  φ.isBaseChangeFactor_of_formallyUnramified_tensorProduct

section Module

attribute [local instance low] TauCeti.CentralBaseChange.module

variable {M : Type*} [AddCommMonoid M] [Module K M] [Module A M] [IsScalarTower K A M] [Algebra A L]
  [IsScalarTower K A L] [(IsScalarTower.toAlgHom K A L).IsBaseChangeFactor]

/-- **The idempotent at the structure map kills the kernel of the canonical map.** Let `L` be an
`A`-algebra whose structure map is a direct factor of `L ⊗[K] A`, and let `L ⊗[K] A` act on
`L ⊗[K] M` by `TauCeti.CentralBaseChange.module`. The idempotent of the factor kills a vector of
`L ⊗[K] M` if and only if the image of the vector in `L ⊗[A] M` is zero. -/
theorem factorIdempotent_smul_eq_zero_iff {x : L ⊗[K] M} :
    (IsScalarTower.toAlgHom K A L).factorIdempotent • x = 0 ↔
      TensorProduct.mapOfCompatibleSMul A K L L M x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using (TensorProduct.mapOfCompatibleSMul_smul
      (IsScalarTower.toAlgHom K A L).factorIdempotent x).symm
  -- The idempotent is balanced over `A`, so its action factors through `L ⊗[A] M`.
  let p := (IsScalarTower.toAlgHom K A L).factorIdempotent
  let f : M →ₗ[A] L ⊗[K] M :=
    { toFun m := p • ((1 : L) ⊗ₜ[K] m)
      map_add' m n := by rw [TensorProduct.tmul_add, smul_add]
      map_smul' a m := by
        calc p • ((1 : L) ⊗ₜ[K] (a • m))
          _ = ((1 : L) ⊗ₜ[K] a * p) • ((1 : L) ⊗ₜ[K] m) := by simp [mul_comm _ p, mul_smul]
          _ = a • p • ((1 : L) ⊗ₜ[K] m) := by
            rw [one_tmul_mul_factorIdempotent, smul_assoc, IsScalarTower.toAlgHom_apply,
              algebraMap_smul] }
  have hf : f.liftBaseChange L ∘ₗ TensorProduct.mapOfCompatibleSMul A K L L M =
      TauCeti.CentralBaseChange.lsmul K L A M p := by
    ext m
    simp [f, TauCeti.CentralBaseChange.smul_def]
  rw [TauCeti.CentralBaseChange.smul_def, ← hf, LinearMap.comp_apply, h, map_zero]

end Module

section Split

open TauCeti.Algebra.IsFiniteSplit

variable [Algebra.IsFiniteSplit L (L ⊗[K] A)] [PreconnectedSpace (PrimeSpectrum L)]

/-- Over a splitting ring with preconnected prime spectrum, the idempotent at `φ` is the coordinate
idempotent at `φ`. -/
@[simp]
theorem tensorProductEquivPi_symm_single_one [DecidableEq (A →ₐ[K] L)] :
    (tensorProductEquivPi K L A).symm (Pi.single φ 1) = φ.factorIdempotent :=
  eq_factorIdempotent
    (fun a ↦ by
      rw [AlgEquiv.mul_symm_single_one, tensorProductEquivPi_tmul, one_mul, ← Algebra.smul_def])
    (by rw [← TensorProduct.tensorProductEquivPi_apply, AlgEquiv.apply_symm_apply,
      Pi.single_eq_same])

/-- Over a splitting ring with preconnected prime spectrum, the coordinates of the idempotent at `φ`
are `1` at `φ` and `0` at every other point. -/
@[simp]
theorem tensorProductEquivPi_factorIdempotent [DecidableEq (A →ₐ[K] L)] :
    tensorProductEquivPi K L A φ.factorIdempotent = Pi.single φ 1 := by
  rw [← tensorProductEquivPi_symm_single_one, AlgEquiv.apply_symm_apply]

end Split

end Semiring

/-- **Every point of an unramified algebra is a direct factor.** If `A` is unramified over `K` and
essentially of finite type, for instance a finite separable field extension of `K`, then the
evaluation of `L ⊗[K] A` at a point in any `K`-algebra `L` is the projection onto a direct
factor. -/
instance isBaseChangeFactor_of_formallyUnramified {K A L : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [CommRing L] [Algebra K L] (φ : A →ₐ[K] L) [Algebra.FormallyUnramified K A]
    [Algebra.EssFiniteType K A] : φ.IsBaseChangeFactor :=
  φ.isBaseChangeFactor_of_formallyUnramified_tensorProduct

/-- For `A` unramified over `K` and essentially of finite type, the idempotent at `φ` is the
idempotent `AlgHom.graphIdempotent` of the graph of `φ`, with the tensor factors swapped. -/
@[simp]
theorem comm_graphIdempotent {K A L : Type*} [CommRing K] [CommRing A] [Algebra K A] [CommRing L]
    [Algebra K L] (φ : A →ₐ[K] L) [Algebra.FormallyUnramified K A] [Algebra.EssFiniteType K A] :
    Algebra.TensorProduct.comm K A L φ.graphIdempotent = φ.factorIdempotent := by
  have h : ((liftEquivRight K L A L φ).restrictScalars K).comp
      (Algebra.TensorProduct.comm K A L).toAlgHom = productMap φ (AlgHom.id K L) := by
    ext <;> simp
  refine eq_factorIdempotent (fun a ↦ ?_) ?_
  · simpa [Algebra.smul_def] using
      congrArg (Algebra.TensorProduct.comm K A L) (φ.tmul_one_mul_graphIdempotent a)
  · refine (DFunLike.congr_fun h φ.graphIdempotent).trans ?_
    rw [productMap_graphIdempotent, AlgHom.id_comp,
      Algebra.FormallyUnramified.equalizerIdempotent_self]

/-- The inverse swap of the tensor factors sends the idempotent at `φ` to the idempotent
`AlgHom.graphIdempotent` of the graph of `φ`, for `A` unramified over `K` and essentially of finite
type. -/
@[simp]
theorem comm_symm_factorIdempotent {K A L : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing L] [Algebra K L] (φ : A →ₐ[K] L) [Algebra.FormallyUnramified K A]
    [Algebra.EssFiniteType K A] :
    (Algebra.TensorProduct.comm K A L).symm φ.factorIdempotent = φ.graphIdempotent := by
  rw [← comm_graphIdempotent, AlgEquiv.symm_apply_apply]

/-- **Every embedding of a finite separable field extension is a direct factor.** -/
instance isBaseChangeFactor_of_isSeparable {F E L : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsSeparable F E] [Algebra.EssFiniteType F E] [CommRing L] [Algebra F L]
    (φ : E →ₐ[F] L) : φ.IsBaseChangeFactor :=
  have := Algebra.FormallyUnramified.of_isSeparable F E
  φ.isBaseChangeFactor_of_formallyUnramified

end AlgHom
