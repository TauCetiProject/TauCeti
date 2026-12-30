/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Iterated
public import TauCeti.Algebra.Lie.Derivation.FirstOrder
public import TauCeti.RingTheory.Derivation.DualNumber
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.LinearCombination

/-!
# First-order automorphisms with a parameter in the algebra

Let `d` be an `R`-derivation of a commutative `R`-algebra `A` and let `s ∈ A` have square zero, with
`s * d s = 0`. Then `a ↦ a + s * d a` is an automorphism of the `R`-algebra `A`, the first-order
automorphism `1 + s d` (`Derivation.firstOrderAlgEquiv`). For two parameters `s` and `t` that are
killed by both `s d` and `t d'` the group commutator is `⁅1 + s d, 1 + t d'⁆ = 1 + s t ⁅d, d'⁆`
(`Derivation.commutatorElement_firstOrderAlgEquiv`).

For `A = B[ε]`, `s = ε` and a derivation of `B` extended coefficientwise this is the infinitesimal
automorphism `Derivation.toDualNumberAut`. The automorphism
`TauCeti.derivationLieAlgebra.firstOrderAlgEquiv` is the variant for an algebra that need not be
commutative and a parameter in the base ring. Here the parameter lies in the algebra, so that the
base ring stays `R` when infinitesimal parameters are adjoined to `A`. The two agree for a parameter
from the base ring (`Derivation.firstOrderAlgEquiv_algebraMap`).

## Main definitions

* `Derivation.firstOrderAlgEquiv s hs d hd`: the automorphism `1 + s d`.

## Main results

* `Derivation.firstOrderAlgEquiv_add`: `1 + s (d + d') = (1 + s d) (1 + s d')`.
* `Derivation.firstOrderAlgEquiv_algebraMap`: the comparison with
  `TauCeti.derivationLieAlgebra.firstOrderAlgEquiv` for a parameter from the base ring.
* `Derivation.firstOrderAlgEquiv_eps_mapCoeffsToDualNumber`: the comparison with the infinitesimal
  automorphisms of the dual numbers.
* `Derivation.firstOrderAlgEquiv_inl_eps_mul_eps_epsMulEpsAlgHom`: the version for the parameter
  `ε₁ ε₂` of `A[ε₁, ε₂]`.
* `Derivation.commutatorElement_firstOrderAlgEquiv`: the commutator of two first-order
  automorphisms.

## References

* R. Hartshorne, *Deformation Theory*, Chapter 1, for infinitesimal automorphisms as derivations.
-/

public section

open TauCeti TrivSqZeroExt DualNumber
open scoped commutatorElement

namespace Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **The first-order automorphism** `1 + s d`, `a ↦ a + s * d a`, of a derivation `d`, for `s` of
square zero with `s * d s = 0`. Its inverse is `1 - s d`. -/
def firstOrderAlgEquiv (s : A) (hs : s * s = 0) (d : Derivation R A A) (hd : s * d s = 0) :
    A ≃ₐ[R] A where
  toFun a := a + s * d a
  invFun a := a - s * d a
  left_inv a := by
    simp only [map_add, leibniz, smul_eq_mul]
    linear_combination (-d (d a)) * hs - d a * hd
  right_inv a := by
    simp only [map_sub, leibniz, smul_eq_mul]
    linear_combination (-d (d a)) * hs - d a * hd
  map_mul' a b := by
    simp only [leibniz, smul_eq_mul]
    linear_combination (-(d a * d b)) * hs
  map_add' a b := by simp only [map_add]; ring
  map_smul' r a := by simp

variable (s : A) (hs : s * s = 0)

@[simp]
theorem firstOrderAlgEquiv_apply (d : Derivation R A A) (hd : s * d s = 0) (a : A) :
    firstOrderAlgEquiv s hs d hd a = a + s * d a :=
  (rfl)

@[simp]
theorem firstOrderAlgEquiv_symm_apply (d : Derivation R A A) (hd : s * d s = 0) (a : A) :
    (firstOrderAlgEquiv s hs d hd).symm a = a - s * d a :=
  (rfl)

/-- The first-order automorphism of the zero derivation is the identity. -/
@[simp]
theorem firstOrderAlgEquiv_zero :
    firstOrderAlgEquiv s hs (0 : Derivation R A A) (by simp) = 1 := by
  ext a
  simp

/-- Sums of derivations go to composites: `1 + s (d + d') = (1 + s d) (1 + s d')`. -/
@[simp]
theorem firstOrderAlgEquiv_add (d d' : Derivation R A A) (hd : s * d s = 0) (hd' : s * d' s = 0) :
    firstOrderAlgEquiv s hs (d + d') (by rw [add_apply, mul_add, hd, hd', add_zero]) =
      firstOrderAlgEquiv s hs d hd * firstOrderAlgEquiv s hs d' hd' := by
  ext a
  simp only [firstOrderAlgEquiv_apply, AlgEquiv.mul_apply, add_apply, map_add, leibniz, smul_eq_mul]
  linear_combination (-d (d' a)) * hs - d' a * hd

/-- The first-order automorphism of `-d` is the inverse of that of `d`. -/
@[simp]
theorem firstOrderAlgEquiv_neg (d : Derivation R A A) (hd : s * d s = 0) :
    firstOrderAlgEquiv s hs (-d) (by rw [neg_apply, mul_neg, hd, neg_zero]) =
      (firstOrderAlgEquiv s hs d hd)⁻¹ := by
  ext a
  simp [AlgEquiv.aut_inv, sub_eq_add_neg]

/-- **First-order automorphisms and algebra maps.** An algebra map `f` with `f s = t` intertwines
`1 + s d` and `1 + t d'` if it intertwines `d` and `d'`. -/
theorem map_firstOrderAlgEquiv_apply {B : Type*} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (d : Derivation R A A) (hd : s * d s = 0) (t : B) (ht : t * t = 0) (d' : Derivation R B B)
    (hd' : t * d' t = 0) (hst : f s = t) (h : ∀ a, f (d a) = d' (f a)) (a : A) :
    f (firstOrderAlgEquiv s hs d hd a) = firstOrderAlgEquiv t ht d' hd' (f a) := by
  simp [hst, h]

/-- For a parameter `e` from the base ring, the first-order automorphism is that of `d` as an
element of the derivation Lie algebra of `A`. -/
theorem firstOrderAlgEquiv_algebraMap (e : R) (he : e * e = 0) (d : Derivation R A A) :
    firstOrderAlgEquiv (algebraMap R A e) (by rw [← map_mul, he, map_zero]) d (by simp) =
      derivationLieAlgebra.firstOrderAlgEquiv e he (derivationEquivDerivationLieAlgebra d) := by
  ext a
  simp [Algebra.smul_def]

/-- For the parameter `ε` of the dual numbers and a derivation of `A` extended coefficientwise, the
first-order automorphism is the infinitesimal automorphism `a + b ε ↦ a + (b + d a) ε`. -/
theorem firstOrderAlgEquiv_eps_mapCoeffsToDualNumber (d : Derivation R A A) :
    firstOrderAlgEquiv (ε : A[ε]) eps_mul_eps d.mapCoeffsToDualNumber (by simp) =
      d.toDualNumberAut := by
  ext z <;> simp

/-- For the parameter `ε₁ ε₂` of `A[ε₁, ε₂]` and a derivation of `A` extended coefficientwise, the
first-order automorphism restricts along `ε ↦ ε₁ ε₂` to the infinitesimal automorphism of `A[ε]`. -/
theorem firstOrderAlgEquiv_inl_eps_mul_eps_epsMulEpsAlgHom (d : Derivation R A A) (z : A[ε]) :
    firstOrderAlgEquiv (inl ε * ε : A[ε][ε]) (by rw [mul_mul_mul_comm, eps_mul_eps, mul_zero])
        d.mapCoeffsToDualNumber.mapCoeffsToDualNumber (by simp) (epsMulEpsAlgHom R A z) =
      epsMulEpsAlgHom R A (d.toDualNumberAut z) := by
  rw [← firstOrderAlgEquiv_eps_mapCoeffsToDualNumber]
  exact (map_firstOrderAlgEquiv_apply _ _ (epsMulEpsAlgHom R A) _ _ _ _ _ _
    (epsMulEpsAlgHom_eps R A) (fun a ↦ by ext <;> simp [epsMulEpsAlgHom_apply]) z).symm

/-- A first-order automorphism `1 + s d` commutes with a derivation `D` that kills `s` exactly when
`s` kills the values of `⁅d, D⁆`. -/
theorem firstOrderAlgEquiv_comm_iff {D : Derivation R A A} (hD : D s = 0) (d : Derivation R A A)
    (hd : s * d s = 0) :
    (∀ a, firstOrderAlgEquiv s hs d hd (D a) = D (firstOrderAlgEquiv s hs d hd a)) ↔
      ∀ a, s * ⁅d, D⁆ a = 0 := by
  refine forall_congr' fun a ↦ ?_
  simp only [firstOrderAlgEquiv_apply, map_add, leibniz, hD, smul_eq_mul, mul_zero, add_zero,
    add_right_inj, commutator_apply, mul_sub, sub_eq_zero]

section Commutator

/-- If `s d` and `t d'` kill `u`, `s d` kills `t` and `t d'` kills `s`, then `s t ⁅d, d'⁆`
kills `u`. -/
theorem mul_mul_commutator_apply_eq_zero {s t u : A} {d d' : Derivation R A A}
    (hdt : s * d t = 0) (hds' : t * d' s = 0) (hdu : s * d u = 0) (hdu' : t * d' u = 0) :
    s * t * ⁅d, d'⁆ u = 0 := by
  have h := congrArg d hdu'
  have h' := congrArg d' hdu
  simp only [leibniz, smul_eq_mul, map_zero] at h h'
  rw [commutator_apply]
  linear_combination s * h - t * h' - d' u * hdt + d u * hds'

variable {s} {t : A} (ht : t * t = 0) {d d' : Derivation R A A}
  (hds : s * d s = 0) (hdt : s * d t = 0) (hds' : t * d' s = 0) (hdt' : t * d' t = 0)
include hds hdt hds' hdt'

/-- If `s d` and `t d'` kill `s` and `t`, then `s t ⁅d, d'⁆` kills `s t`. -/
theorem mul_mul_commutator_apply_mul_eq_zero : s * t * ⁅d, d'⁆ (s * t) = 0 := by
  apply mul_mul_commutator_apply_eq_zero hdt hds' <;> rw [leibniz, smul_eq_mul, smul_eq_mul]
  · linear_combination s * hdt + t * hds
  · linear_combination s * hdt' + t * hds'

/-- **The commutator of two first-order automorphisms**: if the derivations `s d` and `t d'` kill
the square-zero parameters `s` and `t`, then `⁅1 + s d, 1 + t d'⁆ = 1 + s t ⁅d, d'⁆`. -/
theorem commutatorElement_firstOrderAlgEquiv :
    ⁅firstOrderAlgEquiv s hs d hds, firstOrderAlgEquiv t ht d' hdt'⁆ =
      firstOrderAlgEquiv (s * t) (by rw [mul_mul_mul_comm, hs, zero_mul]) ⁅d, d'⁆
        (mul_mul_commutator_apply_mul_eq_zero hds hdt hds' hdt') := by
  have hs' := mul_mul_commutator_apply_eq_zero hdt hds' hds hds'
  have ht' := mul_mul_commutator_apply_eq_zero hdt hds' hdt hdt'
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  ext a
  have h : a + s * d a + t * d' (a + s * d a) = a + s * d a + t * d' a + s * t * d' (d a) := by
    simp only [map_add, leibniz, smul_eq_mul]
    linear_combination d a * hds'
  have hc : ⁅d, d'⁆ a = d (d' a) - d' (d a) := commutator_apply a
  simp only [firstOrderAlgEquiv_apply, AlgEquiv.mul_apply, h]
  simp only [map_add, leibniz, smul_eq_mul]
  -- `hc` matches the terms in `s * t`. The other coefficients cancel the terms in which a
  -- derivation is applied to `s` or `t`, by `hdt`, `hs'` and `ht'`, and those with `s * s` or
  -- `t * t`.
  linear_combination d' a * hdt - (d a + t * d' (d a)) * hs' -
    (d' a + s * d' (d a)) * ht' - (t * ⁅d, d'⁆ (d a) + t * t * ⁅d, d'⁆ (d' (d a))) * hs -
    s * ⁅d, d'⁆ (d' a) * ht - s * t * hc

end Commutator

end Derivation
