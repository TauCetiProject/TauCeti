/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.DeltaRing.Log.Free.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.ZMod
import TauCeti.RingTheory.Flat.Glueing
import TauCeti.RingTheory.MvPolynomial.Expand
import TauCeti.RingTheory.MvPolynomial.Flat
import TauCeti.RingTheory.MvPolynomial.Triangular
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The Frobenius of a free `δ_log`-ring is faithfully flat

Let `A` be a `δ`-ring whose Frobenius is faithfully flat, for instance a perfect `δ`-ring such as
`ℤ` or `ℤ_(p)`, whose Frobenius is the identity. Then the Frobenius of the free `δ_log`-`A`-algebra
`A[x_s, y_{s,n}]` on a type `S`,

`φ x_s = x_s ^ p * (1 + p * y_{s,0})`, `φ y_{s,n} = y_{s,n} ^ p + p * y_{s,n+1}`,

is faithfully flat (`TauCeti.FreeDeltaLogAlgebra.faithfullyFlat_frobenius`).

Applying `φ_A` to the coefficients is faithfully flat, so it suffices to treat the `A`-linear
substitution given by the same formulas on the variables, and by base change this reduces to
`A = ℤ`. Over `ℤ` we glue along `p`. Modulo `p` the substitution is `x ↦ x ^ p` on all variables.
When `p` is invertible, it is the substitution `x_s ↦ x_s ^ p * y_{s,0}`, `y_{s,n} ↦ y_{s,n+1}`
followed by the triangular automorphism `x_s ↦ x_s`, `y_{s,0} ↦ 1 + p * y_{s,0}`,
`y_{s,n+1} ↦ y_{s,n} ^ p + p * y_{s,n+1}`. Substituting for one variable at a time, as for the free
`δ`-ring, does not work: `x ↦ x ^ p * (1 + p * y)` alone is not flat at the prime
`(x, 1 + p * y)`.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037v3, §2, Lemma 2.11.
-/

public section

open MvPolynomial

namespace TauCeti

open DeltaRing

section Substitution

variable (p : ℕ) (S R : Type*) [CommRing R]

/-- The `R`-algebra endomorphism of `R[x_s, y_{s,n}]` given on the variables by the formulas for the
Frobenius of the free `δ_log`-algebra. -/
private noncomputable def frobeniusSubst :
    MvPolynomial (S ⊕ S × ℕ) R →ₐ[R] MvPolynomial (S ⊕ S × ℕ) R :=
  aeval (Sum.elim (fun s ↦ X (.inl s) ^ p * (1 + C (p : R) * X (.inr (s, 0))))
    fun u ↦ X (.inr u) ^ p + C (p : R) * X (.inr (u.1, u.2 + 1)))

/-- The family `x_s`, `1 + p * y_{s,0}`, `y_{s,n} ^ p + p * y_{s,n+1}` of polynomials, triangular
when `p` is invertible. -/
private noncomputable def triangularFamily : S ⊕ S × ℕ → MvPolynomial (S ⊕ S × ℕ) R
  | .inl s => X (.inl s)
  | .inr (s, 0) => C (p : R) * X (.inr (s, 0)) + 1
  | .inr (s, n + 1) => C (p : R) * X (.inr (s, n + 1)) + X (.inr (s, n)) ^ p

variable {p R} in
/-- `triangularFamily` is triangular for the order by the index `n` of `y_{s,n}`. -/
private theorem isTriangular_triangularFamily (hp : IsUnit (p : R)) :
    IsTriangular (InvImage (· < ·) (Sum.elim (fun _ ↦ 0) Prod.snd)) (triangularFamily p S R) := by
  refine isTriangular_def.mpr ?_
  rintro (s | ⟨s, _ | n⟩)
  · exact ⟨1, 0, by simp, by simp [triangularFamily]⟩
  · exact ⟨hp.unit, 1, by simp, by simp [triangularFamily]⟩
  · refine ⟨hp.unit, X (.inr (s, n)) ^ p, fun j hj ↦ ?_, by simp [triangularFamily]⟩
    cases subsingleton_or_nontrivial R
    · simp [Subsingleton.elim (X (.inr (s, n)) ^ p) (0 : MvPolynomial (S ⊕ S × ℕ) R)] at hj
    · have := vars_pow _ _ hj
      rw [vars_X, Finset.mem_singleton] at this
      simp [this, InvImage]

/-- The bijection `(S ⊕ S) ⊕ S × ℕ ≃ S ⊕ S × ℕ` that inserts the second copy of `S` as `S × {0}`. -/
private def shiftEquiv : (S ⊕ S) ⊕ S × ℕ ≃ S ⊕ S × ℕ where
  toFun
    | .inl (.inl s) => .inl s
    | .inl (.inr s) => .inr (s, 0)
    | .inr (s, n) => .inr (s, n + 1)
  invFun
    | .inl s => .inl (.inl s)
    | .inr (s, 0) => .inl (.inr s)
    | .inr (s, n + 1) => .inr (s, n)
  left_inv := by rintro ((s | s) | ⟨s, n⟩) <;> rfl
  right_inv := by rintro (s | ⟨s, _ | n⟩) <;> rfl

/-- The substitution `x_s ↦ x_s ^ p * y_{s,0}`, `y_{s,n} ↦ y_{s,n+1}` is faithfully flat. -/
private theorem faithfullyFlat_shift :
    (aeval (Sum.elim (fun s ↦ X (.inl s) ^ p * X (.inr (s, 0))) fun u ↦ X (.inr (u.1, u.2 + 1))) :
      MvPolynomial (S ⊕ S × ℕ) R →ₐ[R] MvPolynomial (S ⊕ S × ℕ) R).toRingHom.FaithfullyFlat := by
  -- With the `y_{s,n}` as coefficients, it is the substitution of `x_s ^ p * y_s` for `x_s`, up to
  -- renumbering the variables.
  let e := sumAlgEquiv R S (S × ℕ)
  let ψ := (sumAlgEquiv R (S ⊕ S) (S × ℕ)).symm.trans (renameEquiv R (shiftEquiv S))
  let θ : MvPolynomial S (MvPolynomial (S × ℕ) R) →ₐ[MvPolynomial (S × ℕ) R]
      MvPolynomial (S ⊕ S) (MvPolynomial (S × ℕ) R) := aeval fun i ↦ X (.inl i) ^ p * X (.inr i)
  have h : aeval (Sum.elim (fun s ↦ X (.inl s) ^ p * X (.inr (s, 0)))
      fun u ↦ X (.inr (u.1, u.2 + 1))) =
        ψ.toAlgHom.comp ((θ.restrictScalars R).comp e.toAlgHom) :=
    MvPolynomial.algHom_ext <| by rintro (s | u) <;> simp [ψ, e, θ, shiftEquiv]
  rw [h]
  exact (RingHom.FaithfullyFlat.comp (.of_bijective e.bijective)
    (faithfullyFlat_aeval_X_inl_pow_mul_X_inr _ S p)).comp (.of_bijective ψ.bijective)

variable {p R} in
/-- `frobeniusSubst` is faithfully flat when `p` is invertible. -/
private theorem faithfullyFlat_frobeniusSubst_of_isUnit (hp : IsUnit (p : R)) :
    (frobeniusSubst p S R).toRingHom.FaithfullyFlat := by
  let e := (isTriangular_triangularFamily S hp).algEquiv (InvImage.wf _ wellFounded_lt)
  have h : frobeniusSubst p S R = e.toAlgHom.comp (aeval
      (Sum.elim (fun s ↦ X (.inl s) ^ p * X (.inr (s, 0))) fun u ↦ X (.inr (u.1, u.2 + 1)))) :=
    MvPolynomial.algHom_ext <| by
      rintro (s | ⟨s, n⟩) <;> simp [frobeniusSubst, e, triangularFamily, add_comm]
  rw [h]
  exact (faithfullyFlat_shift p S R).comp (.of_bijective e.bijective)

/-- `frobeniusSubst` commutes with a change of coefficients. -/
private theorem map_comp_frobeniusSubst {R' : Type*} [CommRing R'] (f : R →+* R') :
    (MvPolynomial.map f).comp (frobeniusSubst p S R).toRingHom =
      (frobeniusSubst p S R').toRingHom.comp (MvPolynomial.map f) := by
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) ?_
  rintro (s | u) <;> simp [frobeniusSubst]

variable [Fact p.Prime]

attribute [local instance] algebraMvPolynomial in
/-- `frobeniusSubst` is faithfully flat over `ℤ`, by glueing along `p`. -/
private theorem faithfullyFlat_frobeniusSubst_int :
    (frobeniusSubst p S ℤ).toRingHom.FaithfullyFlat := by
  let Q := Localization.Away (p : ℤ)
  have hreg : IsSMulRegular (MvPolynomial (S ⊕ S × ℕ) ℤ) (p : MvPolynomial (S ⊕ S × ℕ) ℤ) :=
    .of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hp : (frobeniusSubst p S ℤ).toRingHom p = p := map_natCast _ p
  have hloc : IsLocalization.Away (p : MvPolynomial (S ⊕ S × ℕ) ℤ)
      (MvPolynomial (S ⊕ S × ℕ) Q) := by
    have := MvPolynomial.isLocalization (σ := S ⊕ S × ℕ) (.powers (p : ℤ)) Q
    rwa [Submonoid.map_powers, map_natCast] at this
  have hker : RingHom.ker (MvPolynomial.map (σ := S ⊕ S × ℕ) (Int.castRingHom (ZMod p))) =
      Ideal.span {(p : MvPolynomial (S ⊕ S × ℕ) ℤ)} := by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
      map_natCast]
  have hsurj := MvPolynomial.map_surjective (σ := S ⊕ S × ℕ) (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective
  have hQ : IsUnit (p : Q) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Q) (p : ℤ)
  -- Modulo `p`, `frobeniusSubst` is the `p`-th power map on the variables.
  have hmod : (frobeniusSubst p S (ZMod p)).toRingHom.FaithfullyFlat := by
    convert TauCeti.MvPolynomial.faithfullyFlat_expand (σ := S ⊕ S × ℕ) (R := ZMod p)
      (Fact.out : p.Prime).pos
    refine MvPolynomial.algHom_ext ?_
    rintro (s | u) <;> simp [frobeniusSubst]
  have hloc' : IsLocalization.Away ((frobeniusSubst p S ℤ).toRingHom p)
      (MvPolynomial (S ⊕ S × ℕ) Q) := by rwa [hp]
  exact .of_isLocalizationAway_of_ker_eq_span hreg (by rwa [hp])
    (Sₓ := MvPolynomial (S ⊕ S × ℕ) Q) (faithfullyFlat_frobeniusSubst_of_isUnit S hQ)
    (map_comp_frobeniusSubst p S ℤ (algebraMap ℤ Q)).symm
    hsurj hker hsurj (by rw [hp, hker]) hmod (map_comp_frobeniusSubst p S ℤ _).symm

/-- `frobeniusSubst` is faithfully flat over every ring, by base change from `ℤ`. -/
private theorem faithfullyFlat_frobeniusSubst :
    (frobeniusSubst p S R).toRingHom.FaithfullyFlat := by
  let e := algebraTensorAlgEquiv (σ := S ⊕ S × ℕ) ℤ R
  have h : frobeniusSubst p S R = e.toAlgHom.comp
      ((Algebra.TensorProduct.lTensor (S := R) R (frobeniusSubst p S ℤ)).comp e.symm.toAlgHom) :=
    MvPolynomial.algHom_ext <| by rintro (s | u) <;> simp [frobeniusSubst, e]
  rw [h]
  exact (RingHom.FaithfullyFlat.comp (.of_bijective e.symm.bijective)
    (.lTensor (S := R) R (faithfullyFlat_frobeniusSubst_int p S))).comp (.of_bijective e.bijective)

end Substitution

namespace FreeDeltaLogAlgebra

variable {p : ℕ} [Fact p.Prime] {A S : Type*} [CommRing A] [DeltaRing p A]

/-- **The Frobenius of the free `δ_log`-algebra is faithfully flat** if the Frobenius of the base
`δ`-ring `A` is (Koshikawa, Lemma 2.11, for `A = ℤ_(p)` and one generator). -/
theorem faithfullyFlat_frobenius (hA : (frobenius p A).FaithfullyFlat) :
    (frobenius p (FreeDeltaLogAlgebra p A S)).FaithfullyFlat := by
  let e := equivMvPolynomial p A S
  -- `φ` applies `φ_A` to the coefficients and then substitutes `φ x_s` and `φ y_{s,n}`.
  convert ((((RingHom.FaithfullyFlat.of_bijective (f := e.toRingEquiv.toRingHom) e.bijective).comp
    (MvPolynomial.faithfullyFlat_map (S ⊕ S × ℕ) hA)).comp
      (faithfullyFlat_frobeniusSubst p S A)).comp
        (.of_bijective (f := e.symm.toRingEquiv.toRingHom) e.symm.bijective))
  refine ringHom_ext (RingHom.ext fun a ↦ ?_) (fun s ↦ ?_) fun s n ↦ ?_
  · simp [e, isDeltaMap_algebraMap.map_frobenius]
  · simp [e, frobeniusSubst]
  · simp [e, frobeniusSubst]

end FreeDeltaLogAlgebra

end TauCeti
