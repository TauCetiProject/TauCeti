/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Projective.RestrictScalars
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Polynomial.Basis

/-!
# Projectivity under a monic annihilator

Let `A` be a possibly noncommutative ring. An `A[X]`-module annihilated by a monic polynomial
with central coefficients is projective over `A` if it has a projective resolution of length
at most one over `A[X]`. This descent criterion is used for projectivity of cyclotomic
induction bimodules.

Monic division splits multiplication by the annihilator over `A`. The splitting passes to
projective `A[X]`-modules, and turns the first map of the resolution into an `A`-split
injection. No finiteness hypothesis or grading is needed.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Lemma 4.18.
-/

public section

noncomputable section

namespace Polynomial

variable {A : Type*} [Ring A]

/-- Multiplication by a monic polynomial commuting with constants has an `A`-linear left
inverse, even when `A` is noncommutative. -/
theorem Monic.exists_leftInverse_mul {p : A[X]} (hp : p.Monic)
    (hc : ∀ a : A, Commute p (C a)) :
    ∃ l : A[X] →ₗ[A] A[X], ∀ f : A[X], l (p * f) = f := by
  nontriviality A
  let l : A[X] →ₗ[A] A[X] :=
    { toFun := fun f => f /ₘ p
      map_add' := fun f g => (div_modByMonic_unique (f /ₘ p + g /ₘ p)
        (f %ₘ p + g %ₘ p) hp ⟨by
          rw [mul_add, add_add_add_comm, modByMonic_add_div, modByMonic_add_div],
          (degree_add_le _ _).trans_lt (max_lt
            (degree_modByMonic_lt f hp) (degree_modByMonic_lt g hp))⟩).1
      map_smul' := fun a f => (div_modByMonic_unique (a • (f /ₘ p))
        (a • (f %ₘ p)) hp ⟨by
          rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc,
            (hc a).eq, mul_assoc, ← mul_add, modByMonic_add_div],
          (degree_smul_le _ _).trans_lt (degree_modByMonic_lt f hp)⟩).1 }
  exact ⟨l, fun f => mul_divByMonic_cancel_left f hp⟩

end Polynomial

namespace LinearMap

open Polynomial

variable {A M P₀ P₁ : Type*} [Ring A]
  [AddCommGroup M] [Module A[X] M] [Module A M] [IsScalarTower A A[X] M]
  [AddCommGroup P₀] [Module A[X] P₀] [Module A P₀] [IsScalarTower A A[X] P₀]
  [AddCommGroup P₁] [Module A[X] P₁] [Module A P₁] [IsScalarTower A A[X] P₁]

/-- **Monic-annihilator projectivity descent** (Kang–Kashiwara, Lemma 4.18).
An `A[X]`-module with a projective resolution of length at most one, annihilated by a
central monic polynomial, is projective as an `A`-module. The ring `A` may be noncommutative. -/
theorem projective_of_monic_annihilator [Module.Projective A[X] P₀] [Module.Projective A[X] P₁]
    (j : P₁ →ₗ[A[X]] P₀) (π : P₀ →ₗ[A[X]] M)
    (hj : Function.Injective j) (hπ : Function.Surjective π) (hex : Function.Exact j π)
    {p : A[X]} (hp : p.Monic) (hc : ∀ q : A[X], Commute p q)
    (hann : ∀ x : M, p • x = 0) : Module.Projective A M := by
  obtain ⟨l, hl⟩ := hp.exists_leftInverse_mul (fun a => hc (C a))
  obtain ⟨r₁, hr₁⟩ := Module.Projective.exists_leftInverse_smul (P := P₁) p l hl
  -- Multiplication by the annihilator factors through the injective resolution map.
  let a₀ : P₀ →ₗ[A[X]] P₀ :=
    { toFun := fun x => p • x
      map_add' := smul_add p
      map_smul' := fun q x => by
        simp only [RingHom.id_apply, smul_smul, (hc q).eq] }
  let h : P₀ →ₗ[A[X]] P₁ :=
    (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp
      (a₀.codRestrict j.range fun x => (hex (p • x)).mp (by rw [map_smul, hann]))
  have hjh (x : P₀) : j (h x) = p • x := by
    exact LinearEquiv.ofInjective_symm_apply j (h := hj) _
  have hhj (x : P₁) : h (j x) = p • x := by
    apply hj
    rw [hjh, map_smul]
  -- The monic-division retraction splits the first map over the coefficient ring.
  let r : P₀ →ₗ[A] P₁ := r₁.comp (h.restrictScalars A)
  have hr : r.comp (j.restrictScalars A) = LinearMap.id := by
    ext x
    exact (congrArg r₁ (hhj x)).trans (hr₁ x)
  have hexA : Function.Exact (j.restrictScalars A) (π.restrictScalars A) := hex
  let e := (hexA.splitInjectiveEquiv hπ ⟨r, hr⟩).val
  have : Module.Projective A A[X] := .of_basis (Polynomial.basisMonomials A)
  have : Module.Projective A P₀ := Module.Projective.trans A A[X] P₀
  have : Module.Projective A (P₁ × M) := Module.Projective.of_equiv e
  exact Module.Projective.of_split (LinearMap.inr A P₁ M) (LinearMap.snd A P₁ M) (by ext; rfl)

end LinearMap
