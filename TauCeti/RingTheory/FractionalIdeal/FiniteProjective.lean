/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Projective.FiniteSubmodule
public import TauCeti.LinearAlgebra.Dimension.Localization
public import TauCeti.RingTheory.FractionalIdeal.Projective
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv

/-!
# Finite torsion-free modules over rings with invertible ideals

If every nonzero finitely generated ideal is invertible in the total fraction ring, every finite
torsion-free module is projective. The principal-ideal condition forces no zero divisors;
a nontrivial ring is consequently a domain, and the subsingleton ring is handled separately.
The proof combines a finite free embedding with the general finite-submodule projectivity
criterion.

## References

* H. Lombardi and C. Quitté, *Commutative algebra: constructive methods. Finite projective
  modules*, arXiv:1605.04832, Theorems XII-4.1 and XII-4.5.
-/

public section

namespace TauCeti

universe u v

variable {R : Type u} [CommRing R]

open scoped nonZeroDivisors in
/-- Invertibility of every nonzero principal ideal in the total fraction ring forces
the coefficient ring to have no zero divisors. -/
theorem noZeroDivisors_of_isUnit_span_singleton
    (hR : ∀ a : R, a ≠ 0 →
      IsUnit (Ideal.span {a} : FractionalIdeal R⁰ (FractionRing R))) : NoZeroDivisors R := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have hunit := hR a ha
  have hprod : (Ideal.span {a} : Ideal R) * Ideal.span {b} = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, hab, Ideal.span_singleton_eq_bot.mpr rfl]
  have hzero : (Ideal.span {b} : FractionalIdeal R⁰ (FractionRing R)) = 0 := by
    apply hunit.mul_left_cancel
    rw [← FractionalIdeal.coeIdeal_mul, hprod, FractionalIdeal.coeIdeal_bot, mul_zero]
  exact Ideal.span_singleton_eq_bot.mp
    ((FractionalIdeal.coeIdeal_eq_zero' le_rfl).mp hzero)

open scoped nonZeroDivisors in
/-- Every finite torsion-free module is projective if each nonzero finitely generated ideal
is invertible in the total fraction ring. No domain or Noetherian hypothesis is required. -/
theorem projective_of_finite_isTorsionFree_of_isUnit_fg_ideals
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      IsUnit (I : FractionalIdeal R⁰ (FractionRing R)))
    (M : Type v) [AddCommMonoid M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] : Module.Projective R M := by
  classical
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  rcases subsingleton_or_nontrivial R with h | h
  · have : Subsingleton M := Module.subsingleton R M
    infer_instance
  have : NoZeroDivisors R := noZeroDivisors_of_isUnit_span_singleton fun a ha ↦
    hR (Ideal.span {a}) (Submodule.fg_span_singleton a)
      (fun hz ↦ ha (Ideal.span_singleton_eq_bot.mp hz))
  have : IsDomain R := { }
  have hI : ∀ I : Ideal R, I.FG → Module.Projective R I := by
    intro I hfg
    by_cases hzero : I = ⊥
    · subst I
      infer_instance
    · have : Module.Projective R (I : FractionalIdeal R⁰ (FractionRing R)) :=
        FractionalIdeal.projective_units (hR I hfg hzero).unit
      exact Module.Projective.of_equiv
        (FractionalIdeal.coeIdealEquiv (S := R⁰) (P := FractionRing R) I)
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_injective_linearMap_pi_of_isTorsionFree R M
  exact projective_of_injective_pi_of_projective_fg_ideals hI n f hf

end TauCeti
