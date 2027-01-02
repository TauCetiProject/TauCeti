/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# The rank of the range of an idempotent endomorphism

Let `M` be a finite projective module of constant rank `n` over a commutative ring with connected
spectrum, and let `π` be an idempotent endomorphism of `M` other than `0` and `1`. Then `M` is the
direct sum of the nonzero finite projective modules `range π` and `ker π`, whose ranks are constant
as well, so `range π` has constant rank strictly between `0` and `n`.

## Main results

* `LinearMap.IsIdempotentElem.exists_rankAtStalk_range_eq`: the rank of the range of a nontrivial
  idempotent endomorphism.
-/

public section

open Module

/-- Over a ring with connected spectrum, the range of an idempotent endomorphism `π ≠ 0, 1` of a
finite projective module of constant rank `n` has constant rank strictly between `0` and `n`. -/
theorem LinearMap.IsIdempotentElem.exists_rankAtStalk_range_eq {R M : Type*} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] {n : ℕ} (hM : ∀ q, rankAtStalk (R := R) M q = n) {π : Module.End R M}
    (hπ : IsIdempotentElem π) (h₀ : π ≠ 0) (h₁ : π ≠ 1) :
    ∃ r, 0 < r ∧ r < n ∧ ∀ q, rankAtStalk (R := R) (LinearMap.range π) q = r := by
  have hc := LinearMap.IsIdempotentElem.isCompl hπ
  have : Module.Projective R (LinearMap.range π) := .of_isCompl hc
  have : Module.Projective R (LinearMap.ker π) := .of_isCompl hc.symm
  have : Module.Finite R (LinearMap.ker π) := .of_isCompl hc.symm
  have := Module.finitePresentation_of_projective R (LinearMap.range π)
  obtain ⟨r, hr⟩ :=
    (isLocallyConstant_rankAtStalk (R := R) (M := LinearMap.range π)).exists_eq_const
  have hsum (q : PrimeSpectrum R) : r + rankAtStalk (R := R) (LinearMap.ker π) q = n := by
    rw [← hM q, ← rankAtStalk_eq_of_equiv (Submodule.prodEquivOfIsCompl _ _ hc), rankAtStalk_prod,
      Pi.add_apply, congrFun hr q, Function.const_apply]
  refine ⟨r, Nat.pos_of_ne_zero ?_, (Nat.le.intro (hsum (Classical.arbitrary _))).lt_of_ne ?_,
    congrFun hr⟩
  · rintro rfl
    have := rankAtStalk_eq_zero_iff_subsingleton.mp hr
    exact h₀ (LinearMap.range_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp this))
  · rintro rfl
    have : Subsingleton (LinearMap.ker π) :=
      rankAtStalk_eq_zero_iff_subsingleton.mp (funext fun q ↦ by simpa using hsum q)
    have hinj := LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp this)
    exact h₁ (LinearMap.ext fun x ↦ hinj (by simpa using congr($hπ.eq x)))
