/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.Slopes

/-!
# Newton slopes of monomial matrices

Let `σ` be an endomorphism of a field `L` and let `π ≠ 0` be an element of `L` fixed by `σ`. An
element `w` of `ℤ ^ ι ⋊ Perm ι` has a monomial lift to `GL_ι(L)`
(`TauCeti.GeneralLinear.iwahoriWeylLift`), for which the translation by `x` is the diagonal matrix
with entries `π ^ (-x i)`. The lift is fixed by `σ`, so its twisted norms are its powers. This file
computes the Newton slopes of its `σ`-conjugacy class from a nonzero power of `w` which is a
translation.

## Main results

* `MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk_iwahoriWeylLift_of_pow_eq_inl`: if `w ^ m` is the
  translation by `x`, the class of the lift of `w` has the Newton slopes `-x i / m`.
* `MonoidHom.TwistedConjClasses.isBasic_mk_iwahoriWeylLift_of_pow_eq_inl`: if a nonzero power
  of `w` is the translation by a constant vector, the class of the lift of `w` is basic.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404.
-/

public section

open Equiv Matrix TauCeti TauCeti.GeneralLinear

namespace MonoidHom.TwistedConjClasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Type*} [Field L] {σ : L →+* L} {π : L}
  {u : Lˣ} {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} {m : ℕ}

/-- If `m ≠ 0` and `w ^ m` is the translation by `x`, the class of the lift of `w` for a unit `π`
fixed by `σ` has the Newton slopes `-x i / m`. -/
theorem hasNewtonSlopes_mk_iwahoriWeylLift_of_pow_eq_inl (hu : (u : L) = π) (hπ : σ π = π)
    (hm : m ≠ 0) {x : ι → Multiplicative ℤ} (h : w ^ m = SemidirectProduct.inl x) :
    (mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).HasNewtonSlopes π
      fun i ↦ ((-(x i).toAdd : ℤ) / m : ℚ) := by
  have hσ : GeneralLinearGroup.map σ (iwahoriWeylLift u w) = iwahoriWeylLift u w := by
    rw [map_iwahoriWeylLift]
    exact congrArg (iwahoriWeylLift · w) (Units.ext (by simp [hu, hπ]))
  refine hasNewtonSlopes_mk_of_twistedNorm_eq_diagonal hm ?_
  rw [twistedNorm_eq_pow_of_apply_eq_self _ hσ, ← map_pow, h, iwahoriWeylLift_inl,
    GeneralLinearGroup.coe_diagonal_apply]
  simp only [Units.val_zpow_eq_zpow_val, hu]

/-- If a nonzero power of `w` is the translation by a constant vector, the class of the lift of `w`
for a unit `π` fixed by `σ` is basic. -/
theorem isBasic_mk_iwahoriWeylLift_of_pow_eq_inl (hu : (u : L) = π) (hπ : σ π = π) (hm : m ≠ 0)
    {d : ℤ} (h : w ^ m = SemidirectProduct.inl fun _ ↦ .ofAdd d) :
    (mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).IsBasic π :=
  isBasic_iff.2 ⟨_, hasNewtonSlopes_mk_iwahoriWeylLift_of_pow_eq_inl hu hπ hm h⟩

end MonoidHom.TwistedConjClasses
