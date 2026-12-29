/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.NewtonSlopes

/-!
# Basic classes of monomial matrices

Let `σ` be an endomorphism of a field `L` and let `π ≠ 0` be an element of `L` fixed by `σ`. An
element `w` of `ℤ ^ ι ⋊ Perm ι` has a monomial lift to `GL_ι(L)`
(`TauCeti.GeneralLinear.iwahoriWeylLift`), for which the translation by `x` is the diagonal matrix
with entries `π ^ (-x i)`. The lift is fixed by `σ`, so its twisted norms are its powers. This file
shows that its `σ`-conjugacy class is basic if a nonzero power of `w` is the translation by a
constant vector.

## Main results

* `MonoidHom.TwistedConjClasses.isBasic_mk_iwahoriWeylLift`: if a nonzero power of `w` is the
  translation by a constant vector, the class of the lift of `w` is basic.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404.
-/

public section

open Equiv Matrix TauCeti TauCeti.GeneralLinear

namespace MonoidHom.TwistedConjClasses

variable {L : Type*} [Field L] {σ : L →+* L} {π : L} {u : Lˣ}

/-- If a nonzero power of `w` is the translation by a constant vector, the class of the lift of `w`
for a unit `π` fixed by `σ` is basic. -/
theorem isBasic_mk_iwahoriWeylLift {ι : Type*} [Fintype ι] [DecidableEq ι] (hu : (u : L) = π)
    (hπ : σ π = π) {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} {m : ℕ}
    (hm : m ≠ 0) {d : ℤ} (h : w ^ m = SemidirectProduct.inl fun _ ↦ .ofAdd d) :
    (mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).IsBasic π := by
  have hσ : GeneralLinearGroup.map σ (iwahoriWeylLift u w) = iwahoriWeylLift u w := by
    rw [map_iwahoriWeylLift]
    exact congrArg (iwahoriWeylLift · w) (Units.ext (by simp [hu, hπ]))
  refine isBasic_iff.2 ⟨(-d : ℤ) / m,
    hasNewtonSlopes_mk_of_twistedNorm_eq_diagonal (a := fun _ ↦ -d) hm ?_⟩
  rw [twistedNorm_eq_pow_of_apply_eq_self _ hσ, ← map_pow, h, iwahoriWeylLift_inl,
    GeneralLinearGroup.coe_diagonal_apply]
  simp only [toAdd_ofAdd, Units.val_zpow_eq_zpow_val, hu]

end MonoidHom.TwistedConjClasses
