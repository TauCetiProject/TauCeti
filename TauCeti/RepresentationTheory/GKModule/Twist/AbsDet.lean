/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.Orthogonal.ComplexAd
public import TauCeti.RepresentationTheory.GKModule.Twist.PairCharacter

/-!
# The powers of `|det|` as characters of the pair `(𝔤𝔩ₙ(ℂ), O(n))`

The character `g ↦ |det g| ^ s` of `GLₙ(ℝ)` has differential `x ↦ s tr x` and is trivial on the
maximal compact subgroup `O(n)`. We record it as a character of the pair `(𝔤𝔩ₙ(ℂ), O(n))`, so that
twisting the Harish-Chandra modules of `GLₙ(ℝ)` by `|det| ^ s` is `TauCeti.GKModule.twist`.

## Main definitions

* `TauCeti.GKModule.absDetPairCharacter n`: the homomorphism sending `s : ℂ` to the character of
  the pair attached to `|det| ^ s`.
-/

public section

open LieAlgebra Matrix

namespace TauCeti.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- **The character `|det| ^ s` of the pair `(𝔤𝔩ₙ(ℂ), O(n))`**: the character `x ↦ s * tr x` of
`𝔤𝔩ₙ(ℂ)` and the trivial character of `O(n)`. It is multiplicative in `s`. -/
noncomputable def absDetPairCharacter : Multiplicative ℂ →* PairCharacter (orthogonalAd n) where
  toFun s :=
    { toLieCharacter := s.toAdd • traceLieCharacter ℂ n
      toMonoidHom := 1
      toLieCharacter_ad a x := by
        rw [smul_apply, smul_apply, traceLieCharacter_apply, traceLieCharacter_apply,
          trace_orthogonalAd] }
  map_one' := PairCharacter.ext (zero_smul ℂ _) (rfl)
  map_mul' s t := PairCharacter.ext (by simp [add_smul]) (MonoidHom.ext fun _ ↦ by simp)

@[simp]
theorem toLieCharacter_absDetPairCharacter_apply (s : Multiplicative ℂ) (x : Matrix n n ℂ) :
    (absDetPairCharacter n s).toLieCharacter x = s.toAdd * x.trace := by
  simp [absDetPairCharacter]

@[simp]
theorem toMonoidHom_absDetPairCharacter (s : Multiplicative ℂ) :
    (absDetPairCharacter n s).toMonoidHom = 1 :=
  (rfl)

end TauCeti.GKModule
