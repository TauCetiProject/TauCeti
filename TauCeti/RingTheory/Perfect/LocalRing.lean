/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Ideal.Idempotent.FG

/-!
# The maximal ideal of a perfect local ring

In a local ring on which `x ↦ x ^ p` is bijective, with `2 ≤ p`, every element of the maximal ideal
`𝔪` is a `p`-th power of an element of `𝔪`. So `𝔪 = 𝔪²`, and by Nakayama's lemma `𝔪` is not
finitely generated unless it is zero.

* `IsLocalRing.isIdempotentElem_maximalIdeal_of_perfectRing`: the maximal ideal is idempotent.
* `IsLocalRing.not_fg_maximalIdeal_of_perfectRing`: a nonzero maximal ideal is not finitely
  generated.
-/

public section

namespace IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ} [PerfectRing R p]

/-- The maximal ideal of a perfect local ring is idempotent. -/
theorem isIdempotentElem_maximalIdeal_of_perfectRing (hp : 2 ≤ p) :
    IsIdempotentElem (maximalIdeal R) :=
  (maximalIdeal.isMaximal R).isPrime.isRadical.isIdempotentElem_of_exists_pow_eq hp fun x _ ↦
    (PerfectRing.bijective_frobenius (R := R) (p := p)).surjective x

/-- A nonzero maximal ideal of a perfect local ring is not finitely generated. The nonzero
assumption excludes perfect fields. -/
theorem not_fg_maximalIdeal_of_perfectRing (hp : 2 ≤ p) (hne : maximalIdeal R ≠ ⊥) :
    ¬ (maximalIdeal R).FG := fun hfg ↦
  hne <| Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ hfg
    (by rw [smul_eq_mul, (isIdempotentElem_maximalIdeal_of_perfectRing hp).eq])
    (ringJacobson_eq_maximalIdeal R).ge

end IsLocalRing
