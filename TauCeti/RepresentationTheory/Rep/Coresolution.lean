/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Coresolution
public import TauCeti.RepresentationTheory.Rep.Tensor.ShortExact

/-!
# Coresolutions of representations

A coresolution of representations is cut into short exact sequences of its terms and cosyzygies. If
the terms and the last cosyzygy are projective over the base ring, these sequences split over it,
from the right end to the left, so every cosyzygy is projective over the base ring.

## Main statements

* `Rep.projective_cosyzygy`: the cosyzygies are projective over the base ring if the terms and the
  last cosyzygy are.
-/

public section

universe u v w

open CategoryTheory

namespace Rep

variable {k : Type u} {G : Type v} [Ring k] [Monoid G] {n : ℕ}
  {S : ComposableArrows (Rep.{w} k G) (n + 1)}

/-- If the terms and the last cosyzygy of a coresolution of representations are projective over `k`,
then so are all cosyzygies. -/
theorem projective_cosyzygy (hS : S.IsCoresolution) (hlast : Module.Projective k (S.cosyzygy n).V)
    (hP : ∀ (i : ℕ) (hi : i < n), Module.Projective k (S.obj' (i + 2)).V) (i : ℕ) (hi : i ≤ n) :
    Module.Projective k (S.cosyzygy i).V := by
  induction hi using Nat.decreasingInduction with
  | self => exact hlast
  | of_succ i hlt ih =>
    have := hP i hlt
    obtain ⟨r, hr⟩ := (hS.shortExact_cosyzygy i hlt).rep_exists_leftInverse_of_projective
    exact .of_split (hS.cosyzygyι i).hom.toLinearMap r (LinearMap.ext hr)

end Rep
