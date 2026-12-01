/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Connected.PathConnected
import TauCeti.Algebra.Star.Projection.Unitary

/-!
# Homotopy of star projections

Conjugation of a star projection by a unitary in the path component of `1` yields a path in
`{P : S | IsStarProjection P}` (`JoinedIn {P : S | IsStarProjection P}`), when multiplication and
star are continuous:
* `IsStarProjection.joinedIn_conj_of_joined_one`,
  `IsStarProjection.joinedIn_of_joined_one_unitary_conj`.
-/

public section

section
variable {S : Type*} [Monoid S] [StarMul S] [TopologicalSpace S] [ContinuousMul S]
  [ContinuousStar S] {p q : S}

/-- When multiplication and star are continuous, conjugating a star projection `p` by a unitary in
the path component of the identity yields a path of star projections to
`(u : S) * p * star (u : S)`. -/
theorem IsStarProjection.joinedIn_conj_of_joined_one (hp : IsStarProjection p)
    {u : unitary S} (hu : Joined (1 : unitary S) u) :
    JoinedIn {P : S | IsStarProjection P} p ((u : S) * p * star (u : S)) := by
  let φ : unitary S → S := fun v => (v : S) * p * star (v : S)
  have hφ : Continuous φ :=
    (continuous_subtypeVal.mul continuous_const).mul continuous_subtypeVal.star
  exact ⟨(hu.somePath.map hφ).cast (by simp [φ]) rfl, fun t => hp.conj_unitary _⟩

/-- When multiplication and star are continuous, projections conjugated by a unitary joined to `1`
are joined by a path in `{P : S | IsStarProjection P}`. -/
theorem IsStarProjection.joinedIn_of_joined_one_unitary_conj
    (hp : IsStarProjection p) {u : unitary S} (hu : Joined (1 : unitary S) u)
    (hu_conj : (u : S) * p * star (u : S) = q) :
    JoinedIn {P : S | IsStarProjection P} p q :=
  hu_conj ▸ hp.joinedIn_conj_of_joined_one hu

end
