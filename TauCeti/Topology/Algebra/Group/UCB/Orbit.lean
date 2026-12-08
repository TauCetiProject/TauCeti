/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.UCB.Translation

/-!
# Scalar orbit functions of compact actions

For a jointly continuous group action on a compact space, pulling back a continuous real-valued
function along an orbit produces a bounded uniformly continuous function on the group.
This is the orbit function used to average compact actions in the Day–Rickert fixed point theorem.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace TauCeti.UCB

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The pullback of a continuous real-valued function along the orbit of `x`, as an element
of `UCB G`. -/
def orbit (x : X) (f : C(X, ℝ)) : UCB G :=
  ⟨(BoundedContinuousFunction.mkOfCompact f).compContinuous
      ⟨(· • x), continuous_id.smul continuous_const⟩,
    mem_ucb_iff.2 fun ε hε => by
      have hcont : Continuous fun p : G × X => |f (p.1 • p.2) - f p.2| := by fun_prop
      have hnear : ∀ᶠ u in 𝓝 (1 : G), ∀ y : X, |f (u • y) - f y| < ε := by
        simpa only [mem_univ, true_implies] using
          isCompact_univ.eventually_forall_of_forall_eventually (P := fun u y =>
            |f (u • y) - f y| < ε) fun y _ =>
            hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
      filter_upwards [hnear] with u hu g
      simpa [mul_smul] using hu (g • x)⟩

/-- Evaluation of a scalar orbit function. -/
@[simp]
theorem orbit_apply (x : X) (f : C(X, ℝ)) (g : G) :
    (orbit (G := G) x f : G →ᵇ ℝ) g = f (g • x) := (rfl)

/-- Left translation of an orbit function amounts to precomposing the test function with
the action of the inverse group element. -/
theorem leftTranslation_orbit (x : X) (f : C(X, ℝ)) (g : G) :
    leftTranslation g (orbit x f) =
      orbit x (f.comp (Homeomorph.smul g⁻¹).toContinuousMap) := by
  apply UCB.ext
  simp [mul_smul]

end TauCeti.UCB
