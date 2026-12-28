/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Quotient
public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries
import Mathlib.Topology.Separation.Connected

/-!
# The maximal pro-`p` quotient of nilpotency class at most `n`

For a profinite group `G`, the maximal pro-`p` quotient of `G ⧸ γ_n`, where `γ_n` is the `n`-th term
of the closed lower central series, is the largest quotient of `G` that is pro-`p` and nilpotent of
class at most `n`: every continuous homomorphism from `G` to a profinite pro-`p` group of class at
most `n` factors uniquely and continuously through it. The two quotients can be taken in either
order, since `G(p) ⧸ γ_n` has the same universal property.

For `n = 2` this is the group `G²(p)`. For an absolute Galois group it is the Galois group of the
maximal pro-`p` extension that is two-step nilpotent.

## Main definitions

* `TauCeti.maximalProPQuotientNilpotentEquiv`: the isomorphism of topological groups from the
  maximal pro-`p` quotient of `G ⧸ γ_n(G)` to `G(p) ⧸ γ_n(G(p))`.

## Main results

* `TauCeti.lowerCentralSeries_maximalProPQuotient_eq_bot`: the maximal pro-`p` quotient of a group
  of class at most `n`, such as `G ⧸ γ_n`, has class at most `n`.
* `TauCeti.existsUnique_continuousMonoidHom_maximalProPQuotient_maximalNilpotentQuotient`: the
  universal property.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Section 1.
-/

public section

namespace TauCeti

open Subgroup

variable {p n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]

/-- The maximal pro-`p` quotient of a group of class at most `n` has class at most `n`. -/
theorem lowerCentralSeries_maximalProPQuotient_eq_bot
    (hG : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) :
    (⊤ : Subgroup (maximalProPQuotient p G)).lowerCentralSeries n = ⊥ :=
  lowerCentralSeries_eq_bot_of_surjective (maximalProPQuotient.mk_surjective p G) hG

variable [IsTopologicalGroup G]

/-- **The universal property of the maximal pro-`p` quotient of class at most `n`.** A continuous
homomorphism to a profinite pro-`p` group of class at most `n` factors uniquely and continuously
through the maximal pro-`p` quotient of `G ⧸ γ_n`. -/
theorem existsUnique_continuousMonoidHom_maximalProPQuotient_maximalNilpotentQuotient
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] (hP : IsProP p P)
    (hPn : (⊤ : Subgroup P).lowerCentralSeries n = ⊥) (f : G →* P) (hf : Continuous f) :
    ∃! g : maximalProPQuotient p (maximalNilpotentQuotient n G) →* P, Continuous g ∧
      ∀ x : G, g (maximalProPQuotient.mk p _ (maximalNilpotentQuotient.mk n G x)) = f x := by
  let f' := maximalNilpotentQuotient.lift hPn f hf
  have hf' : Continuous f' := maximalNilpotentQuotient.continuous_lift hPn f hf
  refine ⟨maximalProPQuotient.lift hP f' hf', ⟨maximalProPQuotient.continuous_lift hP f' hf',
    fun x ↦ by simp [f']⟩, fun g hg ↦ maximalProPQuotient.lift_unique hP f' hf' fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := maximalNilpotentQuotient.mk_surjective n G y
  simpa [f'] using hg.2 x

section Profinite

variable [CompactSpace G] [TotallyDisconnectedSpace G]

variable (p n G) in
/-- **The maximal pro-`p` quotient and the maximal quotient of class at most `n` commute**: for a
profinite group `G`, the maximal pro-`p` quotient of `G ⧸ γ_n(G)` is `G(p) ⧸ γ_n(G(p))`, as a
topological group. -/
def maximalProPQuotientNilpotentEquiv :
    maximalProPQuotient p (maximalNilpotentQuotient n G) ≃ₜ*
      maximalNilpotentQuotient n (maximalProPQuotient p G) :=
  let f := maximalProPQuotient.lift (isProP_maximalProPQuotient.quotient _)
    (maximalNilpotentQuotient.map (n := n) (maximalProPQuotient.mk p G)
      (maximalProPQuotient.continuous_mk p G)) (maximalNilpotentQuotient.continuous_map _ _)
  let g := maximalNilpotentQuotient.lift
    (lowerCentralSeries_maximalProPQuotient_eq_bot
      (lowerCentralSeries_maximalNilpotentQuotient_eq_bot n G))
    (maximalProPQuotient.map (p := p) (maximalNilpotentQuotient.mk n G)
      (maximalNilpotentQuotient.continuous_mk n G)) (maximalProPQuotient.continuous_map _ _)
  { MonoidHom.toMulEquiv f g
      (QuotientGroup.monoidHom_ext _ <| QuotientGroup.monoidHom_ext _ <|
        MonoidHom.ext fun _ ↦ by simp [f, g])
      (QuotientGroup.monoidHom_ext _ <| QuotientGroup.monoidHom_ext _ <|
        MonoidHom.ext fun _ ↦ by simp [f, g])
    with
    continuous_toFun := maximalProPQuotient.continuous_lift _ _ _
    continuous_invFun := maximalNilpotentQuotient.continuous_lift _ _ _ }

/-- The isomorphism `maximalProPQuotientNilpotentEquiv` sends the class of `x : G` to its class. -/
@[simp]
theorem maximalProPQuotientNilpotentEquiv_mk (x : G) :
    maximalProPQuotientNilpotentEquiv p n G
        ((x : maximalNilpotentQuotient n G) :
          maximalProPQuotient p (maximalNilpotentQuotient n G)) =
      ((x : maximalProPQuotient p G) : maximalNilpotentQuotient n (maximalProPQuotient p G)) :=
  (maximalProPQuotient.lift_mk _ _ _ _).trans (maximalNilpotentQuotient.map_mk _ _ _)

/-- The inverse of `maximalProPQuotientNilpotentEquiv` sends the class of `x : G` to its class. -/
@[simp]
theorem maximalProPQuotientNilpotentEquiv_symm_mk (x : G) :
    (maximalProPQuotientNilpotentEquiv p n G).symm
        ((x : maximalProPQuotient p G) : maximalNilpotentQuotient n (maximalProPQuotient p G)) =
      ((x : maximalNilpotentQuotient n G) :
        maximalProPQuotient p (maximalNilpotentQuotient n G)) := by
  rw [ContinuousMulEquiv.symm_apply_eq, maximalProPQuotientNilpotentEquiv_mk]

end Profinite

end TauCeti
