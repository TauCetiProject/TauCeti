/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.FinitePartialFunction
public import TauCeti.SetTheory.Forcing.Homogeneous

/-!
# Weak homogeneity of finite partial functions

Finite partial functions, ordered by reverse extension, form a weakly homogeneous forcing notion,
whatever the coordinates and the values. Given conditions `p` and `q`, swap at each coordinate
decided by both the value of `p` with the value of `q`. This bijection of values acts as an order
automorphism (`TauCeti.Forcing.FinitePartialFunction.congrRight`), and it moves `p` to a condition
agreeing with `q`, hence compatible with it. For finite partial functions to `Bool`, Cohen
forcing, the swaps are flips of the values at the coordinates where `p` and `q` disagree.

Consequently, in every completion of finite partial functions, a formula of set theory whose
parameters are canonical names of ground sets has Boolean value `⊥` or `⊤`, by
`TauCeti.Forcing.IsWeaklyHomogeneous.truth_univ_toBName_eq_bot_or_eq_top`: it is decided by every
condition. Likewise, for the forcing relation over all poset names, such a formula is forced at
every condition or its negation is, by
`TauCeti.Forcing.IsWeaklyHomogeneous.forall_forces_univ_toPName_or_forall_forces_not`; in
particular the empty condition, the weakest one, decides it.

## Main results

* `TauCeti.Forcing.FinitePartialFunction.isWeaklyHomogeneous`: finite partial functions are weakly
  homogeneous.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (automorphisms
  of forcing notions and weak homogeneity).
-/

public section

namespace TauCeti.Forcing.FinitePartialFunction

variable {ι : Type*} {β : ι → Type*}

/-- **Weak homogeneity.** Finite partial functions are weakly homogeneous: for any conditions `p`
and `q`, some action of bijections of the values moves `p` to a condition compatible with `q`. -/
theorem isWeaklyHomogeneous : IsWeaklyHomogeneous (FinitePartialFunction β) := by
  classical
  refine isWeaklyHomogeneous_iff.2 fun p q => ?_
  -- At each coordinate decided by both, swap the value of `p` with the value of `q`.
  let σ : ∀ i, Equiv.Perm (β i) := fun i =>
    ((p.lookup i).bind fun b => (q.lookup i).map (Equiv.swap b)).getD (Equiv.refl _)
  refine ⟨congrRight σ, exists_le_le_iff_agree.2 (agree_iff.2 fun i c b' hc hb' => ?_)⟩
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ((lookup_congrRight σ p i).symm.trans hc)
  simp [σ, hb, hb']

end TauCeti.Forcing.FinitePartialFunction
