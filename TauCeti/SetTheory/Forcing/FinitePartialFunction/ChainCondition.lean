/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.FinitePartialFunction
import TauCeti.SetTheory.Cardinal.DeltaSystem

/-!
# The Knaster property of finite partial functions

Finite partial functions with countably many values at each coordinate, ordered by reverse
extension, have the Knaster property: every uncountable set of conditions has an uncountable subset
of pairwise compatible conditions. Hence they have the countable chain condition. This holds for an
arbitrary set of coordinates; in particular Cohen forcing `Fn(I, 2)`, the case
`β := fun _ : I => Bool`, is Knaster and ccc for every `I`.

The proof applies the Δ-system lemma to the domains of an uncountable set of conditions, thinning
it so that the conditions also take the same values on the root. Two conditions of the resulting
uncountable set then agree at every coordinate they both decide, so they are compatible.

The Knaster property and the countable chain condition here are external: they concern all
uncountable sets of conditions, not those a ground model sees.

## Main results

* `TauCeti.Forcing.FinitePartialFunction.isKnaster`: finite partial functions with countable values
  have the Knaster property.
* `TauCeti.Forcing.FinitePartialFunction.isCCC`: they have the countable chain condition.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics 102, North-Holland (1980), Chapter VII, Lemma 5.4.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Theorem 14.4 (the countable
  chain condition of Cohen forcing).
-/

public section

universe u v

open Set

namespace TauCeti.Forcing.FinitePartialFunction

variable {ι : Type u} {β : ι → Type v}

/-- **The Knaster property of finite partial functions.** If every coordinate takes countably many
values, every uncountable set of finite partial functions has an uncountable subset of pairwise
compatible conditions. The set of coordinates is arbitrary. -/
theorem isKnaster [∀ i, Countable (β i)] : IsKnaster (FinitePartialFunction β) := by
  classical
  refine isKnaster_iff.2 fun A hA => ?_
  -- The domains form a Δ-system along which the lookups agree on the root.
  obtain ⟨B, hBA, hB, r, hr, hg⟩ := exists_isDeltaSystem_forall_apply_eq_of_not_countable
    (f := fun p : FinitePartialFunction β => (p.keys : Set ι)) (fun p _ => p.keys.finite_toSet)
    (fun p => p.lookup) hA
  refine ⟨B, hBA, hB, isLinked_iff.2 fun p hp q hq => exists_le_le_iff_agree.2 ?_⟩
  exact agree_iff_lookup_eq.2 fun i hip hiq =>
    hr.apply_eq_apply_of_mem_inter hg hp hq (mem_inter hip hiq)

/-- **The countable chain condition of finite partial functions.** If every coordinate takes
countably many values, every antichain of finite partial functions is countable. The set of
coordinates is arbitrary. -/
theorem isCCC [∀ i, Countable (β i)] : IsCCC (FinitePartialFunction β) :=
  isKnaster.isCCC

end TauCeti.Forcing.FinitePartialFunction
