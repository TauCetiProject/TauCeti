/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Category
public import TauCeti.RingTheory.Prismatic.Flat.Family
public import TauCeti.RingTheory.Prismatic.Prod
import TauCeti.RingTheory.Ideal.Prod

/-!
# The projections of a product of prisms are jointly faithfully flat

For prisms `(A, I)` and `(B, J)` the two projections out of the product `(A × B, I × J)` form a
jointly faithfully flat family: both are flat, and a maximal ideal of `A × B` generates a proper
ideal of `A` or of `B`. The prisms need not be bounded.

The targets of the two projections are different rings, so the family is indexed by `Bool` with
values in the category of prisms.

## Main definitions

* `TauCeti.PrismCat.prodProj X Y`: the two projections, as a family indexed by `Bool`.

## Main results

* `TauCeti.PrismCat.jointlyFaithfullyFlat_prodProj`: this family is jointly faithfully flat.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2 and Corollary 3.12.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.PrismCat

variable {p : ℕ} [Fact p.Prime] (X Y : PrismCat.{u} p)

/-- The two projections out of the product of two prisms, as a family indexed by `Bool`. -/
abbrev prodProj : ∀ b : Bool, of (X.prism.prod Y.prism) ⟶ cond b X Y
  | true => Prism.Hom.fst X.prism Y.prism
  | false => Prism.Hom.snd X.prism Y.prism

/-- The two projections out of the product of two prisms are jointly faithfully flat. -/
theorem jointlyFaithfullyFlat_prodProj : Prism.Hom.JointlyFaithfullyFlat (X.prodProj Y) := by
  refine Prism.Hom.jointlyFaithfullyFlat_iff_forall_isMaximal.2 ⟨?_, fun 𝔪 h𝔪 ↦ ?_⟩
  · rintro (_ | _)
    · exact Prism.Hom.isFlat_snd _ _
    · exact Prism.Hom.isFlat_fst _ _
  · rcases Ideal.map_fst_ne_top_or_map_snd_ne_top h𝔪.ne_top with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩

end TauCeti.PrismCat
