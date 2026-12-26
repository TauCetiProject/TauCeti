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

The targets of the two projections are different rings, so the projections are a family of maps to
the members of a family of prisms `X` indexed by `Bool`. With `X b` a variable prism, the statement
applies as it stands to the prisms underlying a family of bounded prisms.

## Main definitions

* `TauCeti.PrismCat.prodProj X`: the two projections from the product of `X true` and `X false`.
* `TauCeti.BoundedPrismCat.prod X Y`, `TauCeti.BoundedPrismCat.prodProj X Y`: the product of two
  bounded prisms and its two projections.

## Main results

* `TauCeti.PrismCat.jointlyFaithfullyFlat_prodProj`: the two projections are jointly faithfully
  flat.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2 and Corollary 3.12.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace PrismCat

variable (X : Bool → PrismCat.{u} p)

/-- The two projections out of the product of the prisms `X true` and `X false`, as a family indexed
by `Bool`. -/
abbrev prodProj : ∀ b, of ((X true).prism.prod (X false).prism) ⟶ X b
  | true => Prism.Hom.fst (X true).prism (X false).prism
  | false => Prism.Hom.snd (X true).prism (X false).prism

/-- The two projections out of the product of two prisms are jointly faithfully flat. -/
theorem jointlyFaithfullyFlat_prodProj : Prism.Hom.JointlyFaithfullyFlat (prodProj X) := by
  refine Prism.Hom.jointlyFaithfullyFlat_iff_forall_isMaximal.2 ⟨?_, fun 𝔪 h𝔪 ↦ ?_⟩
  · rintro (_ | _)
    · exact Prism.Hom.isFlat_snd _ _
    · exact Prism.Hom.isFlat_fst _ _
  · rcases Ideal.map_fst_ne_top_or_map_snd_ne_top h𝔪.ne_top with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩

end PrismCat

namespace BoundedPrismCat

variable (X Y : BoundedPrismCat.{u} p)

/-- The product `(A × B, I × J)` of two bounded prisms. -/
abbrev prod : BoundedPrismCat.{u} p :=
  of (X.obj.prism.prod Y.obj.prism) (Prism.IsBounded.prod X.property Y.property)

/-- The two projections out of a product of bounded prisms, as a family indexed by `Bool`. They are
the projections `TauCeti.PrismCat.prodProj` of the underlying prisms, which are jointly faithfully
flat by `TauCeti.PrismCat.jointlyFaithfullyFlat_prodProj`. -/
abbrev prodProj (b : Bool) : X.prod Y ⟶ cond b X Y :=
  ObjectProperty.homMk (PrismCat.prodProj (fun b ↦ (cond b X Y).obj) b)

end BoundedPrismCat

end TauCeti
