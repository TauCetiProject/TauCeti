/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Basic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.FaithfulImage

/-!
# Basic invariants of the faithful image

The invariant algebra of a representation `ρ` of a group `G` depends only on the image of `G`: a
normal subgroup acting trivially, such as the kernel of `ρ`, also acts trivially on the symmetric
algebra. So `ρ` and the representation of the quotient have the same systems of basic invariants,
with the same degrees. For the kernel this quotient representation is faithful
(`Representation.injective_ofQuotient_iff`), and statements about the degrees of a faithful action,
for instance that their product is the order of the group, apply to `ρ` with `G ⧸ ker ρ` in place
of `G`.

## Main results

* `Representation.isBasicInvariants_ofQuotient_iff` and
  `Representation.isBasicInvariants_dual_ofQuotient_iff`: removing a normal subgroup acting
  trivially does not change the systems of basic invariants, in the symmetric algebra and in the
  polynomial functions.
-/

public section

namespace Representation

variable {R G M ι : Type*} [CommSemiring R] [Group G] [AddCommMonoid M] [Module R M]
  (ρ : Representation R G M) (S : Subgroup G) [S.Normal] [IsTrivial (ρ.comp S.subtype)] {d : ι → ℕ}

/-- A normal subgroup acting trivially does not change the systems of basic invariants of
`Sym M`. -/
theorem isBasicInvariants_ofQuotient_iff {f : ι → ρ.symmetricAlgebraInvariants} :
    (ρ.ofQuotient S).IsBasicInvariants
        (Subalgebra.equivOfEq _ _ (ρ.symmetricAlgebraInvariants_ofQuotient S).symm ∘ f) d ↔
      ρ.IsBasicInvariants f d :=
  isBasicInvariants_equivOfEq_comp_iff _

/-- **Basic invariants depend only on the image of the group.** A normal subgroup `S` of `G` acting
trivially on `M` does not change the systems of basic invariants of the polynomial functions
`Sym(M*)`, nor their degrees. For `S = ρ.ker` this compares `ρ` with the faithful action of its
image `G ⧸ ρ.ker`. -/
theorem isBasicInvariants_dual_ofQuotient_iff {f : ι → ρ.dual.symmetricAlgebraInvariants} :
    (ρ.ofQuotient S).dual.IsBasicInvariants
        (Subalgebra.equivOfEq _ _ (ρ.symmetricAlgebraInvariants_dual_ofQuotient S).symm ∘ f) d ↔
      ρ.dual.IsBasicInvariants f d :=
  isBasicInvariants_equivOfEq_comp_iff _

end Representation
