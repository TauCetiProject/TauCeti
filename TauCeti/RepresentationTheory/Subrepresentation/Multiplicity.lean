/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
public import TauCeti.RingTheory.CompositionSeries.Additivity
public import TauCeti.RepresentationTheory.AsModule

/-!
# Jordan–Hölder multiplicities of subrepresentations

The Jordan–Hölder multiplicity of the module underlying a representation is additive
over a subrepresentation and the quotient representation: if `σ` is a subrepresentation
of `ρ`, then for every simple module `S`, the multiplicity of `S` in `ρ.asModule` is the
sum of its multiplicities in the modules carried by `σ` and by the quotient
representation. This is the module-theoretic additivity of
`TauCeti.jordanHolderMultiplicity` along the short exact sequence of a subrepresentation
and its quotient, stated at the level of representations.

## Main results

* `Subrepresentation.jordanHolderMultiplicity_eq_toRepresentation_add_quotient`:
  additivity of Jordan–Hölder multiplicities over a subrepresentation/quotient pair.
-/

public section

open MonoidAlgebra Module

namespace Subrepresentation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V} (σ : Subrepresentation ρ)
  {S : Type*} [AddCommGroup S] [Module (MonoidAlgebra k G) S]

/-- The Jordan–Hölder multiplicity of `ρ.asModule` is the sum of the multiplicities of the
module carried by a subrepresentation and of the module carried by the quotient
representation. -/
theorem jordanHolderMultiplicity_eq_toRepresentation_add_quotient :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule S =
      TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ.toRepresentation.asModule S +
        TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ.quotient.asModule S :=
  -- The injectivity, surjectivity and exactness arguments below are stated for
  -- `σ.subtype` and `σ.mkQ` themselves, while `jordanHolderMultiplicity_eq_add_of_exact`
  -- expects them for the two transported linear maps; this typechecks because the
  -- coercion `⇑(Representation.IntertwiningMap.equivLinearMapAsModule _ _ f)` is
  -- definitionally `⇑f`, so the facts about `f` serve as facts about its transport.
  TauCeti.jordanHolderMultiplicity_eq_add_of_exact
    (Representation.IntertwiningMap.equivLinearMapAsModule σ.toRepresentation ρ σ.subtype)
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ.quotient σ.mkQ)
    σ.subtype_injective σ.mkQ_surjective σ.exact_subtype_mkQ (S := S)


end Subrepresentation
