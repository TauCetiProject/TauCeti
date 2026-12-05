/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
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

* `Subrepresentation.jordanHolderMultiplicity_eq_add_toRepresentation_quotient`:
  additivity of Jordan–Hölder multiplicities over a subrepresentation/quotient pair.
* `Subrepresentation.toRepresentation_eq_subrepresentation`: the representation carried
  by a subrepresentation agrees definitionally with the subrepresentation of `ρ` on the
  underlying submodule.
-/

public section

open MonoidAlgebra Module

namespace Subrepresentation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V} (σ : Subrepresentation ρ)
  [IsNoetherian (MonoidAlgebra k G) ρ.asModule]
  [IsArtinian (MonoidAlgebra k G) ρ.asModule]
  {S : Type*} [AddCommGroup S] [Module (MonoidAlgebra k G) S]

/-- The Jordan–Hölder multiplicity of `ρ.asModule` is the sum of the multiplicities of the
module carried by a subrepresentation and of the module carried by the quotient
representation. -/
theorem jordanHolderMultiplicity_eq_add_toRepresentation_quotient :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) ρ.asModule S =
      TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ.toRepresentation.asModule S +
        TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G) σ.quotient.asModule S :=
  TauCeti.jordanHolderMultiplicity_eq_add_of_exact
    (Representation.IntertwiningMap.equivLinearMapAsModule σ.toRepresentation ρ σ.subtype)
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ.quotient σ.mkQ)
    σ.subtype_injective σ.mkQ_surjective σ.exact_subtype_mkQ (S := S)

omit [FiniteDimensional k V] [IsNoetherian (MonoidAlgebra k G) ρ.asModule]
  [IsArtinian (MonoidAlgebra k G) ρ.asModule] in
/-- The representation carried by a subrepresentation `U` of `ρ` is the subrepresentation
of `ρ` on the underlying submodule of `U`: the two constructions are separately defined
(Mathlib's `Subrepresentation.toRepresentation` and `Representation.subrepresentation`),
and they agree definitionally, which is what this identification records. -/
theorem toRepresentation_eq_subrepresentation (U : Subrepresentation ρ) :
    U.toRepresentation = ρ.subrepresentation U.toSubmodule
      (fun x _ hv ↦ U.apply_mem_toSubmodule x hv) := rfl

end Subrepresentation
