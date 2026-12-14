/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.TensorProduct.Hom

/-!
# Residually absolutely irreducible representations

Let `A` be a commutative local ring with residue field `κ` and `ρ` a representation of a monoid
`G` on a finite free `A`-module `V`. The representation is *residually absolutely irreducible* when
its reduction `κ ⊗_A V` is absolutely irreducible
(`(ρ.baseChange (ResidueField A)).IsAbsolutelyIrreducible`).

By Nakayama's lemma, the operators `ρ g` then span `End_A(V)` over `A`, because their reductions
span `End_κ(κ ⊗_A V) ≅ κ ⊗_A End_A(V)`. Consequently every endomorphism of `V` commuting with `ρ`
is a scalar. No completeness or Henselian hypothesis is needed.

This is the hypothesis under which Skinner and Urban's polarizations of the middle constituent of
their lattice construction are unique up to a scalar and symmetric or skew-symmetric
(`Representation.IsPolarization.exists_eq_smul_of_isIntertwiningMap`,
`Representation.IsPolarization.flip_eq_or_flip_eq_neg`), which take the surjectivity of
`algebraMap A (IntertwiningMap ρ ρ)` as a hypothesis.

## Main results

* `Representation.span_range_eq_top_of_isAbsolutelyIrreducible_baseChange`: the image of a
  residually absolutely irreducible representation spans the endomorphisms.
* `Representation.algebraMap_intertwiningMap_surjective_of_isAbsolutelyIrreducible_baseChange`:
  every endomorphism commuting with a residually absolutely irreducible representation is a
  scalar.

## References

* C. Skinner, E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014), §4.2.2
  and §4.2.3(3).
-/

public section

open IsLocalRing TensorProduct

namespace Representation

variable {A G V : Type*} [CommRing A] [IsLocalRing A] [Monoid G] [AddCommGroup V] [Module A V]
  [Module.Free A V] [Module.Finite A V] {ρ : Representation A G V}

/-- **Residual absolute irreducibility spans the endomorphisms.** If the reduction of `ρ` to the
residue field is absolutely irreducible, then the operators `ρ g` span `End_A(V)` over the local
ring `A` (Nakayama's lemma). -/
theorem span_range_eq_top_of_isAbsolutelyIrreducible_baseChange
    (h : (ρ.baseChange (ResidueField A)).IsAbsolutelyIrreducible) :
    Submodule.span A (Set.range ρ) = ⊤ := by
  -- Reduce to the image in `κ ⊗_A End_A(V)`, which is identified with `End_κ(κ ⊗_A V)`.
  rw [← map_tensorProduct_mk_eq_top, Submodule.map_span, ← Set.range_comp,
    ← Submodule.restrictScalars_span A (ResidueField A) residue_surjective,
    Submodule.restrictScalars_eq_top_iff]
  let e := (LinearMap.isBaseChange_baseChangeHom A (ResidueField A) V V).equiv
  have he : ∀ g, e.symm ((ρ.baseChange (ResidueField A)) g) = 1 ⊗ₜ ρ g := fun g ↦ by
    rw [LinearEquiv.symm_apply_eq, IsBaseChange.equiv_tmul, one_smul, baseChange_apply,
      LinearMap.baseChangeHom_apply]
  have hrange : (TensorProduct.mk A (ResidueField A) (Module.End A V) 1) ∘ ρ =
      e.symm ∘ ρ.baseChange (ResidueField A) := funext fun g ↦ (he g).symm
  have key := Submodule.map_span e.symm.toLinearMap (Set.range (ρ.baseChange (ResidueField A)))
  rw [h.span_range_eq_top, Submodule.map_top, LinearEquiv.range] at key
  rw [hrange, Set.range_comp]
  exact key.symm

/-- **Endomorphisms commuting with a residually absolutely irreducible representation are
scalars.** If the reduction of `ρ` to the residue field of the local ring `A` is absolutely
irreducible, every intertwining endomorphism of `ρ` is multiplication by an element of `A`. -/
theorem algebraMap_intertwiningMap_surjective_of_isAbsolutelyIrreducible_baseChange
    (h : (ρ.baseChange (ResidueField A)).IsAbsolutelyIrreducible) :
    Function.Surjective (algebraMap A (IntertwiningMap ρ ρ)) := by
  intro f
  obtain ⟨a, ha⟩ := exists_smul_eq_of_commute_of_span_range_eq_top
    (span_range_eq_top_of_isAbsolutelyIrreducible_baseChange h) (f := f.toLinearMap)
    fun g ↦ f.isIntertwining' g
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)⟩
  simpa using congr($ha v)

end Representation
