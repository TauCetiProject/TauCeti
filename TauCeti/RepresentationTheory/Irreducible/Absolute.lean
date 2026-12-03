/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.End
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute irreducibility of representations

`Representation.IsAbsolutelyIrreducible` expresses absolute irreducibility by Burnside's
span criterion, avoiding extension of scalars. In finite dimension, the criterion is equivalent
to irreducibility after extending scalars to an algebraic closure, an equivalence not proved here.
`Representation.isAbsolutelyIrreducible_of_finrank_eq_one` shows that every representation
on a one-dimensional space is absolutely irreducible.
`Representation.exists_smul_eq_of_commute_of_span_range_eq_top` uses the center of
`Module.End` to show that every endomorphism commuting with an action spanning `Module.End`
is scalar.

## References

* J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(ℚ-bar/ℚ)*,
  Duke Math. J. 54 (1987), 179–230, §1.1, p. 180.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), 801–896, §4, p. 812.
-/

public section

namespace Representation

section Field

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- A representation `ρ` over a field is absolutely irreducible in Burnside's formulation if
`V` is nonzero and finite-dimensional, and the linear span of the image of `ρ` is all of
`Module.End k V` (Serre 1987, §1.1, p. 180). -/
structure IsAbsolutelyIrreducible (ρ : Representation k G V) : Prop where
  /-- Positive `Module.finrank` excludes both the zero space and infinite-dimensional spaces. -/
  finrank_pos : 0 < Module.finrank k V
  /-- The operators `ρ g` span `Module.End k V`. -/
  span_range_eq_top : Submodule.span k (Set.range ρ) = ⊤

/-- Absolute irreducibility is equivalent to positive `Module.finrank` and full image span. This is
intentionally not a simp lemma, so `simp` preserves the abstraction of `IsAbsolutelyIrreducible`. -/
-- Keep this out of the simp set: rewriting the predicate loses its abstraction.
theorem isAbsolutelyIrreducible_iff {ρ : Representation k G V} :
    ρ.IsAbsolutelyIrreducible ↔
      0 < Module.finrank k V ∧ Submodule.span k (Set.range ρ) = ⊤ :=
  ⟨fun h => ⟨h.finrank_pos, h.span_range_eq_top⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A representation on a one-dimensional vector space `V` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_finrank_eq_one (ρ : Representation k G V)
    (h : Module.finrank k V = 1) : ρ.IsAbsolutelyIrreducible := by
  have hpos : 0 < Module.finrank k V := h.symm ▸ Nat.zero_lt_one
  have hspan : Submodule.span k (Set.range ρ) = ⊤ := span_range_eq_top_of_finrank_eq_one ρ h
  exact isAbsolutelyIrreducible_iff.mpr ⟨hpos, hspan⟩

/-- An absolutely irreducible representation `ρ` is irreducible. -/
theorem IsAbsolutelyIrreducible.isIrreducible {ρ : Representation k G V}
    (hρ : ρ.IsAbsolutelyIrreducible) : ρ.IsIrreducible := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hρ.finrank_pos
  have hsurj : Function.Surjective ρ.asAlgebraHom := by
    rw [← AlgHom.range_eq_top, ← Algebra.toSubmodule_eq_top, toSubmodule_range_asAlgebraHom]
    exact hρ.span_range_eq_top
  exact isIrreducible_of_asAlgebraHom_surjective ρ hsurj

end Field

/-- If `Module.End k V` is a central `k`-algebra (for example, when `V` is free), an
endomorphism `f` commuting with a representation `ρ` whose image spans `Module.End k V` is a
scalar multiple of the identity. -/
theorem exists_smul_eq_of_commute_of_span_range_eq_top
    {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
    [Algebra.IsCentral k (Module.End k V)] {ρ : Representation k G V}
    (hρ : Submodule.span k (Set.range ρ) = ⊤) {f : Module.End k V}
    (hf : ∀ g, Commute f (ρ g)) :
    ∃ c : k, c • (1 : Module.End k V) = f := by
  have hcomm : ∀ T ∈ Submodule.span k (Set.range ρ), Commute T f := by
    apply Commute.span_left
    rintro T ⟨g, hg⟩
    exact hg ▸ (hf g).symm
  have hcenter : f ∈ Subalgebra.center k (Module.End k V) :=
    Subalgebra.mem_center_iff.mpr fun T => (hcomm T (hρ ▸ Submodule.mem_top)).eq
  obtain ⟨c, rfl⟩ := (Algebra.IsCentral.mem_center_iff k).mp hcenter
  exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩

end Representation
