/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Syntomic.StandardSyntomic
public import TauCeti.RingTheory.CohenMacaulay.Flat
public import TauCeti.RingTheory.CohenMacaulay.Presentation
import Mathlib.Algebra.Algebra.Shrink

/-!
# Cohen–Macaulay standard syntomic algebras

A standard syntomic algebra over a field is a global complete intersection, so its local
rings are Cohen–Macaulay by the presentation criterion in
`TauCeti.RingTheory.CohenMacaulay.Presentation`.

This supplies the fibrewise Cohen–Macaulay input for duality of syntomic curves, in particular
nodal curves. No reducedness or smoothness of the complete intersection is assumed.

Since a standard syntomic algebra is flat and its fibres are standard syntomic over the residue
fields, a standard syntomic algebra over a Cohen–Macaulay ring is again a Cohen–Macaulay ring
(`TauCeti.Ring.IsCohenMacaulay.of_flat`).

## References

* The Stacks Project, Section 10.135, *Local complete intersections* (Tag 00S8).
* H. Matsumura, *Commutative Ring Theory*, Corollary of Theorem 23.3.
-/

public section

open scoped TensorProduct

universe u v

namespace TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
    [hA : IsStandardSyntomicOfRelativeDimension n k A]

include hA in
/-- Standard syntomic algebras over a field have Cohen–Macaulay local rings, without a
reducedness assumption. In particular this applies to the algebras of affine charts of
syntomic fibres. -/
theorem isCohenMacaulay_localization (p : Ideal A) [p.IsPrime] :
    Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  classical
  obtain ⟨ι, σ, _, _, P, hP⟩ := hA.exists_presentation
  have hdim : P.dimension = n := by
    rw [_root_.Algebra.Presentation.dimension, hP, Nat.add_sub_cancel]
  apply P.isCohenMacaulay_localization (by omega)
  rw [hdim]
  exact ringKrullDim_le_of_field n k A

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [h : IsStandardSyntomicOfRelativeDimension n R S]

include h in
/-- A standard syntomic algebra over a Cohen–Macaulay ring is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay [Ring.IsCohenMacaulay R] : Ring.IsCohenMacaulay S := by
  have := h.finitePresentation
  -- The criterion for flat algebras needs both rings in the same universe.
  have : Small.{u} S := _root_.Algebra.FiniteType.small (R := R)
  let e : Shrink.{u} S ≃ₐ[R] S := Shrink.algEquiv R S
  have h' : IsStandardSyntomicOfRelativeDimension n R (Shrink.{u} S) := .of_algEquiv e.symm
  have := h'.flat
  have := h'.finitePresentation
  have : IsNoetherianRing (Shrink.{u} S) := _root_.Algebra.FiniteType.isNoetherianRing R _
  suffices Ring.IsCohenMacaulay (Shrink.{u} S) from e.toRingEquiv.isCohenMacaulay
  refine .of_flat (R := R) fun p _ ↦ ?_
  have := (inferInstance : IsStandardSyntomicOfRelativeDimension n p.ResidueField
    (p.Fiber (Shrink.{u} S))).finitePresentation
  have : IsNoetherianRing (p.Fiber (Shrink.{u} S)) :=
    _root_.Algebra.FiniteType.isNoetherianRing p.ResidueField _
  exact ⟨isCohenMacaulay_localization (n := n) (k := p.ResidueField)⟩

end TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension
