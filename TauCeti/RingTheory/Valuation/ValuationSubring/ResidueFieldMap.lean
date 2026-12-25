/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The residue-field map of a pulled-back valuation subring

Let `A` be a valuation subring of a field `K` and `f : k →+* K` a homomorphism of fields. The
inclusion `A.comap f → A` given by `f` is a local homomorphism
(`ValuationSubring.isLocalHom_restrict`), so it induces a map `κ(A.comap f) → κ(A)` of residue
fields.

## Main definitions and results

* `ValuationSubring.residueFieldMapComap`: the map `κ(A.comap f) → κ(A)` of residue fields
  induced by `f`.
* `ValuationSubring.residueFieldMapComap_residue`: it sends the residue of `a` to the residue of
  `f a`.
* `ValuationSubring.isFormallyReal_residueField_comap`: if `κ(A)` is formally real, then so is
  `κ(A.comap f)`.
-/

public section

open IsLocalRing

namespace ValuationSubring

variable {K k : Type*} [Field K] [Field k] (A : ValuationSubring K)

/-- The map `κ(A.comap f) → κ(A)` of residue fields induced by a ring homomorphism `f : k →+* K`:
the inclusion `A.comap f → A` given by `f` is a local homomorphism
(`ValuationSubring.isLocalHom_restrict`). -/
noncomputable def residueFieldMapComap (f : k →+* K) :
    ResidueField (A.comap f) →+* ResidueField A :=
  haveI := A.isLocalHom_restrict f rfl
  ResidueField.map (f.restrict (A.comap f) A fun _ ↦ mem_comap.mp)

/-- The map `κ(A.comap f) → κ(A)` sends the residue of `a` to the residue of `f a`. -/
@[simp]
theorem residueFieldMapComap_residue (f : k →+* K) (a : A.comap f) :
    A.residueFieldMapComap f (residue (A.comap f) a) =
      residue A ⟨f a, mem_comap.mp a.property⟩ := by
  have := A.isLocalHom_restrict f rfl
  rw [residueFieldMapComap, ResidueField.map_residue]
  exact congrArg (residue A) (Subtype.ext (RingHom.coe_restrict_apply ..))

/-- If the residue field of `A` is formally real, then so is that of `A.comap f`. -/
instance isFormallyReal_residueField_comap (f : k →+* K) [IsFormallyReal (ResidueField A)] :
    IsFormallyReal (ResidueField (A.comap f)) :=
  .of_injective (A.residueFieldMapComap f) (RingHom.injective _)

end ValuationSubring
