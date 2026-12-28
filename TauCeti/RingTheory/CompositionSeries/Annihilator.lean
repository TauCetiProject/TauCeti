/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.CompositionSeries.Multiplicity.Basic

/-!
# Annihilators of composition factors

A composition factor of a module `M` is a subquotient of `M`, so every element of the ring that
annihilates `M` annihilates it. Applied to `a - 1`, this says that an element `a` acting on `M` as
the identity acts as the identity on every composition factor.

## Main results

* `TauCeti.annihilator_le_annihilator_of_jordanHolderMultiplicity_ne_zero`: if `[M : S] ≠ 0`, the
  annihilator of `M` is contained in that of `S`.
* `TauCeti.smul_eq_self_of_jordanHolderMultiplicity_ne_zero`: if `[M : S] ≠ 0` and `a` acts on `M`
  as the identity, it acts on `S` as the identity.
-/

public section

namespace TauCeti

variable {R M S : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
  [AddCommGroup S] [Module R S]

/-- **The annihilator of a module annihilates its composition factors.** -/
theorem annihilator_le_annihilator_of_jordanHolderMultiplicity_ne_zero
    (h : jordanHolderMultiplicity R M S ≠ 0) :
    Module.annihilator R M ≤ Module.annihilator R S := by
  obtain ⟨N, P, -, ⟨e⟩⟩ := exists_linearEquiv_subquotient_of_jordanHolderMultiplicity_ne_zero h
  exact (N.subtype.annihilator_le_of_injective N.injective_subtype).trans <|
    (P.mkQ.annihilator_le_of_surjective P.mkQ_surjective).trans e.annihilator_eq.le

/-- **An element that acts on a module as the identity acts as the identity on its composition
factors.** -/
theorem smul_eq_self_of_jordanHolderMultiplicity_ne_zero {a : R}
    (h : jordanHolderMultiplicity R M S ≠ 0) (ha : ∀ m : M, a • m = m) (s : S) : a • s = s := by
  have hmem : a - 1 ∈ Module.annihilator R S :=
    annihilator_le_annihilator_of_jordanHolderMultiplicity_ne_zero h <|
      Module.mem_annihilator.2 fun m ↦ by rw [sub_smul, one_smul, ha, sub_self]
  simpa [sub_smul, sub_eq_zero] using Module.mem_annihilator.1 hmem s

end TauCeti
