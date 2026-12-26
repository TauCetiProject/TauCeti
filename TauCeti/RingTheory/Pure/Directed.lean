/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Pure.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.Flat.FiniteSubset
import TauCeti.LinearAlgebra.TensorProduct.Directed
import TauCeti.RingTheory.Flat.LocalCriterion

/-!
# Purity on directed exhaustions

A map between two directed unions is pure if a cofinal family of restrictions is pure.
For restrictions from finite modules to flat modules it suffices to check injectivity
on closed fibres. The transition maps need not themselves be pure.
In the closed fibre criterion, the flat stages are cofinal in the target. Thus
`Module.Flat.of_directed` gives flatness of the target, and purity gives flatness of
the source and cokernel.
-/

public section

namespace LinearMap

variable {R M N ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Purity of a map from a finite module to a flat module can be tested on closed fibres. -/
theorem isPure_iff_forall_injective_lTensor_residueField [Module.Finite R M] [Module.Flat R N]
    (f : M →ₗ[R] N) :
    f.IsPure ↔ ∀ (I : Ideal R) [I.IsMaximal], Function.Injective (f.lTensor I.ResidueField) := by
  refine ⟨fun h I _ ↦ h.lTensor_injective _, fun h ↦ ?_⟩
  have := f.flat_quotient_range_of_forall_lTensor_residueField_injective h
  exact isPure_of_exact_of_flat (f.injective_of_forall_lTensor_residueField_injective h)
    f.exact_map_mkQ_range (range f).mkQ_surjective

variable [Nonempty ι] [Nonempty κ] (f : M →ₗ[R] N)
  (P : ι → Submodule R M) (Q : κ → Submodule R N)
  (hp : Directed (· ≤ ·) P) (hq : Directed (· ≤ ·) Q)
  (hP : ⨆ i, P i = ⊤) (hQ : ⨆ j, Q j = ⊤)

include hp hq hP hQ in
/-- Cofinal pure restrictions between two directed exhaustions give a pure map. -/
theorem isPure_of_directed
    (h : ∀ i j, ∃ (k : ι) (l : κ) (e : P k ≤ (Q l).comap f),
      P i ≤ P k ∧ Q j ≤ Q l ∧ (f.restrict e).IsPure) : f.IsPure := by
  rw [isPure_iff]
  intro A _ _
  apply f.lTensor_injective_of_directed P Q hp hq hP hQ
  intro i j
  obtain ⟨k, l, e, hik, hjl, he⟩ := h i j
  exact ⟨k, l, e, hik, hjl, he.lTensor_injective A⟩

include hp hq hP hQ in
/-- To prove purity it suffices to exhaust the map by restrictions from finite modules to
flat modules that are injective on all closed fibres. Finiteness and flatness are needed
only for the chosen pairs of stages. -/
theorem isPure_of_directed_of_forall_injective_lTensor_residueField
    (h : ∀ i j, ∃ (k : ι) (l : κ) (e : P k ≤ (Q l).comap f),
      P i ≤ P k ∧ Q j ≤ Q l ∧ Module.Finite R (P k) ∧ Module.Flat R (Q l) ∧
        ∀ (I : Ideal R) [I.IsMaximal], Function.Injective ((f.restrict e).lTensor I.ResidueField)) :
    f.IsPure := by
  apply f.isPure_of_directed P Q hp hq hP hQ
  intro i j
  obtain ⟨k, l, e, hik, hjl, hfin, hflat, he⟩ := h i j
  exact ⟨k, l, e, hik, hjl, (isPure_iff_forall_injective_lTensor_residueField _).mpr he⟩

end LinearMap
