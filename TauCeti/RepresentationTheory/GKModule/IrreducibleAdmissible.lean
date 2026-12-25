/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.GKModule.Irreducible
import TauCeti.RepresentationTheory.GKModule.Schur

/-!
# Irreducible admissible compatible modules

The infinite factors in a factored automorphic representation are actual modules.
For each factor we fix the compact action on the Lie algebra and the differential
of the compact inclusion. We keep the carrier, its two actions and compatibility
with this differential together. This allows the carrier to vary from place to place.

Irreducibility already implies finite generation over the Lie algebra. Admissibility
therefore suffices for the Harish-Chandra condition. To change an infinite factor it
suffices to exhibit a morphism that is nonzero on a chosen vector. Over an algebraically
closed field any automorphism used to change the identification is a unique scalar unit.
-/

public section

namespace TauCeti.GKModule

universe u

variable {k L : Type*} [NontriviallyNormedField k] [NormedAlgebra ℝ k] [LieRing L]
  [LieAlgebra k L] [Module ℝ L] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]

/-- An irreducible admissible `(L, K)`-module with the prescribed differential `ι`.
This is a representative of a local isomorphism class at an infinite place. -/
structure IrreducibleAdmissible (Ad : Representation k K L) [Ad.IsLieAction]
    (ι : GroupLieAlgebra I K →ₗ[ℝ] L) where
  /-- The carrier of the local representation. -/
  V : Type u
  [add : AddCommGroup V]
  [module : Module k V]
  [lie : LieRingModule L V]
  [lieModule : LieModule k L V]
  /-- The compact action and its compatibility with the adjoint action. -/
  rep : GKModule Ad V
  /-- The only simultaneous submodules are zero and the whole nonzero module. -/
  irreducible : rep.IsIrreducible
  /-- Each compact type occurs with finite multiplicity. -/
  admissible : rep.ρ.HasFiniteMultiplicities
  /-- Smoothness of the compact action on coefficients and its differential. -/
  compatible : rep.IsCompatible ι

namespace IrreducibleAdmissible

attribute [instance] IrreducibleAdmissible.add IrreducibleAdmissible.module
  IrreducibleAdmissible.lie IrreducibleAdmissible.lieModule

variable {Ad : Representation k K L} [Ad.IsLieAction] {ι : GroupLieAlgebra I K →ₗ[ℝ] L}
  (M : IrreducibleAdmissible Ad ι)

instance : Nontrivial M.V := M.irreducible.nontrivial

/-- Irreducibility supplies finite generation over the enveloping algebra. -/
theorem isHarishChandraModule : M.rep.IsHarishChandraModule :=
  M.irreducible.isHarishChandraModule_iff.mpr M.admissible

variable {M} {N : IrreducibleAdmissible Ad ι}

/-- A morphism between two factors is an isomorphism precisely when it is nonzero
on a single specified nonzero vector. -/
theorem bijective_iff_apply_ne_zero (q : M.rep.Hom N.rep) {v : M.V} (hv : v ≠ 0) :
    Function.Bijective q ↔ q v ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨M.irreducible.injective_of_ne_zero q h,
    N.irreducible.surjective_of_ne_zero q h⟩⟩
  rw [← map_zero q]
  exact h.1.ne hv

/-- The ambiguity in an automorphism of an infinite factor over an algebraically
closed field is exactly multiplication by a unique unit. -/
theorem existsUnique_units_smul [IsAlgClosed k] (q : M.rep.Hom M.rep)
    (hq : Function.Bijective q) : ∃! c : kˣ, ∀ v, q v = (c : k) • v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M.V)
  obtain ⟨a, ha⟩ := M.irreducible.exists_forall_apply_eq_smul M.admissible q
  have h : a ≠ 0 := by
    intro h
    exact (bijective_iff_apply_ne_zero q hv).mp hq (by rw [ha, h, zero_smul])
  refine ⟨Units.mk0 a h, ha, fun b hb ↦ Units.ext ?_⟩
  exact smul_left_injective k hv ((hb v).symm.trans (ha v))

end IrreducibleAdmissible

end TauCeti.GKModule
