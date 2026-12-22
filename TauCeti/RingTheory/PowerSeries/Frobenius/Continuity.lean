/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm
public import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.Topology.Algebra.Algebra.Norm
import TauCeti.Topology.Algebra.Group.Units

/-!
# Continuity of Frobenius substitution and its norm

In the coefficient topology, substitution by `(1 + X)^p - 1` is continuous
and its composition with a continuous evaluation into a Hausdorff ring is
determined on constants and `1 + X`. For compact Hausdorff coefficients the norm is
continuous for every natural exponent, even when the Frobenius algebra has no finite basis.
If the inverse coefficient automorphism is continuous, the corrected norm is
continuous on units and its fixed subgroup is compact.
-/

public section

namespace PowerSeries

open scoped WithPiTopology

variable {R : Type*} [CommRing R] (p : ℕ)

section Substitution

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- Substitution by `(1 + X)^p - 1` is continuous in the coefficient topology. -/
theorem continuous_frobeniusSubst :
    Continuous (frobeniusSubst R p) := by
  rw [funext (frobeniusSubst_apply (R := R) p)]
  exact continuous_id.powerSeries_subst continuous_const fun _ ↦ by simp

/-- A continuous evaluation at a division point restricts on Frobenius scalars
to evaluation at its image under multiplication by p. -/
theorem map_frobeniusSubst_eq_of_continuous
    {B : Type*} [Ring B] [TopologicalSpace B] [T2Space B]
    {t g : R⟦X⟧ →+* B} (ht : Continuous t) (hg : Continuous g)
    (hc : ∀ a, t (C a) = g (C a)) (hx : t (1 + X) ^ p = g (1 + X)) (a : R⟦X⟧) :
    t (frobeniusSubst R p a) = g a := by
  refine DFunLike.congr_fun (ringHom_ext
    (φ := t.comp (frobeniusSubst R p).toRingHom) (ψ := g)
    (ht.comp (continuous_frobeniusSubst p)) hg ?_ ?_) a
  · intro c
    simp [hc]
  · simpa using congrArg (fun x : B ↦ x - 1) hx

/-- Continuity of the norm for coefficientwise convergence. -/
theorem continuous_norm_frobeniusAlgebra [CompactSpace R] [T2Space R] :
    Continuous (@Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)) := by
  -- Use the scalar action through Frobenius throughout, including for finiteness.
  let := frobeniusAlgebra R p
  let := Algebra.toModule (R := R⟦X⟧) (A := R⟦X⟧)
  have := continuousSMul_of_algebraMap R⟦X⟧ R⟦X⟧ (by
    rw [algebraMap_frobeniusAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact continuous_frobeniusSubst p)
  exact TauCeti.continuous_algebraNorm_of_compactSpace R⟦X⟧ R⟦X⟧

end Substitution

variable (σ : R ≃+* R) [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] [CompactSpace R]

/-- Continuity on the unit group with its usual topology. -/
theorem continuous_correctedNorm (hc : Continuous σ.symm) : Continuous (correctedNorm p σ) := by
  rw [MonoidHom.continuous_iff_continuous_val]
  simp_rw [coe_correctedNorm]
  exact (WithPiTopology.continuous_map (φ := σ.symm.toRingHom)
    (by rwa [RingEquiv.coe_toRingHom])).comp
      ((continuous_norm_frobeniusAlgebra p).comp Units.continuous_val)

/-- The fixed units form a compact subgroup when the inverse coefficient action
is continuous. -/
theorem compactSpace_twistedNormFixedUnits (hc : Continuous σ.symm) :
    CompactSpace (twistedNormFixedUnits p σ) := by
  have he : (twistedNormFixedUnits p σ : Set R⟦X⟧ˣ) = {u | correctedNorm p σ u = u} :=
    Set.ext fun _ ↦ mem_twistedNormFixedUnits p σ
  apply isCompact_iff_compactSpace.mp
  rw [he]
  exact (isClosed_eq (continuous_correctedNorm p σ hc) continuous_id).isCompact

end PowerSeries
