/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm
public import TauCeti.RingTheory.PowerSeries.Frobenius.Trace
import TauCeti.Topology.Algebra.Algebra.Norm
import TauCeti.Topology.Algebra.Group.Units

/-!
# Continuity of the Coleman norm

Using `continuous_frobeniusSubst` from `Frobenius/Trace.lean`, we compare continuous maps
on Frobenius scalars via constants and `1 + X`. Over compact Hausdorff topological coefficients
the norm is continuous for every exponent. A continuous inverse coefficient automorphism
gives continuity of the corrected norm and compactness of its fixed subgroup.
-/

public section

namespace PowerSeries
open scoped WithPiTopology
variable {R : Type*} [CommRing R] (p : ℕ) (σ : R ≃+* R)
variable [TopologicalSpace R] [IsTopologicalRing R]

/-- If continuous ring maps `t` and `g` into a Hausdorff semiring agree on constants
and satisfy `t (1 + X) ^ p = g (1 + X)`, then `t (frobeniusSubst R p a) = g a`. -/
theorem map_frobeniusSubst_eq_of_continuous_of_eqOn_C_of_one_add_X_pow
    {B : Type*} [Semiring B] [TopologicalSpace B] [T2Space B]
    {t g : R⟦X⟧ →+* B} (ht : Continuous t) (hg : Continuous g)
    (hc : ∀ a, t (C a) = g (C a)) (hx : t (1 + X) ^ p = g (1 + X)) (a : R⟦X⟧) :
    t (frobeniusSubst R p a) = g a := by
  have he : t.comp (frobeniusSubst R p).toRingHom = g := by
    refine ringHom_ext ?_ hg ?_ ?_
    · rw [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      exact ht.comp (continuous_frobeniusSubst p)
    · intro c
      simp [hc]
    · have h1 : IsAddUnit (1 : B) := by
        simpa only [map_one] using (AddGroup.isAddUnit (1 : R⟦X⟧)).map t
      apply h1.add_right_inj.mp
      have hY : t.comp (frobeniusSubst R p).toRingHom (1 + X) = g (1 + X) := by
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          frobeniusSubst_one_add_X, map_pow, hx]
      simpa only [map_add, map_one] using hY
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    DFunLike.congr_fun he a

variable [CompactSpace R] [T2Space R]

/-- Over a compact Hausdorff topological ring the norm is coefficientwise continuous. -/
theorem continuous_norm_frobeniusAlgebra :
    Continuous (@Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)) := by
  -- Use the scalar action through Frobenius throughout, including for finiteness.
  let := frobeniusAlgebra R p
  let := Algebra.toModule (R := R⟦X⟧) (A := R⟦X⟧)
  have := continuousSMul_of_algebraMap R⟦X⟧ R⟦X⟧ (by
    rw [algebraMap_frobeniusAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact continuous_frobeniusSubst p)
  exact TauCeti.continuous_algebraNorm_of_compactSpace R⟦X⟧ R⟦X⟧

/-- Over compact Hausdorff coefficients, continuous `σ.symm` gives continuous corrected norm. -/
theorem continuous_correctedNorm (hc : Continuous σ.symm) : Continuous (correctedNorm p σ) := by
  rw [MonoidHom.continuous_iff_continuous_val]
  simp_rw [coe_correctedNorm]
  exact (WithPiTopology.continuous_map (φ := σ.symm.toRingHom)
    (by rwa [RingEquiv.coe_toRingHom])).comp
      ((continuous_norm_frobeniusAlgebra p).comp Units.continuous_val)

/-- Over a compact Hausdorff topological ring the fixed units form a compact subgroup
when the inverse coefficient action is continuous. -/
theorem compactSpace_correctedNormFixedUnits (hc : Continuous σ.symm) :
    CompactSpace (correctedNormFixedUnits p σ) := by
  have he : (correctedNormFixedUnits p σ : Set R⟦X⟧ˣ) = {u | correctedNorm p σ u = u} :=
    Set.ext fun _ ↦ mem_correctedNormFixedUnits p σ
  apply isCompact_iff_compactSpace.mp
  rw [he]
  exact (isClosed_eq (continuous_correctedNorm p σ hc) continuous_id).isCompact

end PowerSeries
