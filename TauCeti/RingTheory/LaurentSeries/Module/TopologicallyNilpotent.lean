/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.ScalarAction
public import TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.LaurentSeries

/-!
# Multiplication by Laurent series as a topologically nilpotent endomorphism

Let `V` be a module over a commutative ring `R`. Multiplication by a Laurent series `f` is a
continuous endomorphism `HahnModule.smulCLM R V f` of `V((t)) = HahnModule ℤ R V`. It is
topologically nilpotent if `f` has no terms of degree less than `1`. In particular multiplication by
`t` is a topologically nilpotent automorphism, and the action of `R((t))` on `V((t))` is the one it
induces. Its inverse, multiplication by `t⁻¹`, is not topologically nilpotent unless `V` is zero.

## Main results

* `HahnModule.isTopologicallyNilpotent_smulCLM`: series of positive order act by topologically
  nilpotent endomorphisms.
* `HahnModule.not_isTopologicallyNilpotent_smulCLM_single_neg_one`: `t⁻¹` does not act by a
  topologically nilpotent endomorphism.
* `HahnModule.laurentSeriesModule_smulCLM`: the `R((t))`-module structure induced by
  multiplication by `t` is the given one.
-/

public section

open ContinuousLinearMap Filter Topology TauCeti.HahnModule
open scoped LaurentSeries

namespace HahnModule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A Laurent series without terms of degree less than `1` acts on `V((t))` by a topologically
nilpotent endomorphism. -/
theorem isTopologicallyNilpotent_smulCLM {f : R⸨X⸩} (hf : f ∈ TauCeti.LaurentSeries.lattice R R 1) :
    (smulCLM R V f).IsTopologicallyNilpotent := by
  have hpow (n : ℕ) : f ^ n ∈ TauCeti.LaurentSeries.lattice R R n := by
    rw [TauCeti.LaurentSeries.mem_lattice_iff_le_orderTop] at hf ⊢
    simpa using (nsmul_le_nsmul_right hf n).trans HahnSeries.orderTop_nsmul_le_orderTop_pow
  refine isTopologicallyNilpotent_iff.mpr fun g ↦
    (hasBasis_nhds_zero_lattice R V).tendsto_right_iff.mpr fun a _ ↦ ?_
  -- The lattice `U_b(V)` with `b = ord g` is a neighbourhood of `g`, and `fⁿ U_b(V) ⊆ U_(n+b)(V)`.
  filter_upwards [(eventually_ge_atTop (a - ((of R).symm g).order).toNat).prod_mk
    ((isOpen_lattice R V _).mem_nhds (mem_lattice_order R V g))] with p hp
  rw [← map_pow, smulCLM_apply]
  exact lattice_antitone R V (by omega) (smul_mem_lattice (hpow p.1) hp.2)

/-- Multiplication by `t` on `V((t))` is topologically nilpotent. -/
@[simp]
theorem isTopologicallyNilpotent_smulCLM_single_one :
    (smulCLM R V (HahnSeries.single 1 1)).IsTopologicallyNilpotent :=
  isTopologicallyNilpotent_smulCLM (TauCeti.LaurentSeries.single_mem_lattice le_rfl 1)

/-- Multiplication by `t⁻¹` on `V((t))` is not topologically nilpotent if `V` is nonzero. -/
@[simp]
theorem not_isTopologicallyNilpotent_smulCLM_single_neg_one [Nontrivial V] :
    ¬ (smulCLM R V (HahnSeries.single (-1) 1)).IsTopologicallyNilpotent := fun h ↦
  have : Nontrivial (HahnModule ℤ R V) := (of R).symm.nontrivial
  not_subsingleton (HahnModule ℤ R V) <|
    isTopologicallyNilpotent_smulCLM_single_one.subsingleton_of_mul_eq_one h (by simp [← map_mul])

variable (R V) in
/-- The `R((t))`-module structure on `V((t))` induced by the topologically nilpotent automorphism
given by multiplication by `t` is the original one. -/
theorem laurentSeriesModule_smulCLM :
    (isTopologicallyNilpotent_smulCLM_single_one (R := R) (V := V)).laurentSeriesModule
      (bijective_smulCLM_single 1) = (inferInstance : Module R⸨X⸩ (HahnModule ℤ R V)) :=
  (isTopologicallyNilpotent_smulCLM_single_one.eq_laurentSeriesModule (bijective_smulCLM_single 1)
    (fun _ ↦ continuous_of_symm_smul.comp (.prodMk_left _))
    fun _ ↦ (smulCLM_apply _ _).symm).symm

end HahnModule
