/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.LaurentSeries
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Multiplication by Laurent series as a topologically nilpotent endomorphism

Let `V` be a module over a commutative ring `R`. Multiplication by a Laurent series `f` is a
continuous endomorphism of `V((t)) = HahnModule ℤ R V`. It is topologically nilpotent if `f` has no
terms of degree less than `1`. In particular multiplication by `t` is a topologically nilpotent
automorphism, and the action of `R((t))` on `V((t))` is the one it induces. Its inverse,
multiplication by `t⁻¹`, is not topologically nilpotent unless `V` is zero.

## Main definitions

* `HahnModule.smulCLM R V`: the action of `R((t))` on `V((t))` by continuous endomorphisms.

## Main results

* `HahnModule.isTopologicallyNilpotent_smulCLM`: series of positive order act by topologically
  nilpotent endomorphisms.
* `HahnModule.isUnit_smulCLM_single`: the monomials `tⁿ` act by topological automorphisms.
* `HahnModule.not_isTopologicallyNilpotent_smulCLM_single_neg_one`: `t⁻¹` does not act by a
  topologically nilpotent endomorphism.
* `HahnModule.laurentSeriesModule_smulCLM`: the `R((t))`-module structure induced by
  multiplication by `t` is the given one.
-/

public section

open ContinuousLinearMap Filter Topology TauCeti.HahnModule
open scoped LaurentSeries

namespace HahnModule

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- The action of Laurent series on `V((t)) = HahnModule ℤ R V` by continuous endomorphisms. -/
noncomputable def smulCLM : R⸨X⸩ →+* (HahnModule ℤ R V →L[R] HahnModule ℤ R V) where
  toFun f :=
    { toFun g := f • g
      map_add' := smul_add f
      map_smul' r g := smul_comm f r g
      cont := continuous_const_smul f }
  map_one' := by ext1 g; simp
  map_mul' f f' := by ext1 g; simp [mul_smul]
  map_zero' := by ext1 g; simp
  map_add' f f' := by ext1 g; simp [_root_.add_smul]

variable {R V}

@[simp]
theorem smulCLM_apply (f : R⸨X⸩) (g : HahnModule ℤ R V) : smulCLM R V f g = f • g :=
  (rfl)

/-- A Laurent series without terms of degree less than `1` acts on `V((t))` by a topologically
nilpotent endomorphism. -/
theorem isTopologicallyNilpotent_smulCLM {f : R⸨X⸩} (hf : f ∈ TauCeti.LaurentSeries.lattice R R 1) :
    (smulCLM R V f).IsTopologicallyNilpotent := by
  have hpow (n : ℕ) : f ^ n ∈ TauCeti.LaurentSeries.lattice R R n := by
    induction n with
    | zero => simpa using TauCeti.LaurentSeries.coe_powerSeries_mem_lattice_zero (R := R) 1
    | succ n ih => simpa [pow_succ] using TauCeti.LaurentSeries.mul_mem_lattice ih hf
  refine isTopologicallyNilpotent_iff.mpr fun g ↦
    (hasBasis_nhds_zero_lattice R V).tendsto_right_iff.mpr fun a _ ↦ ?_
  -- The lattice `U_b(V)` with `b = ord g` is a neighbourhood of `g`, and `fⁿ U_b(V) ⊆ U_(n+b)(V)`.
  filter_upwards [(eventually_ge_atTop (a - ((of R).symm g).order).toNat).prod_mk
    ((isOpen_lattice R V _).mem_nhds (mem_lattice_order R V g))] with p hp
  rw [← map_pow, smulCLM_apply]
  exact lattice_antitone R V (by omega) (smul_mem_lattice (hpow p.1) hp.2)

/-- Multiplication by `t` on `V((t))` is topologically nilpotent. -/
theorem isTopologicallyNilpotent_smulCLM_single_one :
    (smulCLM R V (HahnSeries.single 1 1)).IsTopologicallyNilpotent :=
  isTopologicallyNilpotent_smulCLM (TauCeti.LaurentSeries.single_mem_lattice le_rfl 1)

/-- Multiplication by `tⁿ` on `V((t))` is a topological automorphism, for every integer `n`. -/
theorem isUnit_smulCLM_single (n : ℤ) : IsUnit (smulCLM R V (HahnSeries.single n 1)) := by
  rw [← TauCeti.LaurentSeries.val_unitX_zpow]
  exact (Units.isUnit _).map _

/-- Multiplication by `tⁿ` on `V((t))` is bijective, for every integer `n`. -/
theorem bijective_smulCLM_single (n : ℤ) :
    Function.Bijective (smulCLM R V (HahnSeries.single n 1)) :=
  (ContinuousLinearEquiv.unitsEquiv R _ (isUnit_smulCLM_single n).unit).bijective

/-- Multiplication by `t⁻¹` on `V((t))` is not topologically nilpotent if `V` is nonzero. -/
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
    continuous_of_symm_smul fun _ ↦ rfl).symm

end HahnModule
