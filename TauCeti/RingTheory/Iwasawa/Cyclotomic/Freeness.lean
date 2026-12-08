/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Iwasawa.FiniteSubmodules
import TauCeti.Algebra.Module.Torsion.Jacobson
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.Delta
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Jacobson

/-!
# Freeness of cyclotomic torsion

For a finitely generated module over `O⟦X⟧`, where `O` is a complete discrete valuation ring with
finite residue field of characteristic `p`, the kernel of `ωₙ = (1 + X) ^ (p ^ n) - 1` is `O`-free
exactly when the module has no nonzero finite submodules. Thus projective dimension at most one
can be detected at any single cyclotomic level, including level zero.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, (5.3.19).
-/

public section

open CategoryTheory IsLocalRing PowerSeries Submodule

namespace TauCeti.Iwasawa

universe u v

variable {O : Type u} {M : Type v} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (ResidueField O)]
  [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
  [Module.Finite O⟦X⟧ M] (p : ℕ)

/-- At each level, the cyclotomic kernel is free over the coefficient ring if and only if the
Iwasawa module has no nonzero finite submodule. -/
theorem free_torsionBy_one_add_X_pow_sub_one_iff [IsAdicComplete (maximalIdeal O) O]
    [CharP (ResidueField O) p] (n : ℕ) :
    Module.Free O (torsionBy O⟦X⟧ M ((1 + X) ^ p ^ n - 1)) ↔
      ∀ N : Submodule O⟦X⟧ M, Finite N → N = ⊥ := by
  have : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField O) p⟩
  have hp : (p : O) ∈ maximalIdeal O := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero (ResidueField O) p
  have : Module.Finite O (deltaSubmodule p O M) := finite_deltaSubmodule p O M hp
  have hle := torsionBy_le_deltaSubmodule p O M n
  have : Module.Finite O (torsionBy O⟦X⟧ M ((1 + X) ^ p ^ n - 1)) :=
    Module.Finite.of_injective ((Submodule.inclusion hle).restrictScalars O)
      (Submodule.inclusion_injective hle)
  exact free_torsionBy_iff_forall_finite_eq_bot
    (PowerSeries.mem_jacobson_iff.mpr (by simp))

/-- Projective dimension at most one is equivalent to freeness over `O` of the cyclotomic
kernel at some level. The forward implication uses level zero and holds over an incomplete
coefficient ring as well. -/
theorem hasProjectiveDimensionLE_one_iff_exists_free_torsionBy_one_add_X_pow_sub_one
    [Small.{v} (O⟦X⟧)] :
    HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1 ↔
      ∃ n : ℕ, Module.Free O (torsionBy O⟦X⟧ M ((1 + X) ^ p ^ n - 1)) := by
  rw [hasProjectiveDimensionLE_one_iff_forall_finite_eq_bot]
  constructor
  · intro h
    refine ⟨0, ?_⟩
    have : Module.Finite O (O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧)}) :=
      Module.Finite.of_injective (quotientSpanXAlgEquiv O O).toLinearMap
        (quotientSpanXAlgEquiv O O).injective
    have hX : Module.IsTorsionBy O⟦X⟧ (torsionBy O⟦X⟧ M X) X := fun x ↦
      Subtype.ext ((mem_torsionBy_iff _ _).mp x.property)
    have := hX.finite_of_finite_quotient (A := O)
    have hfree : Module.Free O (torsionBy O⟦X⟧ M X) :=
      (free_torsionBy_iff_forall_finite_eq_bot (a := X)
        (PowerSeries.mem_jacobson_iff.mpr (by simp))).mpr h
    have hlevel : (1 + X : O⟦X⟧) ^ p ^ (0 : ℕ) - 1 = X := by simp
    exact hlevel.symm ▸ hfree
  · rintro ⟨n, hn⟩
    exact forall_finite_eq_bot_of_isTorsionFree_torsionBy (R := O)
      (a := (1 + X) ^ p ^ n - 1)
      (PowerSeries.mem_jacobson_iff.mpr (by simp))

end TauCeti.Iwasawa
