/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.TateAlgebra
import TauCeti.Analysis.Normed.Ring.IsBounded
import TauCeti.RingTheory.PowerSeries.Restricted.EvalAt
import TauCeti.RingTheory.PowerSeries.TateAlgebra.EvalAt
import TauCeti.RingTheory.Robba.Evaluation
import TauCeti.RingTheory.Robba.OpenDisc

/-!
# The maximum modulus principle for one-variable restricted power series

Let `L` be a complete ultrametric normed field and `f` a power series over `L` which converges on
the closed disc of radius `‖c‖`, for a nonzero `c ∈ L`. If the residue field of `L` is infinite, the
Gauss norm of `f` at the radius `‖c‖` is attained by `|f|` at a point of the circle of radius `‖c‖`
in `L` itself, with no extension of the field.

So the Gauss norm is the supremum norm over the `L`-valued points. This applies to algebraically
closed `L`, whose residue field is infinite.

## Main results

* `PowerSeries.IsRestricted.exists_norm_evalAt_eq_norm`: the Gauss norm is attained on the circle.
* `PowerSeries.IsRestricted.norm_eq_iSup_norm_continuousAlgHom`: the Gauss norm is the supremum of
  the norms of the values at the continuous `L`-algebra homomorphisms to `L`.

## References

* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*, Grundlehren 261, §5.1.4.
-/

public section

open scoped NormedField Valued

namespace PowerSeries.IsRestricted

/-- **The maximum modulus principle**: over a complete ultrametric field `L` with infinite residue
field, the Gauss norm at a radius `r = ‖c‖`, with `c ∈ L`, of a series restricted there is the norm
of its value at some point of `L` of norm `r`. -/
theorem exists_norm_evalAt_eq_norm {L : Type*} [NormedField L] [IsUltrametricDist L]
    [Infinite 𝓀[L]] [CompleteSpace L] {r : ℝ} [Fact (0 < r)] {c : L} (hc : ‖c‖ = r)
    (f : IsRestricted.subring (R := L) r) :
    ∃ z : L, ‖z‖ = r ∧ ‖(f : PowerSeries L).evalAt z‖ = ‖f‖ := by
  subst hc
  obtain ⟨z, hz, h⟩ := (TauCeti.laurentConvergesAt_coeff_coe_iff_isRestricted.mpr
    f.property).exists_norm_laurentSeriesEval_eq
  rw [TauCeti.laurentSeriesEval_coeff_coe, TauCeti.laurentGaussNorm_coeff_coe,
    ← TauCeti.PowerSeries.norm_eq_gaussNorm] at h
  exact ⟨z, hz, h⟩

/-- **The Gauss norm is the supremum norm over the points**: over a complete nonarchimedean field
`L` with infinite residue field, for instance an algebraically closed one, the Gauss norm at a
radius `r = ‖c‖`, with `c ∈ L`, of a series `f` restricted there is the supremum of `‖φ f‖` over the
continuous `L`-algebra homomorphisms `φ` to `L`. -/
theorem norm_eq_iSup_norm_continuousAlgHom {L : Type*} [NontriviallyNormedField L]
    [IsUltrametricDist L] [Infinite 𝓀[L]] [CompleteSpace L] {r : ℝ} [Fact (0 < r)] {c : L}
    (hc : ‖c‖ = r) (f : IsRestricted.subring (R := L) r) :
    ‖f‖ = ⨆ φ : IsRestricted.subring (R := L) r →A[L] L, ‖φ f‖ := by
  have hle (φ : IsRestricted.subring (R := L) r →A[L] L) : ‖φ f‖ ≤ ‖f‖ :=
    φ.norm_apply_le_of_isPowMul (fun x n _ ↦ norm_pow x n) f
  refine le_antisymm ?_ (Real.iSup_le hle (norm_nonneg f))
  obtain ⟨z, hz, h⟩ := exists_norm_evalAt_eq_norm hc f
  rw [← h, ← evalAtContinuousAlgHom_apply (R := L) hz.le]
  exact le_ciSup (f := fun φ : IsRestricted.subring (R := L) r →A[L] L ↦ ‖φ f‖)
    ⟨‖f‖, by rintro _ ⟨φ, rfl⟩; exact hle φ⟩ _

end PowerSeries.IsRestricted
