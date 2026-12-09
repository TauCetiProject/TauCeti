/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
public import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# Restricted power series over a Tate ring form a Tate ring

Let `R` be an ultrametric normed commutative ring and `c > 0`. Taking constant series is a
norm-preserving ring homomorphism from `R` to the ring `PowerSeries.IsRestricted.subring c` of
series restricted at radius `c`, with its Gauss norm, so it carries multiplicative units to
multiplicative units (`TauCeti.IsNormMulUnit.map`). In particular a multiplicative
pseudo-uniformiser of `R` stays one as a constant series, and the restricted series ring is Tate
in the normed sense of `TauCeti.NormedRing.IsTate` whenever `R` is.

For instance, the Tate algebra `K⟨X⟩` over a complete nontrivially normed ultrametric field `K` is
a Banach–Tate ring, so the operator theory over Banach–Tate coefficient rings, such as coefficient
extension of operators on `C₀(I, K⟨X⟩)` along evaluation maps, applies to it.
-/

public section

namespace TauCeti.PowerSeries

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {c : ℝ} [Fact (0 < c)]

/-- Taking constant series preserves the norm. -/
@[simp]
theorem norm_algebraMap (a : R) :
    ‖algebraMap R (PowerSeries.IsRestricted.subring (R := R) c) a‖ = ‖a‖ := by
  rw [show algebraMap R (PowerSeries.IsRestricted.subring (R := R) c) a =
      ⟨PowerSeries.C a, PowerSeries.isRestricted_C c a⟩ from Subtype.ext (by simp), norm_C]

/-- Restricted power series over a Tate ring form a Tate ring: the constant series of a
multiplicative pseudo-uniformiser of `R` is a multiplicative pseudo-uniformiser. -/
instance [NormedRing.IsTate R] :
    NormedRing.IsTate (PowerSeries.IsRestricted.subring (R := R) c) := by
  obtain ⟨ϖ⟩ := NormedRing.IsTate.nonempty_pseudoUniformizer (R := R)
  have hϖ : IsNormMulUnit (algebraMap R (PowerSeries.IsRestricted.subring (R := R) c) ϖ.unit) :=
    ((isNormMulUnit_iff _).2 ⟨ϖ.unit.isUnit, ϖ.norm_mul⟩).map (algebraMap R _).toMonoidHom
      norm_algebraMap
  exact ⟨⟨{ unit := Units.map (algebraMap R _).toMonoidHom ϖ.unit
            norm_mul := hϖ.norm_mul
            norm_pos := by simpa using ϖ.norm_pos
            norm_lt_one := by simpa using ϖ.norm_lt_one }⟩⟩

end TauCeti.PowerSeries
