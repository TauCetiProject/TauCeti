/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.RatFunc
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Belyi.BranchPoints

/-!
# Laurent expansion of rational functions at infinity

Expand a rational function in the reciprocal coordinate using
`TauCeti.RatFunc.branchPointAut` and the Laurent expansion at zero. The resulting map reads
the canonical valuation at infinity and carries a dilation to the reciprocal dilation.
-/

public noncomputable section

open scoped LaurentSeries

namespace RatFunc

variable {K : Type*} [Field K]

/-- Laurent expansion of a rational function in the reciprocal coordinate. -/
def laurentSeriesAtInfty : RatFunc K →ₐ[K] K⸨X⸩ :=
  (IsScalarTower.toAlgHom K (RatFunc K) K⸨X⸩).comp
    (TauCeti.RatFunc.branchPointAut K (Equiv.swap 0 2)).toAlgHom

/-- Expansion at infinity is inversion of the variable followed by expansion at zero. -/
theorem laurentSeriesAtInfty_apply (f : RatFunc K) :
    laurentSeriesAtInfty f =
      algebraMap (RatFunc K) K⸨X⸩ (TauCeti.RatFunc.branchPointAut K (Equiv.swap 0 2) f) :=
  (rfl)

/-- The indeterminate has formal expansion `X⁻¹` at infinity. -/
@[simp]
theorem laurentSeriesAtInfty_X :
    laurentSeriesAtInfty (X : RatFunc K) = (algebraMap (RatFunc K) K⸨X⸩ X)⁻¹ := by
  simp [laurentSeriesAtInfty_apply]

/-- Rational dilation by `q` becomes formal dilation by `q⁻¹` at infinity. -/
@[simp]
theorem laurentSeriesAtInfty_rescale (q : Kˣ) (f : RatFunc K) :
    laurentSeriesAtInfty (TauCeti.RatFunc.rescale q f) =
      TauCeti.LaurentSeries.rescale q⁻¹ (laurentSeriesAtInfty f) := by
  simp only [laurentSeriesAtInfty_apply, branchPointAut_swap_zero_two_rescale,
    TauCeti.LaurentSeries.rescale_algebraMap_ratFunc]

/-- The Laurent valuation of the expansion at infinity equals the rational valuation at infinity,
including on the zero function. -/
@[simp]
theorem valuation_laurentSeriesAtInfty (f : RatFunc K) :
    Valued.v (laurentSeriesAtInfty f) = (TauCeti.Place.infty K).valuation f := by
  have h := TauCeti.Place.map_branchPointAut_markedPlace (k := K) (Equiv.swap 0 2) 0
  rw [Equiv.swap_apply_left, TauCeti.Place.markedPlace_two] at h
  have hX : IsDedekindDomain.HeightOneSpectrum.ofIrreducible
      (Polynomial.irreducible_X (R := K)) = Polynomial.idealX K := by
    ext
    simp
  rw [laurentSeriesAtInfty_apply, LaurentSeries.valuation_coe_ratFunc,
    ← h, TauCeti.Place.valuation_map, TauCeti.RatFunc.branchPointAut_swap_zero_two_symm,
    TauCeti.Place.markedPlace_zero, TauCeti.Place.valuation_adicOfIrreducible, hX,
    IsDedekindDomain.HeightOneSpectrum.adicValued_apply]

end RatFunc
