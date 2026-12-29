/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.QCalculus.Series
import TauCeti.RingTheory.PowerSeries.DilationEquation
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Euler products of reciprocal q-Pochhammer series

Let `U_q(X) = ∑ₖ Xᵏ / (q; q)ₖ` be the reciprocal `q`-Pochhammer series
`TauCeti.qPochhammerInvSeries q`, formally `∏_{r ≥ 0} (1 - qʳ X)⁻¹`. If `∏ᵢ (1 - X ^ mᵢ) = D(X)`,
then `∏ᵢ U_{q ^ mᵢ}(q ^ mᵢ X ^ mᵢ)` is formally `G(X) = ∏_{r ≥ 1} D(qʳ X)⁻¹`, which satisfies
`G(0) = 1` and `G(q X) = D(q X) G(X)`. This file proves that the product of the
`U_{q ^ mᵢ}(q ^ mᵢ X ^ mᵢ)` is the series `G` with these two properties, for formal power series
over a commutative ring in which every `1 - q ^ n` with `n > 0` is a unit. No convergence of the
powers of `q` is needed: every local factor satisfies a dilation equation of the same kind, and the
normalized solution of such an equation is unique.

## Main results

* `TauCeti.rescale_expand_rescale_qPochhammerInvSeries`: the dilation equation of a local factor.
* `TauCeti.hasProd_expand_rescale_qPochhammerInvSeries`: the product of the local factors.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti

variable {R : Type*} [CommRing R] {q : R}

/-- **The dilation equation of a local factor**: when every `1 - q ^ n` with `n > 0` is a unit,
`F(X) = U_{q ^ m}(q ^ m X ^ m)` satisfies `F(q X) = (1 - (q X) ^ m) F(X)`. -/
theorem rescale_expand_rescale_qPochhammerInvSeries (hq : ∀ n, IsUnit (1 - q ^ (n + 1))) {m : ℕ}
    (hm : m ≠ 0) :
    rescale q (expand m hm (rescale (q ^ m) (qPochhammerInvSeries (q ^ m)))) =
      rescale q (1 - X ^ m) * expand m hm (rescale (q ^ m) (qPochhammerInvSeries (q ^ m))) := by
  have hqm (n : ℕ) : IsUnit (1 - (q ^ m) ^ (n + 1)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero hm n.succ_ne_zero)
    rw [← pow_mul, hk]
    exact hq k
  have hX : (1 - X ^ m : R⟦X⟧) = expand m hm (1 - X) := by rw [map_sub, map_one, expand_X]
  rw [hX, rescale_expand, rescale_expand, ← map_mul, ← map_mul,
    one_sub_X_mul_qPochhammerInvSeries hqm]

/-- **Euler products of reciprocal `q`-Pochhammer series.** Let `mᵢ` be positive integers, finitely
many below each bound, with `∏ᵢ (1 - X ^ mᵢ) = D(X)`, and suppose that every `1 - q ^ n` with
`n > 0` is a unit. If `G` has constant coefficient one and `G(q X) = D(q X) G(X)`, then
`∏ᵢ U_{q ^ mᵢ}(q ^ mᵢ X ^ mᵢ) = G(X)`, where `U_q(X) = ∑ₖ Xᵏ / (q; q)ₖ`. -/
theorem hasProd_expand_rescale_qPochhammerInvSeries [TopologicalSpace R] [T2Space R]
    {ι : Type*} {m : ι → ℕ+} (hm : ∀ n : ℕ, {i | (m i : ℕ) ≤ n}.Finite)
    (hq : ∀ n, IsUnit (1 - q ^ (n + 1))) {D G : R⟦X⟧}
    (hD : HasProd (fun i ↦ 1 - X ^ (m i : ℕ)) D) (hG : constantCoeff G = 1)
    (hGD : rescale q G = rescale q D * G) :
    HasProd (fun i ↦ expand (m i) (m i).ne_zero
      (rescale (q ^ (m i : ℕ)) (qPochhammerInvSeries (q ^ (m i : ℕ))))) G := by
  -- The product of the `1 - X ^ mᵢ` also converges to `D` for discrete coefficients, for which
  -- multiplication of power series is continuous.
  have hexpand (i : ι) : expand (m i) (m i).ne_zero (1 - X) = (1 - X ^ (m i : ℕ) : R⟦X⟧) := by
    rw [map_sub, map_one, expand_X]
  have hconstX (_ : ι) : constantCoeff (1 - X : R⟦X⟧) = 1 := by simp
  have hDeq := hD.unique ((hasProd_expand hm hconstX).congr_fun fun i ↦ (hexpand i).symm)
  refine WithPiTopology.hasProd_of_hasProd_bot ?_
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := discreteTopology_bot R
  replace hD : HasProd (fun i ↦ 1 - X ^ (m i : ℕ)) D :=
    hDeq ▸ (hasProd_expand hm hconstX).congr_fun fun i ↦ (hexpand i).symm
  have hconst (i : ι) :
      constantCoeff (rescale (q ^ (m i : ℕ)) (qPochhammerInvSeries (q ^ (m i : ℕ)))) = 1 := by
    simp
  have hprod := (multipliable_expand hm hconst).hasProd
  have hD0 : constantCoeff (rescale q D) = 1 := by
    simpa [hG] using (congrArg constantCoeff hGD).symm
  have hdil := (hprod.map (rescale q) (WithPiTopology.continuous_coe_rescale q)).unique <|
    ((hD.map (rescale q) (WithPiTopology.continuous_coe_rescale q)).mul hprod).congr_fun
      fun i ↦ rescale_expand_rescale_qPochhammerInvSeries hq (m i).ne_zero
  have hprod0 : constantCoeff (∏' i, expand (m i) (m i).ne_zero
      (rescale (q ^ (m i : ℕ)) (qPochhammerInvSeries (q ^ (m i : ℕ))))) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,
      coeff_tprod_expand hm hconst (s := (hm 0).toFinset) (by simp)]
    simp
  rwa [eq_of_mul_rescale_eq_mul (A := 1) (fun n ↦ by simpa [hD0] using (hq n).isRegular.left)
    ((one_mul _).trans hdil) ((one_mul _).trans hGD) (hprod0.trans hG.symm)] at hprod

end TauCeti
