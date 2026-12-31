/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import Mathlib.Topology.Algebra.Group.ZPow
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Product-measure Haar integration on `K_ε × K_ε`

For a compact group `K_ε = TauCeti.Fock.maxCompact ε` with its Haar probability measure
`TauCeti.haarProb (TauCeti.Fock.maxCompact ε)`, right translation by the diagonal circle
`θ ↦ diagTorusK ε (fun i ↦ θ.toCircle ^ o i)` preserves the product Haar measure on `K_ε × K_ε`.
Averaging a continuous function `H` on `K_ε × K_ε` along `(1, diag (θ ^ o))` therefore preserves
its product-measure integral (`TauCeti.Fock.integral_prod_eq_of_diagTorusK_circle_average`).

## Main results

* `TauCeti.Fock.integral_prod_eq_of_diagTorusK_circle_average`: averaging a continuous function on
  `K_ε × K_ε` over right translation of the second coordinate by a diagonal circle preserves the
  Haar product integral.
-/

public section

open MeasureTheory

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- Averaging a continuous function `H` on `K_ε × K_ε` over right translation of the second
coordinate by the diagonal circle `θ ↦ diagTorusK ε (fun i ↦ θ.toCircle ^ o i)` preserves its
integral against the product Haar probability measure. -/
theorem integral_prod_eq_of_diagTorusK_circle_average {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : maxCompact ε → maxCompact ε → E}
    {g : maxCompact ε × maxCompact ε → E} (o : ι → ℤ) (hH : Continuous (Function.uncurry H))
    (hmean : ∀ j k : maxCompact ε,
      ∫ θ : UnitAddCircle, H j (k * diagTorusK ε fun i ↦ θ.toCircle ^ o i)
        ∂AddCircle.haarAddCircle = g (j, k)) :
    ∫ p, Function.uncurry H p ∂(haarProb (maxCompact ε)).prod (haarProb (maxCompact ε)) =
      ∫ p, g p ∂(haarProb (maxCompact ε)).prod (haarProb (maxCompact ε)) := by
  let τ (θ : UnitAddCircle) : maxCompact ε := diagTorusK ε fun i ↦ θ.toCircle ^ o i
  have hτ : Continuous τ :=
    (continuous_diagTorusK ε).comp (continuous_pi fun i ↦ AddCircle.continuous_toCircle.zpow (o i))
  exact MeasureTheory.integral_eq_of_probability_mean (ν := AddCircle.haarAddCircle)
    (T := fun θ p ↦ (p.1, p.2 * τ θ))
    ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).mul (hτ.comp continuous_fst))).measurable
    (ae_of_all _ fun θ ↦
      ((MeasurePreserving.id _).prod (measurePreserving_mul_right _ (τ θ))).map_eq)
    (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun ⟨j, k⟩ ↦ hmean j k)

end TauCeti.Fock
