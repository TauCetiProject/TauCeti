/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Circle.FreeLoop

import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic
import TauCeti.Topology.Circle.Lift
import TauCeti.Topology.Circle.Normalize
import TauCeti.Topology.Order.IntermediateValue

/-!
# Antipodal separation and planar circle reversal

A circle self-map that separates antipodal pairs has odd degree. For a lift to the real line,
the half-turn difference, centered at half of the lift's full-turn increment, is antiperiodic.
The intermediate value theorem gives a zero, which would yield equal images at an antipodal
pair if the degree were even.

The planar obstruction is motivated by [Epstein's observation][epstein] about reversing the
orientation of a disc-bounding simple closed curve by isotopy. A continuous family of
planar circle embeddings satisfies the antipodal separation hypothesis.

For a continuous family of planar circle maps, the directions of the antipodal chords form
a homotopy as long as the chords never vanish. Each direction map is odd under the antipodal
map. Reversal by inversion would negate the direction map's degree, which is both odd and
constant throughout the homotopy.

## Main results

* `ContinuousMap.odd_circleDegree_of_separates_antipodes` gives the odd degree of a circle
  self-map separating antipodal pairs.
* `ContinuousMap.not_circle_reversal_of_separates_antipodes` rules out reversal by inversion
  in a continuous family of planar circle maps separating antipodal pairs.

## References

D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107.
[Remark 1 following Theorem 2.1, p. 86][epstein].

The degree comparison uses the composition and conjugation formulas in the PaperLib
contributors' circle-degree development. [Public adaptation][map-degree] ·
[Apache License 2.0][paperlib-license].

[epstein]: https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6005-11511_2006_Article_BF02392203.pdf#page=4
[map-degree]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/Circle/MapDegree.lean#L591-L673
[paperlib-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/LICENSE
-/

public section

open Real
open scoped unitInterval

namespace ContinuousMap

/-- A continuous self-map of the circle that separates every antipodal pair has odd degree. -/
theorem odd_circleDegree_of_separates_antipodes (f : C(Circle, Circle))
    (hsep : ∀ z, f z ≠ f (-z)) : Odd f.circleDegree := by
  rw [← Int.not_even_iff_odd, even_iff_exists_two_mul]
  rintro ⟨k, hk⟩
  obtain ⟨F, hF, hLift⟩ := Circle.exists_lift_continuousMap f
  let difference (t : ℝ) := F (t + π) - F t - (f.circleDegree : ℝ) * π
  have hanti : Function.Antiperiodic difference π := by
    intro t
    dsimp [difference]
    rw [add_assoc t π π, ← two_mul π, Circle.lift_add_two_pi hF hLift]
    ring
  have hcont : Continuous difference := by
    dsimp [difference]
    fun_prop
  obtain ⟨t, -, ht⟩ := hanti.exists_mem_uIcc_eq_zero 0 hcont.continuousOn
  have hturn : F (t + π) = F t + (k : ℝ) * (2 * π) := by
    dsimp [difference] at ht
    rw [hk] at ht
    push_cast at ht
    linear_combination ht
  have hπ : Circle.exp (t + π) = -Circle.exp t := Circle.ext <| by
    simp only [Circle.coe_exp, Circle.coe_neg, Complex.ofReal_add, add_mul,
      Complex.exp_add_pi_mul_I]
  apply hsep (Circle.exp t)
  rw [← hπ, ← hLift t, ← hLift (t + π)]
  exact (Circle.exp_eq_exp.mpr ⟨k, hturn⟩).symm

/-- In a continuous family of planar maps of the circle that separates antipodal pairs at each
time, the time-one map cannot be obtained by precomposing the time-zero map with inversion. -/
theorem not_circle_reversal_of_separates_antipodes (f : C(I × Circle, ℂ))
    (hsep : ∀ t z, f (t, z) ≠ f (t, -z)) :
    ¬ ∀ z, f (1, z) = f (0, z⁻¹) := by
  intro hrev
  let chord : C(I × Circle, ℂ) := ⟨fun p ↦ f p - f (p.1, -p.2), by fun_prop⟩
  have hchord (p : I × Circle) : chord p ≠ 0 := sub_ne_zero.mpr (hsep p.1 p.2)
  let direction := (chord.normalizeToCircle hchord).curry
  have hdir (t : I) (z : Circle) : direction t z = (chord (t, z)).circleDirection :=
    (curry_apply _ t z).trans (chord.normalizeToCircle_apply hchord (t, z))
  have hdeg : (direction 0).circleDegree = (direction 1).circleDegree :=
    (chord.homotopic_of_circleDirection_homotopy hchord (hdir 0) (hdir 1)).circleDegree_eq
  have hodd := (direction 0).odd_circleDegree_of_separates_antipodes fun z ↦ by
    have hswap : chord (0, -z) = (-1 : Circle) • chord (0, z) := by
      simp [chord, Circle.smul_def, smul_eq_mul]
    rw [hdir, hdir, hswap, Complex.circleDirection_smul (-1) (hchord (0, z)), neg_one_mul]
    exact (Circle.neg_ne_self _).symm
  have hcomp : direction 1 = (direction 0).comp (Homeomorph.inv Circle).toContinuousMap :=
    ContinuousMap.ext fun z ↦ by
      simp only [comp_apply, Homeomorph.coe_toContinuousMap, Homeomorph.coe_inv, hdir, chord,
        coe_mk, hrev, inv_neg]
  rw [hcomp, circleDegree_comp, circleDegree_inv, mul_neg_one] at hdeg
  rw [neg_eq_self.mp hdeg.symm] at hodd
  exact Int.not_odd_zero hodd

end ContinuousMap
