/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.MetricCoupling

/-!
# Metric couplings defined by bounded infima

For a relation `C` between extended pseudometric spaces and an extended nonnegative real `η`,
consider the cross distance
`x, y ↦ ⨅ (p : X × Y) (_ : p ∈ C), edist x p.1 + η + edist p.2 y`.
If the extended distance between the within-carrier distances of any two related pairs is at most
`2 * η`, this function is a metric coupling. At every pair in `C`, its value is exactly `η`.

Neither result requires `C` to be total or nonempty, and both allow `η = 0` and `η = ∞`. In
particular, the empty relation gives the constant-`∞` coupling. The construction supplies the
distance-level ingredient for the correspondence criterion for Gromov–Hausdorff convergence.

## Main results

* `TauCeti.isMetricCoupling_biInf_of_edist_edist_le`: a pointwise extended-distance discrepancy
  bound makes the bounded infimum a metric coupling.
* `ENNReal.biInf_edist_add_add_edist_eq_of_mem`: the bounded infimum at a related pair is `η`.

## References

* S. N. Evans, J. Pitman and A. Winter, *Rayleigh processes, real trees, and root growth with
  re-grafting*, Probab. Theory Related Fields 134 (2006), 81–126, arXiv:math/0402293v2,
  (2.12)–(2.13), p. 12.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781, arXiv:0712.3688v2, proof of Proposition 6, pp. 39–40.
-/

public section

noncomputable section

open Set
open scoped ENNReal

universe u v

namespace ENNReal

/-- At a related pair, the bounded-infimum cross distance with offset `η` is exactly `η`. The
upper bound comes from that pair; every term in the infimum is at least `η`. -/
theorem biInf_edist_add_add_edist_eq_of_mem {A : Type*} {B : Type*}
    [PseudoEMetricSpace A] [PseudoEMetricSpace B] {C : Set (A × B)} {x : A} {y : B}
    (η : ℝ≥0∞) (hp : (x, y) ∈ C) :
    (⨅ (q : A × B) (_ : q ∈ C), edist x q.1 + η + edist q.2 y) = η := by
  refine le_antisymm (iInf_le_of_le (x, y) (iInf_le_of_le hp (by simp))) ?_
  exact le_iInf fun _ ↦ le_iInf fun _ ↦ le_add_right (le_add_left le_rfl)

end ENNReal

namespace TauCeti

variable {X : Type u} {Y : Type v} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The candidate cross distance associated with a relation, as an infimum over its subtype. -/
private noncomputable def biInfCross (C : Set (X × Y)) (η : ℝ≥0∞) (x : X) (y : Y) : ℝ≥0∞ :=
  ⨅ p : C, edist x p.val.1 + η + edist p.val.2 y

private theorem biInfCross_def (C : Set (X × Y)) (η : ℝ≥0∞) :
    biInfCross C η =
      fun (x : X) (y : Y) ↦ ⨅ (p : X × Y) (_ : p ∈ C), edist x p.1 + η + edist p.2 y := by
  funext x y
  rw [biInfCross, iInf_subtype']

/-- Two cross terms bound a within-carrier distance when the related distances differ by at most
`2 * η`. -/
private theorem edist_le_add_add_of_edist_le_add_two_mul {A B : Type*}
    [PseudoEMetricSpace A] [PseudoEMetricSpace B] {η : ℝ≥0∞}
    (a a' p₁ q₁ : A) (b p₂ q₂ : B) (h : edist p₁ q₁ ≤ edist p₂ q₂ + 2 * η) :
    edist a a' ≤ (edist a p₁ + η + edist p₂ b) + (edist a' q₁ + η + edist q₂ b) := by
  calc
    edist a a' ≤ edist a p₁ + (edist p₁ q₁ + edist q₁ a') :=
      (edist_triangle a p₁ a').trans (by
        gcongr
        exact edist_triangle p₁ q₁ a')
    _ ≤ edist a p₁ + (edist p₂ q₂ + 2 * η + edist q₁ a') := by
      gcongr
    _ ≤ edist a p₁ + (edist p₂ b + edist q₂ b + 2 * η + edist q₁ a') := by
      gcongr
      simpa only [edist_comm b q₂] using edist_triangle p₂ b q₂
    _ = (edist a p₁ + η + edist p₂ b) + (edist a' q₁ + η + edist q₂ b) := by
      rw [two_mul, edist_comm q₁ a']
      ac_rfl

/-- Moving the left point changes the bounded-infimum candidate by at most the distance moved. -/
private theorem biInfCross_le_edist_add_left (C : Set (X × Y)) (η : ℝ≥0∞)
    (x x' : X) (y : Y) :
    biInfCross C η x y ≤ edist x x' + biInfCross C η x' y := by
  simp only [biInfCross, ENNReal.add_iInf]
  refine le_iInf fun p ↦ iInf_le_of_le p ?_
  calc
    edist x p.val.1 + η + edist p.val.2 y ≤
        (edist x x' + edist x' p.val.1) + η + edist p.val.2 y := by
      gcongr
      exact edist_triangle x x' p.val.1
    _ = edist x x' + (edist x' p.val.1 + η + edist p.val.2 y) := by ac_rfl

/-- Moving the right point changes the bounded-infimum candidate by at most the distance moved. -/
private theorem biInfCross_le_add_edist_right (C : Set (X × Y)) (η : ℝ≥0∞)
    (x : X) (y y' : Y) :
    biInfCross C η x y ≤ biInfCross C η x y' + edist y' y := by
  simp only [biInfCross, ENNReal.iInf_add]
  refine le_iInf fun p ↦ iInf_le_of_le p ?_
  calc
    edist x p.val.1 + η + edist p.val.2 y ≤
        edist x p.val.1 + η + (edist p.val.2 y' + edist y' y) := by
      gcongr
      exact edist_triangle p.val.2 y' y
    _ = (edist x p.val.1 + η + edist p.val.2 y') + edist y' y := by ac_rfl

/-- Related pairs bound a within-`X` distance by two bounded-infimum cross distances. -/
private theorem edist_le_biInfCross_add {C : Set (X × Y)} {η : ℝ≥0∞}
    (h : ∀ p ∈ C, ∀ q ∈ C, edist (edist p.1 q.1) (edist p.2 q.2) ≤ 2 * η)
    (x x' : X) (y : Y) :
    edist x x' ≤ biInfCross C η x y + biInfCross C η x' y := by
  simp only [biInfCross]
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  have hpq := (ENNReal.edist_le_iff_le_add_right _ _ _).1
    (h p.val p.property q.val q.property)
  exact edist_le_add_add_of_edist_le_add_two_mul x x' p.val.1 q.val.1 y p.val.2 q.val.2 hpq.1

/-- Related pairs bound a within-`Y` distance by two bounded-infimum cross distances. -/
private theorem edist_le_biInfCross_add_right {C : Set (X × Y)} {η : ℝ≥0∞}
    (h : ∀ p ∈ C, ∀ q ∈ C, edist (edist p.1 q.1) (edist p.2 q.2) ≤ 2 * η)
    (x : X) (y y' : Y) :
    edist y y' ≤ biInfCross C η x y + biInfCross C η x y' := by
  simp only [biInfCross]
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  have hpq := (ENNReal.edist_le_iff_le_add_right _ _ _).1
    (h p.val p.property q.val q.property)
  calc
    edist y y' ≤ (edist y p.val.2 + η + edist p.val.1 x) +
        (edist y' q.val.2 + η + edist q.val.1 x) :=
      edist_le_add_add_of_edist_le_add_two_mul y y' p.val.2 q.val.2 x p.val.1 q.val.1 hpq.2
    _ = (edist x p.val.1 + η + edist p.val.2 y) +
        (edist x q.val.1 + η + edist q.val.2 y') := by
      rw [edist_comm y p.val.2, edist_comm y' q.val.2, edist_comm p.val.1 x,
        edist_comm q.val.1 x]
      ac_rfl

/-- The bounded infimum associated with a relation satisfying the pointwise discrepancy bound is a
metric coupling. -/
private theorem isMetricCoupling_biInfCross {C : Set (X × Y)} {η : ℝ≥0∞}
    (h : ∀ p ∈ C, ∀ q ∈ C, edist (edist p.1 q.1) (edist p.2 q.2) ≤ 2 * η) :
    IsMetricCoupling (biInfCross C η) where
  le_edist_add_left := biInfCross_le_edist_add_left C η
  le_add_edist_right := biInfCross_le_add_edist_right C η
  edist_left_le := edist_le_biInfCross_add h
  edist_right_le := edist_le_biInfCross_add_right h

/-- **The bounded-infimum metric coupling.** If every two pairs in `C` have within-carrier
extended distances whose extended distance apart is at most `2 * η`, then
`x, y ↦ ⨅ p ∈ C, edist x p.1 + η + edist p.2 y` is a metric coupling. This needs neither
totality of `C` nor finiteness or positivity of `η`. -/
theorem isMetricCoupling_biInf_of_edist_edist_le {C : Set (X × Y)} {η : ℝ≥0∞}
    (h : ∀ p ∈ C, ∀ q ∈ C, edist (edist p.1 q.1) (edist p.2 q.2) ≤ 2 * η) :
    IsMetricCoupling
      (fun (x : X) (y : Y) ↦ ⨅ (p : X × Y) (_ : p ∈ C), edist x p.1 + η + edist p.2 y) := by
  rw [← biInfCross_def]
  exact isMetricCoupling_biInfCross h

end TauCeti
