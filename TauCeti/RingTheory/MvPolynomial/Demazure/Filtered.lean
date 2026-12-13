/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Grading
public import TauCeti.RingTheory.MvPolynomial.WeightFiltration

/-!
# Divided differences and the weight filtration

A divided difference lowers the polynomial weight bound by the common weight of its two
variables. This gives the filtration bound for equal-colour crossings in the polynomial
representation of a quiver Hecke algebra. The associated component formula is
`TauCeti.weightedHomogeneousComponent_demazure`.

The bounds hold over arbitrary commutative rings and permit variables of weight zero.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke polynomial action.
-/

public section

namespace TauCeti

open _root_.MvPolynomial

variable {R σ : Type*} [CommRing R] [DecidableEq σ] {i j : σ}

/-- A divided difference lowers a weight-filtration bound by the common variable weight.
The input bound is written as a sum to avoid truncated subtraction at low degrees. -/
theorem demazure_mem_weightFiltration {w : σ → ℕ} (h : i ≠ j) (hw : w i = w j)
    {d : ℕ} {f : MvPolynomial σ R}
    (hf : f ∈ MvPolynomial.weightFiltration R w (w i + d)) :
    demazure R h f ∈ MvPolynomial.weightFiltration R w d := by
  classical
  rw [MvPolynomial.mem_weightFiltration_iff] at hf ⊢
  intro u hu
  by_contra! hdu
  have hzero : weightedHomogeneousComponent w (w i + Finsupp.weight w u) f = 0 :=
    weightedHomogeneousComponent_eq_zero' _ _ fun v hv ↦ by
      have := hf v hv
      omega
  have hout := weightedHomogeneousComponent_demazure h hw (Finsupp.weight w u) f
  rw [hzero, map_zero] at hout
  have := congrArg (fun p : MvPolynomial σ R ↦ p.coeff u) hout
  simp [coeff_weightedHomogeneousComponent, mem_support_iff.mp hu] at this

end TauCeti
