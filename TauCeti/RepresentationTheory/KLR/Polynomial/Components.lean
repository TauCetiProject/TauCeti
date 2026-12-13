/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Braid
public import Mathlib.LinearAlgebra.Pi

/-!
# Matrix components of coloured polynomial crossings

A crossing component reads one source sequence and inserts its polynomial crossing in the
swapped target sequence. Composing a full crossing with a source projection gives this
component, so commutation with full crossings and projections implies commutation with
components. The construction allows arbitrary variable types and distinct strand positions.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, for the polynomial
  representation.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial

variable {I k σ : Type*} [CommRing k] [DecidableEq I] [DecidableEq σ]

open Classical in
/-- The matrix component of a polynomial crossing with a specified source sequence.
It reads only that source and has support on the sequence with the two colours swapped. -/
def polynomialCrossingComponent (F : I → I → MvPolynomial (Fin 2) k)
    {a b : σ} (hab : a ≠ b) (i : σ → I) :
    Module.End k ((σ → I) → MvPolynomial σ k) :=
  LinearMap.single k (fun _ : σ → I => MvPolynomial σ k)
    (i ∘ Equiv.swap a b) ∘ₗ
      polynomialCrossing F (i a) (i b) hab ∘ₗ LinearMap.proj i

open Classical in
/-- A crossing component inserts the local polynomial crossing in its target summand. -/
@[simp]
theorem polynomialCrossingComponent_apply (F : I → I → MvPolynomial (Fin 2) k)
    {a b : σ} (hab : a ≠ b) (i : σ → I) (q : (σ → I) → MvPolynomial σ k) :
    polynomialCrossingComponent F hab i q = Pi.single (i ∘ Equiv.swap a b)
      (polynomialCrossing F (i a) (i b) hab (q i)) := (rfl)

open Classical in
/-- A full crossing composed with a source projection is its corresponding matrix component.
The coordinatewise formula suffices, without a choice of algebra presentation. -/
theorem comp_mulLeft_single_one_eq_polynomialCrossingComponent
    (F : I → I → MvPolynomial (Fin 2) k) {a b : σ} (hab : a ≠ b)
    (T : Module.End k ((σ → I) → MvPolynomial σ k))
    (hT : ∀ q j, T q (j ∘ Equiv.swap a b) = polynomialCrossing F (j a) (j b) hab (q j))
    (i : σ → I) :
    T ∘ₗ LinearMap.mulLeft k (Pi.single i (1 : MvPolynomial σ k)) =
      polynomialCrossingComponent F hab i := by
  apply LinearMap.ext
  intro q
  funext j
  have hj : (j ∘ Equiv.swap a b) ∘ Equiv.swap a b = j := by
    funext c
    simp
  have h := hT (LinearMap.mulLeft k (Pi.single i (1 : MvPolynomial σ k)) q)
    (j ∘ Equiv.swap a b)
  rw [hj] at h
  rw [LinearMap.comp_apply, h, polynomialCrossingComponent_apply]
  by_cases hji : j ∘ Equiv.swap a b = i
  · have hji' : j = i ∘ Equiv.swap a b := by rw [← hji, hj]
    rw [hji']
    simp [Function.comp_def]
  · have hji' : j ≠ i ∘ Equiv.swap a b := by
      intro h'
      apply hji
      rw [h']
      funext c
      simp
    simp [LinearMap.mulLeft_apply, hji, hji']

end TauCeti.KLR
