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

A crossing component reads the polynomial at an arbitrary source index `i`, applies
`polynomialCrossing F c d hab` for arbitrary colours `c d`, and inserts the result at an
arbitrary target index `j`. The construction allows arbitrary variable types and distinct
strand positions. For colour sequences, taking `j = i ∘ Equiv.swap a b`, `c = i a` and
`d = i b` gives the component of a full crossing composed with a source projection, as in
`comp_mulLeft_single_one_eq_polynomialCrossingComponent`. Thus commutation with full
crossings and projections implies commutation with these sequence components.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, for the polynomial
  representation.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial

variable {I k σ : Type*} [CommRing k] [DecidableEq I] [DecidableEq σ]

/-- Read the polynomial at `i`, apply `polynomialCrossing F c d hab`, and insert it at `j`.
The indices `i j` and colours `c d` are arbitrary. For all colour sequences or fixed-content
sequences, the crossing component uses the swapped target and the source's colours. -/
def polynomialCrossingComponent {J : Type*} [DecidableEq J]
    (F : I → I → MvPolynomial (Fin 2) k) {a b : σ} (hab : a ≠ b)
    (i j : J) (c d : I) : Module.End k (J → MvPolynomial σ k) :=
  LinearMap.single k (fun _ : J => MvPolynomial σ k) j ∘ₗ
    polynomialCrossing F c d hab ∘ₗ LinearMap.proj i

/-- A crossing component inserts the local polynomial crossing in its target summand. -/
@[simp]
theorem polynomialCrossingComponent_apply {J : Type*} [DecidableEq J]
    (F : I → I → MvPolynomial (Fin 2) k) {a b : σ} (hab : a ≠ b)
    (i j : J) (c d : I) (q : J → MvPolynomial σ k) :
    polynomialCrossingComponent F hab i j c d q =
      Pi.single j (polynomialCrossing F c d hab (q i)) := (rfl)

open Classical in
/-- A full crossing composed with a source projection is its corresponding matrix component.
The coordinatewise formula suffices, without a choice of algebra presentation. -/
theorem comp_mulLeft_single_one_eq_polynomialCrossingComponent
    (F : I → I → MvPolynomial (Fin 2) k) {a b : σ} (hab : a ≠ b)
    (T : Module.End k ((σ → I) → MvPolynomial σ k))
    (hT : ∀ q j, T q (j ∘ Equiv.swap a b) = polynomialCrossing F (j a) (j b) hab (q j))
    (i : σ → I) :
    T ∘ₗ LinearMap.mulLeft k (Pi.single i (1 : MvPolynomial σ k)) =
      polynomialCrossingComponent F hab i (i ∘ Equiv.swap a b) (i a) (i b) := by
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
