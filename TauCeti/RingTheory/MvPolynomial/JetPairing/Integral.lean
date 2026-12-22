/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Integrality of jets

Let `S` be a set of formal power series that is stable under the partial derivatives and whose
constant terms lie in a subsemiring `A`. Then the jets `Q(∂) F (0)` of the series `F ∈ S` along
polynomials `Q` with coefficients in `A` lie in `A`. Over an ultrametric seminormed ring, with `A`
the closed unit ball, the jets are integral.

## Main results

* `MvPolynomial.jetPairing_map_mem`: jets along polynomials with coefficients in `A` lie in `A`.
* `MvPolynomial.norm_jetPairing_map_le_one`: the ultrametric form, jets of norm at most `1`.

## Provenance

Ported from leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
lsernau/grh-lean), file `src/New/Derivatives/Vacuum/JetIntegrality.lean`
(`New.norm_jet_le_one_of_pderiv_mem`).
-/

public section

namespace MvPolynomial

variable {σ K R : Type*} [CommSemiring K] [CommSemiring R]

/-- Let `S` be a set of power series over `K`, stable under the partial derivatives, whose constant
terms lie in a subsemiring `A` of `K`, and let `φ : R →+* K` take values in `A`. Then the jet
`(φ(Q))(∂) F (0)` lies in `A` for every `F ∈ S` and every polynomial `Q` over `R`. -/
theorem jetPairing_map_mem {A : Subsemiring K} {S : Set (MvPowerSeries σ K)}
    (h_const : ∀ F ∈ S, MvPowerSeries.constantCoeff F ∈ A)
    (h_deriv : ∀ F ∈ S, ∀ i, MvPowerSeries.pderiv i F ∈ S) {φ : R →+* K} (hφ : ∀ a, φ a ∈ A)
    (Q : MvPolynomial σ R) {F : MvPowerSeries σ K} (hF : F ∈ S) :
    jetPairing (Q.map φ) F ∈ A := by
  induction Q using MvPolynomial.induction_on generalizing F with
  | C a =>
    rw [map_C, jetPairing_C]
    exact A.mul_mem (hφ a) (h_const F hF)
  | add Q Q' hQ hQ' =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact A.add_mem (hQ hF) (hQ' hF)
  | mul_X Q i hQ =>
    rw [map_mul, map_X, jetPairing_mul_X]
    exact hQ (h_deriv F hF i)

/-- Let `S` be a set of power series over an ultrametric seminormed ring `K`, stable under the
partial derivatives, whose constant terms have norm at most `1`, and let `φ : R →+* K` take values
of norm at most `1`. Then the jet `(φ(Q))(∂) F (0)` has norm at most `1` for every `F ∈ S` and
every polynomial `Q` over `R`. -/
theorem norm_jetPairing_map_le_one {K : Type*} [SeminormedCommRing K] [IsUltrametricDist K]
    {S : Set (MvPowerSeries σ K)} (h_const : ∀ F ∈ S, ‖MvPowerSeries.constantCoeff F‖ ≤ 1)
    (h_deriv : ∀ F ∈ S, ∀ i, MvPowerSeries.pderiv i F ∈ S) {φ : R →+* K} (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (Q : MvPolynomial σ R) {F : MvPowerSeries σ K} (hF : F ∈ S) :
    ‖jetPairing (Q.map φ) F‖ ≤ 1 := by
  rcases (norm_nonneg (1 : K)).eq_or_lt with h0 | h0
  · -- If `‖1‖ = 0`, every norm vanishes, since `‖x‖ = ‖x * 1‖ ≤ ‖x‖ * ‖1‖`.
    have := norm_mul_le (jetPairing (Q.map φ) F) 1
    rw [mul_one, ← h0, mul_zero] at this
    exact this.trans zero_le_one
  have : NormOneClass K :=
    ⟨(map_one φ ▸ hφ 1).antisymm <| le_of_mul_le_mul_left (by simpa using norm_mul_le (1 : K) 1) h0⟩
  exact Subring.mem_unitClosedBall.1 <|
    jetPairing_map_mem (A := (Subring.unitClosedBall K).toSubsemiring)
      (fun F hF ↦ Subring.mem_unitClosedBall.2 (h_const F hF)) h_deriv
      (fun a ↦ Subring.mem_unitClosedBall.2 (hφ a)) Q hF

end MvPolynomial
