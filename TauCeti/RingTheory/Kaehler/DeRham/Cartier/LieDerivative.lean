/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.NatAntidiagonal
public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Lift
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# Lie derivatives of the local Cartier lift

When the differentials of the coordinates form the chosen basis, a derivation killing
the coordinates annihilates the image of the local Cartier lift.
Consequently the sum in Katz's calculation (1972, §3.5, Calculation 3.5.5) reduces to its
term of right exponent zero. This reduction works at every iteration order.
-/

public section

namespace Derivation

open TauCeti.KaehlerDeRham KaehlerDifferential

variable {k R B σ : Type*} [CommRing k] [CommRing R] [CommRing B] [Algebra k B] [Algebra R B]
  {p : ℕ} [Fact p.Prime] [CharP B p]

/-- If `Q` kills the coordinates then its Lie derivative kills every Cartier lift. -/
@[simp]
theorem deRhamLieDeriv_cartierLift (Q : Derivation k B B)
    (hQ : ∀ r : R, D R B (Q (algebraMap R B r)) = 0)
    {b : Module.Basis σ B Ω[B⁄R]} {x : σ → B} (hb : ∀ i, b i = D R B (x i))
    (hx : ∀ i, Q (x i) = 0) (ω : ExteriorAlgebra B Ω[B⁄R]) :
    Q.deRhamLieDeriv hQ (cartierLift p b x ω) = 0 := by
  induction ω using ExteriorAlgebra.induction_of_span_eq_top b.span_eq with
  | algebraMap a =>
    rw [cartierLift_algebraMap, deRhamLieDeriv_algebraMap,
      Q.map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero B p), map_zero]
  | ι i =>
    rw [cartierLift_ι_basis, deRhamLieDeriv_smul, hb i, deRhamLieDeriv_ι,
      kaehlerLieDeriv_D]
    simp [leibniz_pow, hx]
  | mul u v hu hv => simp [deRhamLieDeriv_mul, hu, hv]
  | add u v hu hv => simp [hu, hv]

/-- In the iterated change-of-lift sum on Cartier lifts, only the term with right
exponent zero survives. The left operators can be any family of zero-preserving maps,
in particular powers of a second Lie derivative following contraction. -/
theorem sum_antidiagonal_deRhamLieDeriv_cartierLift (Q : Derivation k B B)
    (hQ : ∀ r : R, D R B (Q (algebraMap R B r)) = 0)
    {b : Module.Basis σ B Ω[B⁄R]} {x : σ → B} (hb : ∀ i, b i = D R B (x i))
    (hx : ∀ i, Q (x i) = 0) (ω : ExteriorAlgebra B Ω[B⁄R])
    {M : Type*} [AddCommMonoid M] (f : ℕ → ExteriorAlgebra B Ω[B⁄R] → M)
    (hf : ∀ i, f i 0 = 0) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, f ij.1 ((Q.deRhamLieDeriv hQ ^ ij.2) (cartierLift p b x ω)) =
      f n (cartierLift p b x ω) := by
  simp only [pow_apply_eq_iterate]
  exact Finset.Nat.sum_antidiagonal_iterate_of_apply_eq_zero _ (map_zero (Q.deRhamLieDeriv hQ))
    _ (Q.deRhamLieDeriv_cartierLift hQ hb hx ω) f hf n

/-- Every positive iterate of `Q.deRhamLieDeriv hQ` kills every Cartier lift when `Q` kills the
coordinates. -/
@[simp]
theorem iterate_deRhamLieDeriv_cartierLift (Q : Derivation k B B)
    (hQ : ∀ r : R, D R B (Q (algebraMap R B r)) = 0)
    {b : Module.Basis σ B Ω[B⁄R]} {x : σ → B} (hb : ∀ i, b i = D R B (x i))
    (hx : ∀ i, Q (x i) = 0) (n : ℕ) (ω : ExteriorAlgebra B Ω[B⁄R]) :
    (Q.deRhamLieDeriv hQ)^[n + 1] (cartierLift p b x ω) = 0 := by
  induction n with
  | zero => exact Q.deRhamLieDeriv_cartierLift hQ hb hx ω
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- Every positive power of `Q.deRhamLieDeriv hQ` kills every Cartier lift when `Q` kills the
coordinates. -/
@[simp]
theorem pow_deRhamLieDeriv_cartierLift (Q : Derivation k B B)
    (hQ : ∀ r : R, D R B (Q (algebraMap R B r)) = 0)
    {b : Module.Basis σ B Ω[B⁄R]} {x : σ → B} (hb : ∀ i, b i = D R B (x i))
    (hx : ∀ i, Q (x i) = 0) (n : ℕ) (ω : ExteriorAlgebra B Ω[B⁄R]) :
    (Q.deRhamLieDeriv hQ ^ (n + 1)) (cartierLift p b x ω) = 0 := by
  rw [pow_apply_eq_iterate]
  exact Q.iterate_deRhamLieDeriv_cartierLift hQ hb hx n ω

end Derivation
