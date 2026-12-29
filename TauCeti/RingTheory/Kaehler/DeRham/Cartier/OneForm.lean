/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.LieDerivative
import TauCeti.RingTheory.Derivation.PCurvature.RankOne

/-!
# The local Cartier calculation on one-forms

Katz's calculation (1972, Proposition 3.5.0, Calculation 3.5.5) on one-forms reduces to
Hochschild's identity on the coordinate basis.

* `Derivation.iterate_cartierLiftOneForm_sub`: the abstract linear-form calculation on `Ω[B⁄R]`.
* `Derivation.sum_antidiagonal_deRhamLieDeriv_contractLeft_cartierLift_ι`: the exact `b = 1`
  case of Katz's local Cartier-lifting identity for two lifts `P, Q` with `Q` killing the
  coordinates.
-/

public section

open TauCeti.KaehlerDeRham

namespace Derivation

variable {k R B σ : Type*} [CommSemiring k] [CommRing R] [CommRing B] [Algebra k B] [Algebra R B]

/-- Evaluate the local Cartier lift against two linear forms taking the values of `P`
and its `p`-fold iterate on the coordinates. For a second lift `Q` killing the coordinates,
these are the contractions by `P - Q` and `P^p - Q^p` on the basis of coordinate differentials. -/
theorem iterate_cartierLiftOneForm_sub (P : Derivation k B B) {p : ℕ} [Fact p.Prime] [CharP B p]
    {b : Module.Basis σ B Ω[B⁄R]} {x : σ → B} {u v : Ω[B⁄R] →ₗ[B] B}
    (hu : ∀ i, u (b i) = P (x i)) (hv : ∀ i, v (b i) = P^[p] (x i)) (ω : Ω[B⁄R]) :
    P^[p - 1] (u (cartierLiftOneForm p b x ω)) - v (cartierLiftOneForm p b x ω) =
      -(u ω) ^ p := by
  induction b.mem_span ω using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    simpa only [cartierLiftOneForm_apply_basis, LinearMap.map_smul, smul_eq_mul, hu, hv] using
      P.iterate_pow_mul_sub_pow_mul_iterate p (x i)
  | zero => simp [iterate_map_zero, (Fact.out : p.Prime).ne_zero]
  | add a c _ _ ha hc =>
    rw [map_add, map_add, map_add, iterate_map_add, add_sub_add_comm, ha, hc, map_add,
      add_pow_char, neg_add]
  | smul a c _ hc =>
    have ha := P.map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero B p) a
    simp only [map_smulₛₗ, frobenius_def, RingHom.id_apply, smul_eq_mul]
    rw [P.iterate_apply_mul_of_apply_eq_zero ha, ← mul_sub, hc, mul_neg, mul_pow]

/-- **Katz's local Cartier-lifting identity on `1`-forms (`b = 1`)**: for derivations `P, Q`
agreeing on `R` (as do their `p`-th powers) with `Q` killing the coordinates `x i` whose
differentials form the basis `b`,
`∑_{k + ℓ = p - 1} L_P^k ι_{P - Q} L_Q^ℓ (ℱ(ω)) - ι_{P^p - Q^p}(ℱ(ω)) + ℱ(ι_{P - Q}(ω)) = 0`
in `ExteriorAlgebra B Ω[B⁄R]` ([Kat72, Proposition 3.5.0, Calculation 3.5.5]). -/
theorem sum_antidiagonal_deRhamLieDeriv_contractLeft_cartierLift_ι {k R B σ : Type*}
    [CommRing k] [CommRing R] [CommRing B] [Algebra k B] [Algebra R B]
    (P Q : Derivation k B B) {p : ℕ} [Fact p.Prime] [CharP B p]
    (hP : ∀ r : R, KaehlerDifferential.D R B (P (algebraMap R B r)) = 0)
    (hQ : ∀ r : R, KaehlerDifferential.D R B (Q (algebraMap R B r)) = 0)
    (hPQ : ∀ r : R, P (algebraMap R B r) = Q (algebraMap R B r))
    (hPQp : ∀ r : R, P.pPow p (algebraMap R B r) = Q.pPow p (algebraMap R B r))
    {b : Module.Basis σ B Ω[B⁄R]} {x : σ → B} (hb : ∀ i, b i = KaehlerDifferential.D R B (x i))
    (hx : ∀ i, Q (x i) = 0) (ω : Ω[B⁄R]) :
    ∑ ij ∈ Finset.antidiagonal (p - 1),
        (P.deRhamLieDeriv hP ^ ij.1)
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B Ω[B⁄R]))
            (subRelative P Q hPQ).liftKaehlerDifferential
            ((Q.deRhamLieDeriv hQ ^ ij.2) (cartierLift p b x (ExteriorAlgebra.ι B ω)))) -
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B Ω[B⁄R]))
        (subRelative (P.pPow p) (Q.pPow p) hPQp).liftKaehlerDifferential
        (cartierLift p b x (ExteriorAlgebra.ι B ω)) +
      cartierLift p b x
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B Ω[B⁄R]))
          (subRelative P Q hPQ).liftKaehlerDifferential (ExteriorAlgebra.ι B ω)) = 0 := by
  have hsum := Q.sum_antidiagonal_deRhamLieDeriv_cartierLift hQ hb hx (ExteriorAlgebra.ι B ω)
    (fun k z ↦ (P.deRhamLieDeriv hP ^ k)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B Ω[B⁄R]))
        (subRelative P Q hPQ).liftKaehlerDifferential z))
    (fun k ↦ by simp) (p - 1)
  have hpow : ∀ n (s : B),
      (P.deRhamLieDeriv hP ^ n) (algebraMap B (ExteriorAlgebra B Ω[B⁄R]) s) =
        algebraMap B (ExteriorAlgebra B Ω[B⁄R]) (P^[n] s) := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      rw [pow_succ', mul_apply_eq_comp, ih, deRhamLieDeriv_algebraMap,
        Function.iterate_succ_apply']
  have hu : ∀ i, (subRelative P Q hPQ).liftKaehlerDifferential (b i) = P (x i) := fun i ↦ by
    rw [hb i, Derivation.liftKaehlerDifferential_comp_D, subRelative_apply, hx i, sub_zero]
  have hv : ∀ i, (subRelative (P.pPow p) (Q.pPow p) hPQp).liftKaehlerDifferential (b i) =
      P^[p] (x i) := fun i ↦ by
    rw [hb i, Derivation.liftKaehlerDifferential_comp_D, subRelative_apply, pPow_apply, pPow_apply]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Fact.out : p.Prime).ne_zero
    rw [hm, Function.iterate_succ_apply Q, hx i, iterate_map_zero, sub_zero]
  rw [hsum, cartierLift_ι, CliffordAlgebra.contractLeft_ι, CliffordAlgebra.contractLeft_ι,
    CliffordAlgebra.contractLeft_ι, hpow, cartierLift_algebraMap, ← map_sub, ← map_add,
    P.iterate_cartierLiftOneForm_sub hu hv ω, neg_add_cancel, map_zero]

end Derivation
