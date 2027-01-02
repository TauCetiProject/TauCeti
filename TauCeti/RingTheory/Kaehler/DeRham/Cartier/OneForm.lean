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

Katz's calculation ([Kat72, Proposition 3.5.0, Calculation 3.5.5]) on one-forms reduces to
Hochschild's identity on the coordinate basis.

* `Derivation.iterate_cartierLiftOneForm_sub`: the abstract linear-form calculation on `Ω[B⁄R]`.
* `Derivation.sum_antidiagonal_deRhamLieDeriv_contractLeft_cartierLift_ι`: the degree-one
  case of Katz's local Cartier-lifting identity for two lifts `P, Q` with `Q` killing the
  coordinates.

## References

* [Kat72] N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. 18 (1972), 1–118.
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

/-- **Katz's local Cartier-lifting identity on `1`-forms**: for derivations `P, Q` agreeing on `R`,
with `P` satisfying the Kähler lift condition for relative Lie derivatives and `Q` killing the
coordinates `x i` whose differentials form the basis `b`,
`∑_{k + ℓ = p - 1} L_P^k ι_{P - Q} L_Q^ℓ (ℱ(ω)) - ι_{P^p - Q^p}(ℱ(ω)) + ℱ(ι_{P - Q}(ω)) = 0`
in `ExteriorAlgebra B Ω[B⁄R]`, where `ℱ = cartierLift p b x`
([Kat72, Proposition 3.5.0, Calculation 3.5.5]). The lift condition for `Q` and the agreement of
the `p`-th powers on `R` (`Derivation.pPow_apply_algebraMap_eq`) follow from the hypotheses. -/
theorem sum_antidiagonal_deRhamLieDeriv_contractLeft_cartierLift_ι {k R B σ : Type*}
    [CommRing k] [CommRing R] [CommRing B] [Algebra k B] [Algebra R B]
    (P Q : Derivation k B B) {p : ℕ} [Fact p.Prime] [CharP B p]
    (hP : ∀ r : R, KaehlerDifferential.D R B (P (algebraMap R B r)) = 0)
    (hPQ : ∀ r : R, P (algebraMap R B r) = Q (algebraMap R B r))
    {b : Module.Basis σ B Ω[B⁄R]} {x : σ → B} (hb : ∀ i, b i = KaehlerDifferential.D R B (x i))
    (hx : ∀ i, Q (x i) = 0) (ω : Ω[B⁄R]) :
    ∑ ij ∈ Finset.antidiagonal (p - 1),
        (P.deRhamLieDeriv hP ^ ij.1)
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B Ω[B⁄R]))
            (subRelative P Q hPQ).liftKaehlerDifferential
            ((Q.deRhamLieDeriv (fun r ↦ hPQ r ▸ hP r) ^ ij.2)
              (cartierLift p b x (ExteriorAlgebra.ι B ω)))) -
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B Ω[B⁄R]))
        (subRelative (P.pPow p) (Q.pPow p)
          (pPow_apply_algebraMap_eq p hP hPQ)).liftKaehlerDifferential
        (cartierLift p b x (ExteriorAlgebra.ι B ω)) +
      cartierLift p b x
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B Ω[B⁄R]))
          (subRelative P Q hPQ).liftKaehlerDifferential (ExteriorAlgebra.ι B ω)) = 0 := by
  have hPQp := pPow_apply_algebraMap_eq p hP hPQ
  have hsum := Q.sum_antidiagonal_deRhamLieDeriv_cartierLift (fun r ↦ hPQ r ▸ hP r) hb hx
    (ExteriorAlgebra.ι B ω)
    (fun k z ↦ (P.deRhamLieDeriv hP ^ k)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B Ω[B⁄R]))
        (subRelative P Q hPQ).liftKaehlerDifferential z))
    (fun k ↦ by simp) (p - 1)
  have hpow : ∀ n (s : B),
      (P.deRhamLieDeriv hP ^ n) (algebraMap B (ExteriorAlgebra B Ω[B⁄R]) s) =
        algebraMap B (ExteriorAlgebra B Ω[B⁄R]) (P^[n] s) := by
    intro n s
    rw [pow_apply_eq_iterate]
    exact (Function.Semiconj.iterate_right
      (fun s ↦ (P.deRhamLieDeriv_algebraMap hP s).symm) n s).symm
  have hu : ∀ i, (subRelative P Q hPQ).liftKaehlerDifferential (b i) = P (x i) := fun i ↦ by
    rw [hb i, Derivation.liftKaehlerDifferential_comp_D, subRelative_apply, hx i, sub_zero]
  have hv : ∀ i, (subRelative (P.pPow p) (Q.pPow p) hPQp).liftKaehlerDifferential (b i) =
      P^[p] (x i) := fun i ↦ by
    rw [hb i, Derivation.liftKaehlerDifferential_comp_D, subRelative_apply,
      Q.pPow_apply_eq_zero_of_apply_eq_zero p (hx i), sub_zero, pPow_apply]
  rw [hsum]
  simp only [cartierLift_ι, CliffordAlgebra.contractLeft_ι, hpow, cartierLift_algebraMap]
  rw [← map_sub, ← map_add, P.iterate_cartierLiftOneForm_sub hu hv ω, neg_add_cancel, map_zero]

end Derivation
