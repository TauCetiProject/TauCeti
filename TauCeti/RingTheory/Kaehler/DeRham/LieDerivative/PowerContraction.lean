/-
Copyright (c) 2026 Fei Ren. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fei Ren
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.RingTheory.Derivation.Leibniz

/-!
# The operator `L_P^{p-1} ι_ε` on closed forms in characteristic `p`

Let `p` be a prime, let `S` be an algebra over `R` with `p = 0` in `S`, let `P` be a derivation of
`S` whose Lie derivative `L_P` acts on the differential forms of `S` over `R`, and let `ε` be an
`R`-derivation of `S`, with contraction `ι_ε`. On forms `x` with `L_P x = d (ι_ε x)`, the operator
`L_P^{p-1} ∘ ι_ε` is an odd derivation modulo exact forms:
`L_P^{p-1} ι_ε (x ∧ y) = L_P^{p-1} ι_ε x ∧ y ± x ∧ L_P^{p-1} ι_ε y + d(...)`.

The hypothesis `L_P x = d (ι_ε x)` holds for closed `x` in two cases: when `P = ε` is an
`R`-derivation, by the Cartan formula, and more generally when `ε = P - Q` for a derivation `Q`
with `L_Q x = 0` (`Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_of_sub_eq`). So for an
`R`-derivation `δ` and closed forms `x` and `y`, the form `L_δ^{p-1} ι_δ (x ∧ y)` differs from
`L_δ^{p-1} ι_δ x ∧ y + x' ∧ L_δ^{p-1} ι_δ y` by an exact form, where `x'` is the image of `x` under
the grade involution. The forms `L_δ^{p-1} ι_δ x` need not be closed, so this is not a statement
about an operator on cohomology.

Katz's local congruence for the `p`-curvature of the Gauss–Manin connection compares two lifts `P`
and `Q` of a derivation of `R`. On a form killed by `L_Q`, the term that remains is
`L_P^{p-1} ι_{P-Q}`. The rule proved here reduces the computation of this term, modulo exact
forms, on a product of closed 1-forms killed by L_Q to its computation on each factor.

## Main results

* `Derivation.deRhamLieDeriv_pow_sub_one_contractLeft_mul_sub_mem_range_extDeriv`: the Leibniz rule
  for `L_P^{p-1} ι_ε` modulo exact forms.
* `Derivation.deRhamLieDeriv_pow_sub_one_contractLeft_self_mul_sub_mem_range_extDeriv`: the same for
  `L_δ^{p-1} ι_δ` on closed forms.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, §3.5, for the congruence for the
  `p`-curvature.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]

/-- **The Leibniz rule for `L_P^{p-1} ι_ε` modulo exact forms.** Let `p` be a prime with `p = 0`
in `S`, and let `x` and `y` be differential forms with `L_P x = d (ι_ε x)` and
`L_P y = d (ι_ε y)`. Then `L_P^{p-1} ι_ε (x ∧ y)` differs from
`L_P^{p-1} ι_ε x ∧ y + x' ∧ L_P^{p-1} ι_ε y` by an exact form, where `x'` is the image of `x` under
the grade involution, that is `(-1)ⁿ x` for `x` of degree `n`. -/
theorem deRhamLieDeriv_pow_sub_one_contractLeft_mul_sub_mem_range_extDeriv {p : ℕ}
    [hp : Fact p.Prime] (hpS : (p : S) = 0) {P : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    {x y : ExteriorAlgebra S Ω[S⁄R]}
    (hx : P.deRhamLieDeriv hP x = extDeriv R S
      (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential x))
    (hy : P.deRhamLieDeriv hP y = extDeriv R S
      (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential y)) :
    (P.deRhamLieDeriv hP ^ (p - 1)) (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        ε.liftKaehlerDifferential (x * y)) -
      ((P.deRhamLieDeriv hP ^ (p - 1)) (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
          ε.liftKaehlerDifferential x) * y +
        involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x *
          (P.deRhamLieDeriv hP ^ (p - 1)) (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
            ε.liftKaehlerDifferential y)) ∈ LinearMap.range (extDeriv R S) := by
  obtain ⟨m, hm⟩ : ∃ m, m + 2 = p := ⟨p - 2, Nat.sub_add_cancel hp.out.two_le⟩
  rw [show p - 1 = m + 1 by omega]
  set L := P.deRhamLieDeriv hP
  set u := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential x
  set v := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential y
  -- Powers of `L` commute with `d` and with the grade involution.
  have hd (n : ℕ) (z) : (L ^ n) (extDeriv R S z) = extDeriv R S ((L ^ n) z) := by
    simpa only [pow_apply_eq_iterate] using (Function.Semiconj.iterate_right
      (f := extDeriv R S) (ga := L) (gb := L) (P.extDeriv_deRhamLieDeriv hP) n z).symm
  have hinv (n : ℕ) (z) : (L ^ n) (involute z) = involute ((L ^ n) z) := by
    simpa only [pow_apply_eq_iterate] using Function.Commute.iterate_left
      (f := L) (g := involute) (P.deRhamLieDeriv_involute hP) n z
  -- Consecutive binomial coefficients `(p - 1).choose i` have opposite signs in `S`.
  have hchoose {i : ℕ} (hi : i ≤ m) (z : ExteriorAlgebra S Ω[S⁄R]) :
      (m + 1).choose (i + 1) • z = -((m + 1).choose i • z) := by
    obtain _ | _ := TauCeti.subsingleton_or_charP_of_natCast_eq_zero hp.out hpS
    · have := Module.subsingleton S (ExteriorAlgebra S Ω[S⁄R])
      exact Subsingleton.elim _ _
    · rw [show m + 1 = p - 1 by omega, ← Nat.cast_smul_eq_nsmul S, ← Nat.cast_smul_eq_nsmul S,
        TauCeti.natCast_choose_sub_one_eq_neg_one_pow p (by omega),
        TauCeti.natCast_choose_sub_one_eq_neg_one_pow p (by omega), pow_succ, mul_neg_one, neg_smul]
  have hLy (n : ℕ) : (L ^ (n + 1)) y = extDeriv R S ((L ^ n) v) := by
    rw [pow_succ, mul_apply_eq_comp, hy, hd]
  have hLx (n : ℕ) : (L ^ (n + 1)) (involute x) = -extDeriv R S (involute ((L ^ n) u)) := by
    rw [pow_succ, mul_apply_eq_comp, P.deRhamLieDeriv_involute hP, hx, hinv, hd,
      extDeriv_involute, neg_neg]
  refine ⟨∑ ij ∈ Finset.antidiagonal m,
    (m + 1).choose ij.1 • (involute ((L ^ ij.1) u) * (L ^ ij.2) v), ?_⟩
  have hu' : (L ^ (m + 1)) (u * y) = ∑ ij ∈ Finset.antidiagonal (m + 1),
      (m + 1).choose ij.1 • ((L ^ ij.1) u * (L ^ ij.2) y) :=
    Module.End.pow_apply_mul_of_leibniz (P.deRhamLieDeriv_mul hP) _ _ _
  have hv' : (L ^ (m + 1)) (involute x * v) = ∑ ij ∈ Finset.antidiagonal (m + 1),
      (m + 1).choose ij.1 • ((L ^ ij.1) (involute x) * (L ^ ij.2) v) :=
    Module.End.pow_apply_mul_of_leibniz (P.deRhamLieDeriv_mul hP) _ _ _
  rw [contractLeft_mul, map_add, hu', hv', Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ, map_sum]
  simp only [hLy, hLx, Nat.choose_self, Nat.choose_zero_right, one_smul, pow_zero,
    one_apply_eq_self]
  rw [add_add_add_comm, add_sub_cancel_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [hchoose (by grind [Finset.mem_antidiagonal]), map_nsmul, extDeriv_mul,
    involute_involute, neg_mul, smul_neg, neg_neg, smul_add, add_comm]

/-- **The Leibniz rule for `L_δ^{p-1} ι_δ` modulo exact forms.** Let `p` be a prime with `p = 0`
in `S`, let `δ` be an `R`-derivation of `S`, and let `x` and `y` be closed forms. Then
`L_δ^{p-1} ι_δ (x ∧ y)` differs from `L_δ^{p-1} ι_δ x ∧ y + x' ∧ L_δ^{p-1} ι_δ y` by an exact form,
where `x'` is the image of `x` under the grade involution. -/
theorem deRhamLieDeriv_pow_sub_one_contractLeft_self_mul_sub_mem_range_extDeriv {p : ℕ}
    [Fact p.Prime] (hpS : (p : S) = 0) (δ : Derivation R S S) {x y : ExteriorAlgebra S Ω[S⁄R]}
    (hx : extDeriv R S x = 0) (hy : extDeriv R S y = 0) :
    (δ.deRhamLieDeriv δ.D_apply_algebraMap_eq_zero ^ (p - 1))
        (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) δ.liftKaehlerDifferential (x * y)) -
      ((δ.deRhamLieDeriv δ.D_apply_algebraMap_eq_zero ^ (p - 1))
          (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) δ.liftKaehlerDifferential x) * y +
        involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x *
          (δ.deRhamLieDeriv δ.D_apply_algebraMap_eq_zero ^ (p - 1))
            (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) δ.liftKaehlerDifferential y)) ∈
      LinearMap.range (extDeriv R S) :=
  deRhamLieDeriv_pow_sub_one_contractLeft_mul_sub_mem_range_extDeriv hpS _
    (by rw [deRhamLieDeriv_eq_extDeriv_contractLeft_add, hx, map_zero, add_zero])
    (by rw [deRhamLieDeriv_eq_extDeriv_contractLeft_add, hy, map_zero, add_zero])

end Derivation
