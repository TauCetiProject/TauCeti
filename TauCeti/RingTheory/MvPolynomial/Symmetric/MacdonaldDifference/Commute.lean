/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.SumComm
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.BaseChange
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.PartialFractions

/-!
# Macdonald's first difference operator commutes with the others

Let `R` be a commutative domain and `q t : R`. We prove that Macdonald's difference operators
`D_N^1` and `D_N^r` commute on symmetric polynomials in `N` variables, for all `r`
(`TauCeti.Macdonald.difference_one_commutes`). As the operators take values in rational functions,
the statement is about the polynomials `g = D_N^r f` and `h = D_N^1 f`: it says that
`D_N^1 g = D_N^r h`.

For generic `q` and `t` the operator `D_N^1` has distinct eigenvalues on symmetric polynomials, and
then the commutation makes each of its eigenvectors an eigenvector of every `D_N^r`.

## Proof

Write `c_I` for the coefficient `∏_{i ∈ I, k ∉ I} (t xᵢ - xₖ) / (xᵢ - xₖ)` and `τ_I` for the
`q`-shift of the variables in `I`. When `q` is a unit other than `1`, `τ_I` extends to rational
functions, and `D_N^1 D_N^r f` and `D_N^r D_N^1 f` are, up to the same power of `t`, the sums over
`j` and `|I| = r` of `c_{j} τ_{j}(c_I) τ_{j} τ_I f` and `c_I τ_I(c_{j}) τ_I τ_{j} f`. The summands
with `j ∈ I` agree. The summands with `j ∉ I` are grouped by the set `K = I ∪ {j}`, for which
`τ_{j} τ_I = τ_K`, and the sums of their coefficients over `j ∈ K` agree by a partial-fraction
identity (`TauCeti.Macdonald.sum_prod_mul_sub_div_mul_div_comm`). This applies to an indeterminate
`q` over the fraction field of the polynomial ring in `q`, and every value of `q` is a
specialization of it (`TauCeti.Macdonald.algebraMap_map_eq_difference_map`).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, (4.15)–(4.16), pp. 324–325: the commutation of the operators `D_N^r`, there
  deduced from their joint eigenvectors, the Macdonald polynomials.
* S. N. M. Ruijsenaars, *Complete integrability of relativistic Calogero–Moser systems and elliptic
  function identities*, Comm. Math. Phys. 110 (1987), 191–213: the reduction of the commutation of
  such difference operators to functional equations for their coefficients, the route taken here.
-/

public section

open Finset MvPolynomial
open scoped Polynomial

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] {N : ℕ}

/-- For a unit `q`, the shift of the variables in `I` as an automorphism of the total fraction
ring. -/
private noncomputable def shiftEquiv (q : Rˣ) (I : Finset (Fin N)) :
    FractionRing (MvPolynomial (Fin N) R) ≃ₐ[R] FractionRing (MvPolynomial (Fin N) R) :=
  IsFractionRing.algEquivOfAlgEquiv (rescaleEquiv fun i ↦ if i ∈ I then q else 1)

private theorem shiftEquiv_algebraMap (q : Rˣ) (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) :
    shiftEquiv q I (algebraMap _ _ f) = shift (q : R) I f := by
  simp only [shiftEquiv, IsFractionRing.algEquivOfAlgEquiv_algebraMap, rescaleEquiv_apply,
    shift_eq_algebraMap, apply_ite Units.val, Units.val_one]

private theorem shiftEquiv_coordinate (q : Rˣ) (I : Finset (Fin N)) (i : Fin N) :
    shiftEquiv q I (coordinate i) =
      if i ∈ I then algebraMap R _ (q : R) * coordinate i else coordinate i := by
  rw [coordinate_def, shiftEquiv_algebraMap, shift_X, coordinate_def]

private theorem shiftEquiv_shift_comm (q : Rˣ) (I J : Finset (Fin N))
    (f : MvPolynomial (Fin N) R) :
    shiftEquiv q I (shift (q : R) J f) = shiftEquiv q J (shift (q : R) I f) := by
  rw [shift_eq_algebraMap, shift_eq_algebraMap, shiftEquiv_algebraMap, shiftEquiv_algebraMap,
    shift_eq_algebraMap, shift_eq_algebraMap, rescale_rescale, rescale_rescale, mul_comm]

private theorem shiftEquiv_singleton_shift_erase (q : Rˣ) (f : MvPolynomial (Fin N) R)
    {I : Finset (Fin N)} {j : Fin N} (hj : j ∈ I) :
    shiftEquiv q {j} (shift (q : R) (I.erase j) f) = shift (q : R) I f := by
  rw [shift_eq_algebraMap, shiftEquiv_algebraMap, shift_eq_algebraMap, shift_eq_algebraMap,
    rescale_rescale]
  refine congrArg (fun a ↦ algebraMap _ _ (rescale a f)) (funext fun i ↦ ?_)
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

variable [IsDomain R]

/-- The factor `(t a - b) / (a - b)` of the coefficients. -/
private noncomputable def factor (t : R) (a b : FractionRing (MvPolynomial (Fin N) R)) :
    FractionRing (MvPolynomial (Fin N) R) := (algebraMap R _ t * a - b) / (a - b)

private theorem shiftEquiv_factor (q : Rˣ) (t : R) (J : Finset (Fin N)) (i k : Fin N) :
    shiftEquiv q J (factor t (coordinate i) (coordinate k)) =
      factor t (if i ∈ J then algebraMap R _ (q : R) * coordinate i else coordinate i)
        (if k ∈ J then algebraMap R _ (q : R) * coordinate k else coordinate k) := by
  simp only [factor, map_div₀, map_sub, map_mul, AlgEquiv.commutes, shiftEquiv_coordinate]

private theorem factor_mul_mul (q : Rˣ) (t : R) (a b : FractionRing (MvPolynomial (Fin N) R)) :
    factor t (algebraMap R _ (q : R) * a) (algebraMap R _ (q : R) * b) = factor t a b := by
  rw [factor, factor, mul_left_comm, ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ (q.isUnit.map _).ne_zero]

private theorem coefficient_eq_prod_factor (t : R) (I : Finset (Fin N)) :
    (coefficient t I : FractionRing (MvPolynomial (Fin N) R)) =
      ∏ i ∈ I, ∏ k ∈ univ \ I, factor t (coordinate i) (coordinate k) := by
  simp only [coefficient_def, factor]

/-- For `j ∈ I`, the coefficient of `I` splits into the factors of `j` and of the other elements
of `I`. -/
private theorem coefficient_eq_mul_prod_erase (t : R) {I : Finset (Fin N)} {j : Fin N}
    (hj : j ∈ I) :
    (coefficient t I : FractionRing (MvPolynomial (Fin N) R)) =
      (∏ k ∈ univ \ I, factor t (coordinate j) (coordinate k)) *
        ∏ i ∈ I.erase j, ∏ k ∈ univ \ I, factor t (coordinate i) (coordinate k) := by
  rw [coefficient_eq_prod_factor, ← mul_prod_erase I _ hj]

/-- For `j ∈ I`, the coefficient of `{j}` splits into the factors for the other elements of `I`
and for the complement of `I`. -/
private theorem coefficient_singleton (t : R) {I : Finset (Fin N)} {j : Fin N} (hj : j ∈ I) :
    (coefficient t {j} : FractionRing (MvPolynomial (Fin N) R)) =
      (∏ i ∈ I.erase j, factor t (coordinate j) (coordinate i)) *
        ∏ k ∈ univ \ I, factor t (coordinate j) (coordinate k) := by
  rw [coefficient_eq_prod_factor, prod_singleton,
    ← prod_union (disjoint_sdiff.mono_left (erase_subset _ _)),
    show I.erase j ∪ univ \ I = univ \ {j} by grind]

/-- For `j ∈ I`, the coefficient of `I.erase j` splits into the factors for `j` and for the
complement of `I`. -/
private theorem coefficient_erase (t : R) {I : Finset (Fin N)} {j : Fin N} (hj : j ∈ I) :
    (coefficient t (I.erase j) : FractionRing (MvPolynomial (Fin N) R)) =
      (∏ i ∈ I.erase j, factor t (coordinate i) (coordinate j)) *
        ∏ i ∈ I.erase j, ∏ k ∈ univ \ I, factor t (coordinate i) (coordinate k) := by
  rw [coefficient_eq_prod_factor, show univ \ I.erase j = insert j (univ \ I) by grind,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ prod_insert (by simp [hj])

/-- For `j ∈ I`, the coefficients in the two orders of shifting `{j}` and `I` agree. -/
private theorem coefficient_mul_shiftEquiv_of_mem (q : Rˣ) (t : R) {I : Finset (Fin N)}
    {j : Fin N} (hj : j ∈ I) :
    (coefficient t {j} * shiftEquiv q {j} (coefficient t I) :
      FractionRing (MvPolynomial (Fin N) R)) =
        coefficient t I * shiftEquiv q I (coefficient t {j}) := by
  rw [coefficient_singleton t hj, coefficient_eq_mul_prod_erase t hj]
  simp only [map_mul, map_prod, shiftEquiv_factor]
  have hout (k : Fin N) (hk : k ∈ univ \ I) : k ∉ I ∧ k ∉ ({j} : Finset (Fin N)) := by grind
  have hin (i : Fin N) (hi : i ∈ I.erase j) : i ∈ I ∧ i ∉ ({j} : Finset (Fin N)) := by grind
  have hjj := mem_singleton_self j
  simp +contextual only [hout, hin, hj, hjj, ↓reduceIte, factor_mul_mul]
  ring

/-- For a unit `q ≠ 1`, no variable is `q` times a variable. -/
private theorem coordinate_ne_mul_coordinate {q : Rˣ} (hq : q ≠ 1) (i j : Fin N) :
    (coordinate i : FractionRing (MvPolynomial (Fin N) R)) ≠
      algebraMap R _ (q : R) * coordinate j := by
  intro h
  rw [coordinate_def, coordinate_def, IsScalarTower.algebraMap_apply R (MvPolynomial (Fin N) R),
    ← map_mul, algebraMap_eq] at h
  -- Evaluate at the point with coordinate `1` at `i` and `0` elsewhere.
  have h' := congrArg (eval (Pi.single i 1)) (IsFractionRing.injective _ _ h)
  rcases eq_or_ne j i with rfl | hij
  · exact hq (Units.ext (by simpa using h'.symm))
  · simp [hij] at h'

/-- The coefficients of the shift of `I` in the two orders of shifting `{j}` and `I.erase j`, summed
over `j ∈ I`, agree. -/
private theorem sum_coefficient_mul_shiftEquiv_erase {q : Rˣ} (hq : q ≠ 1) (t : R)
    (I : Finset (Fin N)) :
    ∑ j ∈ I, (coefficient t {j} * shiftEquiv q {j} (coefficient t (I.erase j)) :
      FractionRing (MvPolynomial (Fin N) R)) =
        ∑ j ∈ I, coefficient t (I.erase j) * shiftEquiv q (I.erase j) (coefficient t {j}) := by
  have key := sum_prod_mul_sub_div_mul_div_comm (s := I)
    (x := (coordinate : Fin N → FractionRing (MvPolynomial (Fin N) R)))
    coordinate_injective.injOn
    (q.isUnit.map _).ne_zero (fun i _ j _ ↦ coordinate_ne_mul_coordinate hq i j)
    (algebraMap R _ t)
  -- Both summands are the coefficient of `I` times a summand of the partial-fraction identity.
  trans coefficient t I * ∑ j ∈ I, ∏ i ∈ I.erase j, factor t (coordinate j) (coordinate i) *
    factor t (coordinate i) (algebraMap R _ (q : R) * coordinate j)
  · rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [coefficient_singleton t hj, coefficient_erase t hj, coefficient_eq_mul_prod_erase t hj]
    have hout (k : Fin N) (hk : k ∈ univ \ I) : k ∉ ({j} : Finset (Fin N)) := by grind
    have hin (i : Fin N) (hi : i ∈ I.erase j) : i ∉ ({j} : Finset (Fin N)) := by grind
    have hjj := mem_singleton_self j
    simp +contextual only [map_mul, map_prod, shiftEquiv_factor, hout, hin, hjj, ↓reduceIte,
      prod_mul_distrib]
    ring
  · simp only [factor]
    rw [key, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [coefficient_singleton t hj, coefficient_erase t hj, coefficient_eq_mul_prod_erase t hj]
    have hout (k : Fin N) (hk : k ∈ univ \ I) : k ∉ I.erase j := by grind
    have hjj := notMem_erase j I
    simp +contextual only [map_mul, map_prod, shiftEquiv_factor, hout, hjj, ↓reduceIte,
      prod_mul_distrib]
    simp only [factor]
    ring

/-- The commutation of `D_N^1` and `D_N^r` when `q` is a unit other than `1`. -/
private theorem difference_one_commutes_of_unit {q : Rˣ} (hq : q ≠ 1) (t : R) (r : ℕ)
    {f g h : MvPolynomial (Fin N) R}
    (hg : algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) g = difference (q : R) t r f)
    (hh : algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) h = difference (q : R) t 1 f) :
    (difference (q : R) t 1 g : FractionRing (MvPolynomial (Fin N) R)) =
      difference (q : R) t r h := by
  have hone (p : MvPolynomial (Fin N) R) : (difference (q : R) t 1 p :
      FractionRing (MvPolynomial (Fin N) R)) = ∑ j, coefficient t {j} * shift (q : R) {j} p := by
    simp [difference_def, sum_powersetCard_one]
  -- Both sides are sums over `j` and `I` of coefficients times the shift of `f` by both.
  have key : ∑ I ∈ univ.powersetCard r, ∑ j, coefficient t {j} *
        shiftEquiv q {j} (coefficient t I) * shiftEquiv q {j} (shift (q : R) I f) =
      ∑ I ∈ univ.powersetCard r, ∑ j, coefficient t I * shiftEquiv q I (coefficient t {j}) *
        shiftEquiv q {j} (shift (q : R) I f) := by
    have hsplit (F : Fin N → Finset (Fin N) → FractionRing (MvPolynomial (Fin N) R)) :
        ∑ I ∈ univ.powersetCard r, ∑ j, F j I = ∑ I ∈ univ.powersetCard r, ∑ j ∈ I, F j I +
          ∑ I ∈ univ.powersetCard (r + 1), ∑ j ∈ I, F j (I.erase j) := by
      rw [← sum_powersetCard_sum_sdiff, ← sum_add_distrib]
      exact sum_congr rfl fun I _ ↦ by rw [add_comm, sum_sdiff (subset_univ I)]
    rw [hsplit, hsplit fun j I ↦ _]
    congr 1
    · exact sum_congr rfl fun I _ ↦ sum_congr rfl fun j hj ↦ by
        rw [coefficient_mul_shiftEquiv_of_mem q t hj]
    · refine sum_congr rfl fun I _ ↦ ?_
      rw [sum_congr rfl fun j hj ↦ by rw [shiftEquiv_singleton_shift_erase q f hj], ← sum_mul,
        sum_coefficient_mul_shiftEquiv_erase hq, sum_mul]
      exact sum_congr rfl fun j hj ↦ by rw [shiftEquiv_singleton_shift_erase q f hj]
  calc difference (q : R) t 1 g
      = algebraMap R _ (t ^ (r * (r - 1) / 2)) * ∑ I ∈ univ.powersetCard r, ∑ j, coefficient t {j} *
          shiftEquiv q {j} (coefficient t I) * shiftEquiv q {j} (shift (q : R) I f) := by
        simp only [hone, ← shiftEquiv_algebraMap, hg]
        rw [sum_comm]
        simp only [difference_def, ← shiftEquiv_algebraMap, map_mul, map_sum, AlgEquiv.commutes,
          mul_sum]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun I _ ↦ by ring
    _ = difference (q : R) t r h := by
        rw [key, difference_def]
        simp only [← shiftEquiv_algebraMap q _ h, hh, hone, map_mul, map_sum, mul_sum,
          shiftEquiv_shift_comm q _ {_}]
        exact sum_congr rfl fun I _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- The commutation of `D_N^1` and `D_N^r` over `R[X]` for `q = X`, which is a unit in the fraction
field of `R[X]`. -/
private theorem difference_one_commutes_X (t : R[X]) (r : ℕ) {f g h : MvPolynomial (Fin N) R[X]}
    (hgs : g.IsSymmetric) (hhs : h.IsSymmetric)
    (hg : algebraMap _ (FractionRing (MvPolynomial (Fin N) R[X])) g =
      difference Polynomial.X t r f)
    (hh : algebraMap _ (FractionRing (MvPolynomial (Fin N) R[X])) h =
      difference Polynomial.X t 1 f) :
    (difference Polynomial.X t 1 g : FractionRing (MvPolynomial (Fin N) R[X])) =
      difference Polynomial.X t r h := by
  obtain ⟨u, -, hu⟩ := difference_preserves Polynomial.X t 1 g hgs
  obtain ⟨v, -, hv⟩ := difference_preserves Polynomial.X t r h hhs
  let F := FractionRing R[X]
  have hinj := IsFractionRing.injective R[X] F
  let ξ : Fˣ := Units.mk0 (algebraMap R[X] F Polynomial.X)
    ((map_ne_zero_iff _ hinj).2 Polynomial.X_ne_zero)
  have hξ : ξ ≠ 1 := fun h ↦ Polynomial.X_ne_C 1 (hinj (by simpa [ξ] using congrArg Units.val h))
  -- It suffices to compare the two sides after extending the coefficients to `F`.
  rw [← hu, ← hv]
  refine congrArg _ (map_injective _ hinj (IsFractionRing.injective _
    (FractionRing (MvPolynomial (Fin N) F)) ?_))
  rw [algebraMap_map_eq_difference_map _ hu, algebraMap_map_eq_difference_map _ hv]
  exact difference_one_commutes_of_unit hξ _ r (algebraMap_map_eq_difference_map _ hg)
    (algebraMap_map_eq_difference_map _ hh)

/-- **Macdonald's first difference operator commutes with the others** on symmetric polynomials:
if `f` is symmetric and `g` and `h` are the polynomials `D_N^r f` and `D_N^1 f`, then
`D_N^1 g = D_N^r h`. -/
theorem difference_one_commutes (q t : R) (r : ℕ) {f g h : MvPolynomial (Fin N) R}
    (hf : f.IsSymmetric)
    (hg : algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) g = difference q t r f)
    (hh : algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) h = difference q t 1 f) :
    (difference q t 1 g : FractionRing (MvPolynomial (Fin N) R)) = difference q t r h := by
  -- Specialize the identity for an indeterminate `X` in place of `q`.
  obtain ⟨g', hgs, hg'⟩ :=
    difference_preserves Polynomial.X (.C t) r (map Polynomial.C f) (hf.map _)
  obtain ⟨h', hhs, hh'⟩ :=
    difference_preserves Polynomial.X (.C t) 1 (map Polynomial.C f) (hf.map _)
  obtain ⟨u, -, hu⟩ := difference_preserves Polynomial.X (.C t) 1 g' hgs
  let ev := Polynomial.evalRingHom q
  have hspec {s : ℕ} {a b : MvPolynomial (Fin N) R[X]}
      (h : algebraMap _ (FractionRing (MvPolynomial (Fin N) R[X])) b =
        difference Polynomial.X (.C t) s a) :
      algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (map ev b) =
        difference q t s (map ev a) := by
    simpa [ev] using algebraMap_map_eq_difference_map ev h
  have hf' : map ev (map Polynomial.C f) = f := by
    rw [MvPolynomial.map_map, show ev.comp Polynomial.C = RingHom.id R by ext; simp [ev], map_id]
  have hinj := IsFractionRing.injective (MvPolynomial (Fin N) R)
    (FractionRing (MvPolynomial (Fin N) R))
  have hg'' : map ev g' = g := hinj ((hspec hg').trans (by rw [hf', hg]))
  have hh'' : map ev h' = h := hinj ((hspec hh').trans (by rw [hf', hh]))
  have hu' := hu.trans (difference_one_commutes_X _ r hgs hhs hg' hh')
  rw [← hg'', ← hh'', ← hspec hu, ← hspec hu']

end TauCeti.Macdonald
