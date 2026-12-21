/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.LinearAlgebra.End.Regular
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.BaseChange
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.PartialFractions
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Macdonald's difference operators commute

Let `R` be a commutative domain and `q t : R`. We prove that Macdonald's difference operators
`D_N^r` and `D_N^s` commute on symmetric polynomials in `N` variables, for all `r` and `s` and all
values of `q` and `t` (`TauCeti.Macdonald.difference_commutes`). As the operators take values in
rational functions, the statement is about the polynomials `g = D_N^r f` and `h = D_N^s f`: it says
that `D_N^s g = D_N^r h`.

So the `D_N^r` generate a commutative algebra of operators on symmetric polynomials. For generic `q`
and `t`, its joint eigenvectors are the scalar multiples of the Macdonald polynomials.

## Proof

*The case `s = 1`.* Write `c_I` for the coefficient `∏_{i ∈ I, k ∉ I} (t xᵢ - xₖ) / (xᵢ - xₖ)` and
`τ_I` for the `q`-shift of the variables in `I`. When `q` is a unit other than `1`, `τ_I` extends to
rational functions, and `D_N^1 D_N^r f` and `D_N^r D_N^1 f` are, up to the same power of `t`, the
sums over `j` and `|I| = r` of `c_{j} τ_{j}(c_I) τ_{j} τ_I f` and `c_I τ_I(c_{j}) τ_I τ_{j} f`. The
summands with `j ∈ I` agree. The summands with `j ∉ I` are grouped by the set `K = I ∪ {j}`, for
which `τ_{j} τ_I = τ_K`, and the sums of their coefficients over `j ∈ K` agree by a partial-fraction
identity (`TauCeti.Macdonald.sum_prod_mul_sub_div_mul_div_comm`).

*Generic parameters.* On the symmetric polynomials of degree `n`, the operator `D_N^1` is triangular
in the basis of the monomial symmetric polynomials `m_λ`, with diagonal coefficients
`∑ᵢ q^{λᵢ} t^{N-1-i}` (`TauCeti.Macdonald.exists_algebraMap_sum_smul_msymm_eq_difference_msymm`).
For indeterminates `q` and `t` these are distinct, so the characteristic polynomial of `D_N^1` is
squarefree, and any two endomorphisms that commute with `D_N^1`, such as `D_N^r` and `D_N^s`,
commute with each other (`Module.End.commute_of_commute_of_commute`).

*All parameters.* Every pair of values of `q` and `t` in `R` is a specialization of the pair of
indeterminates (`TauCeti.Macdonald.algebraMap_map_eq_difference_map`).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, (4.15)–(4.16), pp. 324–325: the commutation of the operators `D_N^r`, there
  deduced from their joint eigenvectors, the Macdonald polynomials.
* S. N. M. Ruijsenaars, *Complete integrability of relativistic Calogero–Moser systems and elliptic
  function identities*, Comm. Math. Phys. 110 (1987), 191–213: the reduction of the commutation of
  such difference operators to functional equations for their coefficients, the route taken here for
  `s = 1`.
-/

public section

open Finset MvPolynomial YoungDiagram
open scoped Polynomial

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] {N : ℕ}

/-! ### The first operator commutes with the others -/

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

/-! ### The operators commute for generic parameters -/

omit [IsDomain R] in
/-- The diagonal coefficients `∑ᵢ q^{λᵢ} t^{N-1-i}` of `D_N^1` for indeterminates `q` and `t`
separate the partitions `λ` with at most `N` parts. Here `q` is the variable of `R[X]` and `t` is
the variable of `R[X][X]`. -/
theorem injOn_sum_C_X_pow_mul_X_pow [Nontrivial R] {n : ℕ} :
    Set.InjOn (fun lam : n.Partition ↦ ∑ i : Fin N,
      (.C .X : R[X][X]) ^ (ofPartition lam).rowLen i * .X ^ (N - 1 - (i : ℕ)))
      {lam | lam.parts.card ≤ N} := by
  intro lam hlam mu hmu h
  refine ofPartition_injective (rowLen_injective (funext fun i ↦ ?_))
  by_cases hi : i < N
  · -- The coefficient of `t^{N-1-i}` is `q^{λᵢ}`.
    have hcoeff (nu : n.Partition) : (∑ j : Fin N, (.C .X : R[X][X]) ^ (ofPartition nu).rowLen j *
        .X ^ (N - 1 - (j : ℕ))).coeff (N - 1 - i) = .X ^ (ofPartition nu).rowLen i := by
      simp only [← Polynomial.C_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [sum_eq_single_of_mem (⟨i, hi⟩ : Fin N) (mem_univ _) fun j _ hj ↦ ite_eq_right fun h ↦
        hj (Fin.ext (by dsimp only; omega)), ite_eq_left rfl]
    have hX := congrArg (fun p ↦ (p.coeff (N - 1 - i)).natDegree) h
    simpa only [hcoeff, Polynomial.natDegree_X_pow] using hX
  · have hzero (nu : n.Partition) (hnu : nu.parts.card ≤ N) : (ofPartition nu).rowLen i = 0 :=
      Nat.eq_zero_of_not_pos fun h ↦ hi ((rowLen_ofPartition_pos_iff.1 h).trans_le hnu)
    rw [hzero lam hlam, hzero mu hmu]

open scoped PartitionLex in
/-- `D_N^r` as an endomorphism of the symmetric polynomials of degree `n`. Its matrix in the basis
of the monomial symmetric polynomials is upper triangular for the lexicographic order. -/
private theorem exists_end_algebraMap_eq_difference (q t : R) (r n : ℕ) :
    ∃ T : Module.End R (symmetricHomogeneousSubmodule (Fin N) R n),
      (∀ p, algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (T p : MvPolynomial (Fin N) R) =
        difference q t r p) ∧
      (LinearMap.toMatrix (msymmBasis (Fin N) R n) (msymmBasis (Fin N) R n) T).IsUpperTriangular ∧
      ∀ lam, LinearMap.toMatrix (msymmBasis (Fin N) R n) (msymmBasis (Fin N) R n) T lam lam =
        ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
          q ^ (ofPartition lam.val).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r := by
  choose c hc hcdiag hcdiff using
    exists_algebraMap_sum_smul_msymm_eq_difference_msymm (R := R) (n := n) (N := N) q t r
  let b := msymmBasis (Fin N) R n
  let T : Module.End R (symmetricHomogeneousSubmodule (Fin N) R n) := b.constr R fun lam ↦
    ⟨∑ mu, c lam mu • msymm (Fin N) R mu, Submodule.sum_mem _ fun mu _ ↦
      Submodule.smul_mem _ _ (msymm_mem_symmetricHomogeneousSubmodule mu)⟩
  have hTb (lam) : (T (b lam) : MvPolynomial (Fin N) R) =
      ∑ mu, c lam mu • msymm (Fin N) R mu := by rw [b.constr_basis]
  have hentry (mu lam) : LinearMap.toMatrix b b T mu lam = c lam mu := by
    rw [LinearMap.toMatrix_apply, msymmBasis_repr_apply, hTb, coeff_sum]
    simp [coeff_msymm_partWeight R _ mu.val mu.property]
  let D : MvPolynomial (Fin N) R →ₗ[R] FractionRing (MvPolynomial (Fin N) R) :=
    { toFun := difference q t r
      map_add' := difference_add q t r
      map_smul' := fun a f ↦ by
        rw [smul_eq_C_mul, difference_C_mul, RingHom.id_apply, Algebra.smul_def] }
  refine ⟨T, fun p ↦ ?_, fun mu lam hlt ↦ ?_, fun lam ↦ (hentry lam lam).trans (hcdiag lam)⟩
  · have h : (IsScalarTower.toAlgHom R _ (FractionRing (MvPolynomial (Fin N) R))).toLinearMap ∘ₗ
        (Submodule.subtype _) ∘ₗ T = D ∘ₗ Submodule.subtype _ := b.ext fun lam ↦ by
      simpa [D, hTb, b] using hcdiff lam
    exact LinearMap.congr_fun h p
  · rw [hentry]
    exact by_contra fun hne ↦
      (Nat.Partition.lex_le_of_dominates (hc _ _ hne)).not_gt (Subtype.coe_lt_coe.2 hlt)

/-- Over a field, if `q ∉ {0, 1}` and the diagonal coefficients of `D_N^1` separate the partitions
of `n` with at most `N` parts, then the operators `D_N^r` commute on the symmetric polynomials of
degree `n`: they all commute with `D_N^1`, whose characteristic polynomial is squarefree. -/
private theorem exists_end_algebraMap_eq_difference_and_commute {K : Type*} [Field K] {q : Kˣ}
    (hq : q ≠ 1) {t : K} {n : ℕ}
    (hinj : Set.InjOn (fun lam : n.Partition ↦ ∑ i : Fin N,
      (q : K) ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))) {lam | lam.parts.card ≤ N}) :
    ∃ T : ℕ → Module.End K (symmetricHomogeneousSubmodule (Fin N) K n),
      (∀ r p, algebraMap _ (FractionRing (MvPolynomial (Fin N) K))
        (T r p : MvPolynomial (Fin N) K) = difference (q : K) t r p) ∧
      ∀ r s, Commute (T r) (T s) := by
  choose T hT htri hdiag using
    fun r ↦ exists_end_algebraMap_eq_difference (N := N) (q : K) t r n
  have hone (r : ℕ) : Commute (T 1) (T r) := LinearMap.ext fun p ↦ Subtype.ext <|
    IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) K)) <| by
      simpa only [mul_apply_eq_comp, hT] using
        difference_one_commutes_of_unit hq t r (hT r p) (hT 1 p)
  have hsq : Squarefree (T 1).charpoly := by
    open scoped PartitionLex in
    rw [← LinearMap.charpoly_toMatrix (T 1) (msymmBasis (Fin N) K n),
      Matrix.charpoly_of_isUpperTriangular _ (htri 1)]
    refine (Polynomial.separable_prod_X_sub_C_iff.2 fun lam mu h ↦ Subtype.ext ?_).squarefree
    simp only [hdiag, Multiset.esymm_one] at h
    exact hinj (by simpa using lam.property) (by simpa using mu.property) h
  exact ⟨T, hT, fun r s ↦ Module.End.commute_of_commute_of_commute
    (LinearMap.minpoly_eq_charpoly_of_squarefree hsq) (hone r) (hone s)⟩

/-- The commutation of `D_N^r` and `D_N^s` over a field, when `q ∉ {0, 1}` and the diagonal
coefficients of `D_N^1` separate the partitions with at most `N` parts of each size. -/
private theorem difference_commutes_of_injOn {K : Type*} [Field K] {q : Kˣ} (hq : q ≠ 1) {t : K}
    (hinj : ∀ n : ℕ, Set.InjOn (fun lam : n.Partition ↦ ∑ i : Fin N,
      (q : K) ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))) {lam | lam.parts.card ≤ N})
    (r s : ℕ) {f g h : MvPolynomial (Fin N) K} (hf : f.IsSymmetric)
    (hg : algebraMap _ (FractionRing (MvPolynomial (Fin N) K)) g = difference (q : K) t r f)
    (hh : algebraMap _ (FractionRing (MvPolynomial (Fin N) K)) h = difference (q : K) t s f) :
    (difference (q : K) t s g : FractionRing (MvPolynomial (Fin N) K)) =
      difference (q : K) t r h := by
  choose T hT hcomm using
    fun n ↦ exists_end_algebraMap_eq_difference_and_commute (N := N) hq (hinj n)
  let p (d : ℕ) : symmetricHomogeneousSubmodule (Fin N) K d :=
    ⟨homogeneousComponent d f, mem_symmetricHomogeneousSubmodule.2
      ⟨fun e ↦ by rw [rename_homogeneousComponent, hf e], homogeneousComponent_isHomogeneous d f⟩⟩
  -- Compute `D_N^r f` one homogeneous component at a time.
  have hsum {r : ℕ} {g : MvPolynomial (Fin N) K}
      (hg : algebraMap _ (FractionRing (MvPolynomial (Fin N) K)) g = difference (q : K) t r f) :
      g = ∑ d ∈ range (f.totalDegree + 1), (T d r (p d) : MvPolynomial (Fin N) K) := by
    refine IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) K)) ?_
    rw [hg, map_sum]
    simp only [hT, p, ← difference_sum, sum_homogeneousComponent]
  rw [hsum hg, hsum hh, difference_sum, difference_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← hT, ← hT, ← mul_apply_eq_comp, ← mul_apply_eq_comp, (hcomm d r s).eq]

/-! ### Specialization to all parameters -/

/-- **Macdonald's difference operators commute** on symmetric polynomials: if `f` is symmetric and
`g` and `h` are the polynomials `D_N^r f` and `D_N^s f`, then `D_N^s g = D_N^r h`. This holds over
every commutative domain and for all values of the parameters `q` and `t`. -/
theorem difference_commutes (q t : R) (r s : ℕ) {f g h : MvPolynomial (Fin N) R}
    (hf : f.IsSymmetric)
    (hg : algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) g = difference q t r f)
    (hh : algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) h = difference q t s f) :
    (difference q t s g : FractionRing (MvPolynomial (Fin N) R)) = difference q t r h := by
  -- Replace `q` and `t` by the indeterminates `Q = X` and `Y` of `R[X][Y]`.
  let Q : R[X][X] := .C .X
  let ι : R →+* R[X][X] := Polynomial.C.comp Polynomial.C
  let ev : R[X][X] →+* R := Polynomial.evalEvalRingHom q t
  have hfs : (map ι f).IsSymmetric := hf.map ι
  obtain ⟨g', hgs, hg'⟩ := difference_preserves Q .X r (map ι f) hfs
  obtain ⟨h', hhs, hh'⟩ := difference_preserves Q .X s (map ι f) hfs
  obtain ⟨u, -, hu⟩ := difference_preserves Q .X s g' hgs
  obtain ⟨v, -, hv⟩ := difference_preserves Q .X r h' hhs
  -- Over the fraction field `F` of `R[X][Y]`, the operators commute for these parameters.
  have huv : u = v := by
    let F := FractionRing R[X][X]
    have hinj := IsFractionRing.injective R[X][X] F
    let ξ : Fˣ := Units.mk0 (algebraMap R[X][X] F Q)
      ((map_ne_zero_iff _ hinj).2 (Polynomial.C_ne_zero.2 Polynomial.X_ne_zero))
    have hξ : ξ ≠ 1 := fun h ↦ Polynomial.X_ne_C (1 : R) (Polynomial.C_injective
      (hinj (by simpa [ξ, Q] using congrArg Units.val h)))
    refine map_injective _ hinj (IsFractionRing.injective _
      (FractionRing (MvPolynomial (Fin N) F)) ?_)
    rw [algebraMap_map_eq_difference_map _ hu, algebraMap_map_eq_difference_map _ hv]
    refine difference_commutes_of_injOn hξ (fun n lam hlam mu hmu h ↦ ?_) r s (hfs.map _)
      (algebraMap_map_eq_difference_map _ hg') (algebraMap_map_eq_difference_map _ hh')
    exact injOn_sum_C_X_pow_mul_X_pow hlam hmu (hinj (by simpa [ξ, Q] using h))
  -- Evaluate at `X = q` and `Y = t`.
  have hspec {k : ℕ} {a b : MvPolynomial (Fin N) R[X][X]}
      (h : algebraMap _ (FractionRing (MvPolynomial (Fin N) R[X][X])) b =
        difference Q .X k a) :
      algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (map ev b) =
        difference q t k (map ev a) := by
    simpa [ev, Q] using algebraMap_map_eq_difference_map ev h
  have hf' : map ev (map ι f) = f := by
    rw [MvPolynomial.map_map, show ev.comp ι = RingHom.id R by ext; simp [ev, ι], map_id]
  have hinj := IsFractionRing.injective (MvPolynomial (Fin N) R)
    (FractionRing (MvPolynomial (Fin N) R))
  have hg'' : map ev g' = g := hinj ((hspec hg').trans (by rw [hf', hg]))
  have hh'' : map ev h' = h := hinj ((hspec hh').trans (by rw [hf', hh]))
  rw [← hg'', ← hh'', ← hspec hu, ← hspec hv, huv]

end TauCeti.Macdonald
