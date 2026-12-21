/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.SymmetricPower
public import TauCeti.RingTheory.PowerSeries.WittenSeries
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# The series `Θ_q` of the Witten genus

For a pre-λ structure `Λ` on a commutative ring `R` and `x : R`, this file constructs

`Θ_q(x) = ∏_{n ≥ 1} σ_{qⁿ}(x)`,

the product of the symmetric-power series `σ_t x = λ_{-t}(x)⁻¹`
(`TauCeti.PreLambdaStructure.symSeries`) evaluated at `t = qⁿ`. It is a power series in `q`
with coefficients in `R`. For a real vector bundle `V` of rank `r`, with `R` the K-theory of its
base, the series `Θ_q(V_ℂ - r)` is the twisting series of the Witten genus: the coefficient of
`qⁿ` in the Witten genus of a closed Spin manifold `M` is the index of the Dirac operator twisted
by the `qⁿ`-coefficient of `Θ_q(T_ℂ M - dim M)`.

The `n`-th factor `σ_{qⁿ}(x)` agrees with `1` modulo `qⁿ`, so only the first `m` factors contribute
to the coefficient of `qᵐ`. The series is defined coefficientwise by these finite products
(`TauCeti.PreLambdaStructure.coeff_wittenTheta_of_le`), and it is the infinite product of the
factors in the coefficientwise topology, for any topology on `R`
(`TauCeti.PreLambdaStructure.hasProd_wittenTheta`). Like `σ_t`, it turns sums into products, and
morphisms of pre-λ structures preserve it.

On a sum `l + m - 2` of two line elements minus the rank, when `1` is also a line element, the
factors are `(1 - qⁿ)² / ((1 - l qⁿ) (1 - m qⁿ))`. For the complexification `L ⊕ L*` of a complex
line bundle `L` with first Chern class `x`, where `L*` is the conjugate bundle, the Chern
character sends `L` and `L*` to `eˣ` and `e⁻ˣ`, so it sends `Θ_q(L ⊕ L* - 2)` to
`∏_{n ≥ 1} (1 - qⁿ)² / ((1 - qⁿ eˣ) (1 - qⁿ e⁻ˣ))`, the `q`-dependent part
`TauCeti.wittenQProduct` of the characteristic series `Q(x, q)` of the Witten genus
(`TauCeti.PreLambdaStructure.map_wittenTheta_add_sub_two_eq_wittenQProduct`). This is stated for
any ring homomorphism `R →+* A⟦x⟧` sending the two lines to `eˣ` and `e⁻ˣ`.

## Main definitions

* `TauCeti.PreLambdaStructure.wittenTheta`: the series `Θ_q(x) = ∏_{n ≥ 1} σ_{qⁿ}(x)`.

## Main results

* `TauCeti.PreLambdaStructure.hasProd_wittenTheta`: `Θ_q(x)` is the infinite product of the
  factors `σ_{qⁿ}(x)`.
* `TauCeti.PreLambdaStructure.coeff_one_wittenTheta`: `Θ_q(x) = 1 + x q + O(q²)`.
* `TauCeti.PreLambdaStructure.wittenTheta_add`: `Θ_q(x + y) = Θ_q(x) Θ_q(y)`, with the finite
  sum form `TauCeti.PreLambdaStructure.wittenTheta_sum`.
* `TauCeti.PreLambdaHom.map_wittenTheta`: morphisms of pre-λ structures preserve `Θ_q`.
* `TauCeti.PreLambdaStructure.IsLine.symSeries_add_sub_two_mul`: for line elements `l`, `m`,
  `σ_t(l + m - 2) (1 - l t) (1 - m t) = (1 - t)²`.
* `TauCeti.PreLambdaStructure.map_wittenTheta_add_sub_two_eq_wittenQProduct`: the comparison
  with the `q`-part of the characteristic series of the Witten genus.

## References

* E. Witten, *The index of the Dirac operator in loop space*, in *Elliptic Curves and Modular
  Forms in Algebraic Topology*, Lecture Notes in Math. 1326, Springer (1988), 161–181.
* D. Zagier, *Note on the Landweber–Stong elliptic genus*, ibid., 216–224.
-/

public noncomputable section

open Finset PowerSeries

namespace TauCeti

namespace PreLambdaStructure

variable {R : Type*} [CommRing R] (Λ : PreLambdaStructure R)

/-- The series `Θ_q(x) = ∏_{n ≥ 1} σ_{qⁿ}(x)` of the Witten genus, the product of the
symmetric-power series of `x` at `t = qⁿ` for `n ≥ 1`. Its `qᵐ`-coefficient is that of the
product of the first `m` factors, since the others agree with `1` modulo `qᵐ⁺¹`;
`TauCeti.PreLambdaStructure.hasProd_wittenTheta` shows that it is the limit of the finite
products. -/
def wittenTheta (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ coeff m (∏ n ∈ range m, expand (n + 1) n.succ_ne_zero (Λ.symSeries x))

theorem coeff_wittenTheta (m : ℕ) (x : R) :
    coeff m (Λ.wittenTheta x) =
      coeff m (∏ n ∈ range m, expand (n + 1) n.succ_ne_zero (Λ.symSeries x)) :=
  coeff_mk _ _

/-- The factor `σ_{qⁿ⁺¹}(x)` agrees with `1` modulo `qⁿ⁺¹`. -/
private theorem X_pow_dvd_expand_symSeries_sub_one (n : ℕ) (x : R) :
    X ^ (n + 1) ∣ expand (n + 1) n.succ_ne_zero (Λ.symSeries x) - 1 := by
  simpa using X_pow_dvd_expand_sub_C_constantCoeff (n + 1) n.succ_ne_zero (Λ.symSeries x)

/-- The `qᵐ`-coefficient of `Θ_q(x)` is that of the product of the first `M` factors, for any
`M ≥ m`. -/
theorem coeff_wittenTheta_of_le {m M : ℕ} (h : m ≤ M) (x : R) :
    coeff m (Λ.wittenTheta x) =
      coeff m (∏ n ∈ range M, expand (n + 1) n.succ_ne_zero (Λ.symSeries x)) := by
  rw [coeff_wittenTheta, coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (range_subset_range.2 h)]
  intro n hn
  simp only [mem_sdiff, mem_range, not_lt] at hn
  exact (pow_dvd_pow X (by omega)).trans (X_pow_dvd_expand_symSeries_sub_one Λ n x)

open scoped PowerSeries.WithPiTopology in
/-- **The product converges**: for any topology on `R`, `Θ_q(x)` is the infinite product of the
factors `σ_{qⁿ⁺¹}(x)` in the coefficientwise topology. -/
theorem hasProd_wittenTheta [TopologicalSpace R] (x : R) :
    HasProd (fun n : ℕ ↦ expand (n + 1) n.succ_ne_zero (Λ.symSeries x)) (Λ.wittenTheta x) := by
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun m ↦ range m) fun m n hn ↦ ?_
  simp only [mem_range, not_lt] at hn
  exact (pow_dvd_pow X (by omega)).trans (X_pow_dvd_expand_symSeries_sub_one Λ n x)

@[simp]
theorem constantCoeff_wittenTheta (x : R) : constantCoeff (Λ.wittenTheta x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_wittenTheta]
  simp

/-- The linear coefficient: `Θ_q(x) = 1 + x q + O(q²)`. -/
@[simp]
theorem coeff_one_wittenTheta (x : R) : coeff 1 (Λ.wittenTheta x) = x := by
  rw [coeff_wittenTheta, prod_range_one, expand_one_apply, coeff_one_symSeries]

theorem isUnit_wittenTheta (x : R) : IsUnit (Λ.wittenTheta x) :=
  isUnit_iff_constantCoeff.2 (by simp)

/-- The sum law: `Θ_q(x + y) = Θ_q(x) Θ_q(y)`. -/
theorem wittenTheta_add (x y : R) :
    Λ.wittenTheta (x + y) = Λ.wittenTheta x * Λ.wittenTheta y := by
  ext m
  rw [coeff_wittenTheta, coeff_mul]
  simp_rw [symSeries_add, map_mul, prod_mul_distrib, coeff_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [mem_antidiagonal] at hp
  rw [Λ.coeff_wittenTheta_of_le (M := m) (by omega), Λ.coeff_wittenTheta_of_le (M := m) (by omega)]

@[simp]
theorem wittenTheta_zero : Λ.wittenTheta 0 = 1 := by
  ext m
  simp [coeff_wittenTheta]

theorem wittenTheta_neg_mul (x : R) : Λ.wittenTheta (-x) * Λ.wittenTheta x = 1 := by
  rw [← wittenTheta_add, neg_add_cancel, wittenTheta_zero]

theorem wittenTheta_mul_neg (x : R) : Λ.wittenTheta x * Λ.wittenTheta (-x) = 1 := by
  rw [mul_comm, wittenTheta_neg_mul]

/-- The finite sum law: `Θ_q(∑ᵢ xᵢ) = ∏ᵢ Θ_q(xᵢ)`. -/
theorem wittenTheta_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    Λ.wittenTheta (∑ i ∈ s, f i) = ∏ i ∈ s, Λ.wittenTheta (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, prod_cons, wittenTheta_add, ih]

/-- `Θ_q(n x) = Θ_q(x)ⁿ`. -/
theorem wittenTheta_nsmul (n : ℕ) (x : R) : Λ.wittenTheta (n • x) = Λ.wittenTheta x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, wittenTheta_add, ih, pow_succ]

/-! ### Line elements and the characteristic series of the Witten genus -/

variable {Λ}

/-- For line elements `l` and `m`, when `1` is also a line element,
`σ_t(l + m - 2) = (1 - t)² / ((1 - l t) (1 - m t))`. -/
theorem IsLine.symSeries_add_sub_two_mul {l m : R} (hl : Λ.IsLine l) (hm : Λ.IsLine m)
    (h₁ : Λ.IsLine 1) :
    Λ.symSeries (l + m - 2) * ((1 - C l * X) * (1 - C m * X)) = (1 - X) ^ 2 := by
  have h2 : (2 : R) = ((2 : ℕ) : R) := by norm_num
  rw [h2, symSeries_sub_natCast h₁, symSeries_add]
  linear_combination (Λ.symSeries m * (1 - C m * X) * (1 - X) ^ 2) * hl.symSeries_mul_one_sub +
    (1 - X) ^ 2 * hm.symSeries_mul_one_sub

/-- **The Chern character of `Θ_q(L ⊕ L* - 2)`.** Let `l` and `m` be line elements, with `1` also a
line element, and let `φ : R →+* A⟦x⟧` send `l` to `eˣ` and `m` to `e⁻ˣ`, as the Chern character
does for a complex line bundle with first Chern class `x` and its conjugate. Then `φ` sends
`Θ_q(l + m - 2)` to `∏_{n ≥ 1} (1 - qⁿ)² / ((1 - qⁿ eˣ) (1 - qⁿ e⁻ˣ))`, the `q`-dependent part
`TauCeti.wittenQProduct A` of the characteristic series `Q(x, q)` of the Witten genus. -/
theorem map_wittenTheta_add_sub_two_eq_wittenQProduct {A : Type*} [CommRing A] [Algebra ℚ A]
    (φ : R →+* A⟦X⟧) {l m : R} (hl : Λ.IsLine l) (hm : Λ.IsLine m) (h₁ : Λ.IsLine 1)
    (hφl : φ l = exp A) (hφm : φ m = rescale (-1) (exp A)) :
    PowerSeries.map φ (Λ.wittenTheta (l + m - 2)) = wittenQProduct A := by
  -- Factorwise: both sides times `(1 - qⁿ⁺¹ eˣ) (1 - qⁿ⁺¹ e⁻ˣ)` are `(1 - qⁿ⁺¹)²`.
  have hfac (n : ℕ) : PowerSeries.map φ (expand (n + 1) n.succ_ne_zero (Λ.symSeries (l + m - 2))) =
      wittenFactor A n := by
    have hu : IsUnit ((1 - C (exp A) * X ^ (n + 1)) *
        (1 - C (rescale (-1) (exp A)) * X ^ (n + 1)) : A⟦X⟧⟦X⟧) :=
      isUnit_iff_constantCoeff.2 (by simp)
    refine hu.mul_left_inj.1 ?_
    have h := congrArg (fun f ↦ PowerSeries.map φ (expand (n + 1) n.succ_ne_zero f))
      (hl.symSeries_add_sub_two_mul hm h₁)
    simp only [map_mul, map_sub, map_one, map_pow, expand_C, expand_X, map_C, map_X, hφl,
      hφm] at h
    rw [h, wittenFactor_mul_one_sub_mul_one_sub]
  ext k
  rw [coeff_map, coeff_wittenTheta, ← coeff_map, map_prod, coeff_wittenQProduct_of_le A le_rfl]
  simp_rw [hfac]

end PreLambdaStructure

namespace PreLambdaHom

variable {R S : Type*} [CommRing R] [CommRing S]
variable {Λ : PreLambdaStructure R} {Λ' : PreLambdaStructure S}

/-- A morphism of pre-λ structures carries `Θ_q(x)` to `Θ_q` of the image of `x`. -/
theorem map_wittenTheta (f : PreLambdaHom Λ Λ') (x : R) :
    PowerSeries.map (f : R →+* S) (Λ.wittenTheta x) = Λ'.wittenTheta (f x) := by
  ext m
  rw [coeff_map, PreLambdaStructure.coeff_wittenTheta, PreLambdaStructure.coeff_wittenTheta,
    ← coeff_map, map_prod]
  simp_rw [map_expand, map_symSeries]

end PreLambdaHom

end TauCeti
