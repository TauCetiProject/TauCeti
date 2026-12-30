/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.RingTheory.HahnSeries.Multiplication
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.Data.Matrix.DotProduct

/-!
# Multiplication of Laurent series

A coefficient of a product is a finite convolution over the interval determined by lower
order bounds on its factors. This form of the coefficient formula is useful when the bounds
are specified in advance, rather than extracted from the supports. In particular the coefficient is
the sum of the full bilateral convolution series, which has finitely many nonzero terms
(`LaurentSeries.hasSum_coeff_mul`). This compares products of Laurent series with convolution
products of convergent bilateral series.

Over a reduced semiring, the order of a power of a nonzero Laurent series is the exponent
times its integer order. In particular, a power greater than one strictly lowers a negative
order.
These formulas compare poles of a Laurent series and its powers.
-/

public section

open scoped LaurentSeries PowerSeries

namespace LaurentSeries

/-- A coefficient of a Laurent-series product is the convolution over any interval containing
all potentially nonzero terms, as determined by lower order bounds on the two factors. -/
theorem coeff_mul_eq_sum {R : Type*} [NonUnitalNonAssocSemiring R] {f g : R⸨X⸩}
    {M N : ℤ} (hf : (M : WithTop ℤ) ≤ f.orderTop) (hg : (N : WithTop ℤ) ≤ g.orderTop)
    (n : ℤ) :
    (f * g).coeff n = ∑ i ∈ Finset.Icc M (n - N), f.coeff i * g.coeff (n - i) := by
  classical
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ ↦ ij.1) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij _
    obtain ⟨hi, hj, hij⟩ := Finset.mem_antidiagonal.mp hij
    exact Finset.mem_Icc.mpr ⟨not_lt.mp fun h ↦
      hi (HahnSeries.le_orderTop_iff_forall.mp hf i (by exact_mod_cast h)),
      by
        have : N ≤ j := not_lt.mp fun h ↦
          hj (HahnSeries.le_orderTop_iff_forall.mp hg j (by exact_mod_cast h))
        omega⟩
  · rintro ⟨i, j⟩ hij _ ⟨i', j'⟩ hij' _ h
    rw [Finset.mem_antidiagonal] at hij hij'
    simp only at h
    ext <;> simp only <;> omega
  · intro i _ hi
    refine ⟨(i, n - i), Finset.mem_antidiagonal.mpr ⟨?_, ?_, by omega⟩, hi, rfl⟩
    · intro h
      exact hi (by simp [h])
    · intro h
      exact hi (by simp [h])
  · rintro ⟨i, j⟩ hij _
    obtain ⟨_, _, hij⟩ := Finset.mem_antidiagonal.mp hij
    have hj : n - i = j := by omega
    simp [hj]

/-- The coefficient of a product of Laurent series is the sum of the bilateral convolution series
of the coefficients, all but finitely many terms of which vanish. The topology on the coefficients
is arbitrary. -/
theorem hasSum_coeff_mul {R : Type*} [NonUnitalNonAssocSemiring R] [TopologicalSpace R]
    (f g : R⸨X⸩) (n : ℤ) :
    HasSum (fun i ↦ f.coeff i * g.coeff (n - i)) ((f * g).coeff n) := by
  have horder (f : R⸨X⸩) : (f.order : WithTop ℤ) ≤ f.orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun j hj ↦
      HahnSeries.coeff_eq_zero_of_lt_order (by exact_mod_cast hj)
  rw [coeff_mul_eq_sum (horder f) (horder g)]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with hi | hi
  · rw [HahnSeries.coeff_eq_zero_of_lt_order hi, zero_mul]
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (sub_lt_comm.1 hi), mul_zero]

end LaurentSeries

namespace TauCeti.VectorValuedModularForm

open Matrix

/-- The finite coefficient pairing selected by lower cutoffs `p` and `q`. -/
noncomputable def finiteCoefficientPairing {R ι : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype ι] (p q : ℤ) (a b : ℤ → ι → R) : R :=
  ∑ n ∈ Finset.Icc p (-q), a n ⬝ᵥ b (-n)

/-- The defining finite-sum equation for `finiteCoefficientPairing`. -/
theorem finiteCoefficientPairing_eq {R ι : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype ι] (p q : ℤ) (a b : ℤ → ι → R) :
    finiteCoefficientPairing p q a b = ∑ n ∈ Finset.Icc p (-q), a n ⬝ᵥ b (-n) :=
  by simp [finiteCoefficientPairing]

/-- The finite coefficient pairing is additive in its first argument. -/
theorem finiteCoefficientPairing_add_left {R ι : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype ι] (p q : ℤ) (a a' b : ℤ → ι → R) :
    finiteCoefficientPairing p q (a + a') b =
      finiteCoefficientPairing p q a b + finiteCoefficientPairing p q a' b := by
  classical
  simp only [finiteCoefficientPairing_eq, Pi.add_apply, add_dotProduct,
    Finset.sum_add_distrib]

/-- The finite coefficient pairing is additive in its second argument. -/
theorem finiteCoefficientPairing_add_right {R ι : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype ι] (p q : ℤ) (a b b' : ℤ → ι → R) :
    finiteCoefficientPairing p q a (b + b') =
      finiteCoefficientPairing p q a b + finiteCoefficientPairing p q a b' := by
  classical
  simp only [finiteCoefficientPairing_eq, Pi.add_apply, dotProduct_add,
    Finset.sum_add_distrib]

/-- The finite coefficient pairing is homogeneous in its first argument. -/
theorem finiteCoefficientPairing_smul_left {S R ι : Type*} [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [IsScalarTower S R R] [Fintype ι]
    (p q : ℤ) (r : S) (a b : ℤ → ι → R) :
    finiteCoefficientPairing p q (r • a) b = r • finiteCoefficientPairing p q a b := by
  classical
  simp only [finiteCoefficientPairing_eq, Pi.smul_apply, smul_dotProduct, Finset.smul_sum]

/-- The finite coefficient pairing is homogeneous in its second argument. -/
theorem finiteCoefficientPairing_smul_right {S R ι : Type*} [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [SMulCommClass S R R] [Fintype ι]
    (p q : ℤ) (r : S) (a b : ℤ → ι → R) :
    finiteCoefficientPairing p q a (r • b) = r • finiteCoefficientPairing p q a b := by
  classical
  simp only [finiteCoefficientPairing_eq, Pi.smul_apply, dotProduct_smul, Finset.smul_sum]

/-- Vector Laurent coefficients give the finite contragredient constant pairing. -/
theorem laurentSeries_coeff_zero_sum_mul_eq_finiteCoefficientPairing
    {R ι : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι] (p q : ℤ)
    (A B : ι → LaurentSeries R) (a b : ℤ → ι → R)
    (hA : ∀ i n, (A i).coeff n = a n i) (hB : ∀ i n, (B i).coeff n = b n i)
    (ha : ∀ n < p, a n = 0) (hb : ∀ n < q, b n = 0) :
    (∑ i, A i * B i).coeff 0 = finiteCoefficientPairing p q a b := by
  classical
  rw [finiteCoefficientPairing_eq]
  calc
    (∑ i, A i * B i).coeff 0 = ∑ i, (A i * B i).coeff 0 := by simp
    _ = ∑ i, ∑ n ∈ Finset.Icc p (-q), (A i).coeff n * (B i).coeff (-n) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [zero_sub] using LaurentSeries.coeff_mul_eq_sum
        (HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ by
          rw [hA]; exact congrFun (ha n (by exact_mod_cast hn)) i)
        (HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ by
          rw [hB]; exact congrFun (hb n (by exact_mod_cast hn)) i) 0
    _ = ∑ n ∈ Finset.Icc p (-q), ∑ i, (A i).coeff n * (B i).coeff (-n) := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ Finset.Icc p (-q), a n ⬝ᵥ b (-n) := by
      simp only [hA, hB, dotProduct]

end TauCeti.VectorValuedModularForm

namespace TauCeti

open _root_.HahnSeries

/-- A Laurent series with order at least `a` factors as `Xᵃ` times a power series. -/
theorem LaurentSeries.exists_single_mul_of_le_orderTop {R : Type*} [Semiring R] {a : ℤ}
    {f : R⸨X⸩} (hf : (a : WithTop ℤ) ≤ f.orderTop) :
    ∃ p : R⟦X⟧, single a 1 * (p : R⸨X⸩) = f := by
  refine ⟨PowerSeries.mk fun n ↦ f.coeff (a + n), ?_⟩
  ext n
  rw [coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with hn
  · exact (le_orderTop_iff_forall.mp hf n (by exact_mod_cast sub_neg.mp hn)).symm
  · simp [Int.natAbs_of_nonneg (le_of_not_gt hn)]

/-- Clear all poles of a rectangular Laurent matrix with one power of the variable. -/
theorem LaurentSeries.exists_map_ofPowerSeries_eq_single_smul
    {R m n : Type*} [Semiring R] (A : Matrix m n R⸨X⸩) (d : ℤ)
    (h : ∀ i j, ((-d : ℤ) : WithTop ℤ) ≤ (A i j).orderTop) :
    ∃ B : Matrix m n R⟦X⟧, B.map (HahnSeries.ofPowerSeries ℤ R) = single d (1 : R) • A := by
  choose p hp using fun i j ↦ LaurentSeries.exists_single_mul_of_le_orderTop (h i j)
  refine ⟨Matrix.of p, ?_⟩
  ext i j : 1
  simp [smul_eq_mul, ← hp i j, ← mul_assoc]

/-- A regularization by a power of the variable remains one after any coefficient map. -/
theorem LaurentSeries.map_ofPowerSeries_map_eq_single_smul
    {R S m n : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S)
    {A : Matrix m n R⸨X⸩} {P : Matrix m n R⟦X⟧} {a : ℤ}
    (hP : P.map (ofPowerSeries ℤ R) = single a (1 : R) • A) :
    (P.map (PowerSeries.map φ)).map (ofPowerSeries ℤ S) =
      single a (1 : S) • A.map (mapRingHom φ) := by
  have he := congrArg (fun M ↦ M.map (mapRingHom (Γ := ℤ) φ)) hP
  rw [Matrix.map_smul' _ _ _ (map_mul (mapRingHom φ)), mapRingHom_single, map_one] at he
  refine Eq.trans ?_ he
  ext i j : 1
  simp only [Matrix.map_apply, mapRingHom_apply, map_ofPowerSeries]

variable {k : Type*} [Semiring k] [IsReduced k] {n : ℕ}

/-- The order of a power of a nonzero Laurent series is the corresponding multiple of its
integer order. -/
theorem laurentSeries_orderTop_pow_of_ne_zero (n : ℕ) {w : k⸨X⸩} (hw : w ≠ 0) :
    (w ^ n).orderTop = ((n : ℤ) * w.order : ℤ) := by
  have : Nontrivial k := by
    rw [← not_subsingleton_iff_nontrivial]
    exact fun _ ↦ hw (Subsingleton.elim _ _)
  rw [orderTop_pow, ← order_eq_orderTop_of_ne_zero hw,
    ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- Raising a Laurent series of negative order to a power greater than one strictly lowers
its order. -/
theorem laurentSeries_orderTop_pow_lt_orderTop_of_order_neg
    (hn : 1 < n) {w : k⸨X⸩} (hw : w.order < 0) :
    (w ^ n).orderTop < w.orderTop := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  rw [laurentSeries_orderTop_pow_of_ne_zero n hw0, ← order_eq_orderTop_of_ne_zero hw0]
  exact_mod_cast (by nlinarith : (n : ℤ) * w.order < w.order)

end TauCeti
