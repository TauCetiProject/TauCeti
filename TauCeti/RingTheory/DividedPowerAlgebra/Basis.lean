/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.Augmentation
public import TauCeti.RingTheory.DividedPowerAlgebra.DirectSum
public import TauCeti.RingTheory.DividedPowerAlgebra.RankOne
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The divided monomial basis of a divided power algebra

For a family `v : ι → M` of vectors of a module over a commutative semiring `R` and an exponent
`e : ι →₀ ℕ`, the *divided monomial* `v^[e] = ∏ᵢ dp R (e i) (v i)` is an element of the divided
power algebra `Γ_R(M)`. Divided monomials multiply by
`v^[e] * v^[f] = (∏ᵢ (e i + f i).choose (e i)) • v^[e + f]`, they are homogeneous of degree
`∑ᵢ e i`, and the augmentation sends `v^[e]` to `1` if `e = 0` and to `0` otherwise.

When `b` is a basis of `M` over a commutative ring, the divided monomials `b^[e]` form a basis of
`Γ_R(M)`, indexed by `ι →₀ ℕ`. So the divided power algebra of a free module is free, and
`Γ_R(R^(ι))` is the divided power polynomial algebra `R⟨xᵢ : i ∈ ι⟩` with `xᵢ^[n] = dp R n (b i)`.
No factorial is inverted: over `𝔽_p` one has `(b i)^[1] ^ p = p! • (b i)^[p] = 0`, while
`(b i)^[p]` is a basis vector. The basis vectors with `e ≠ 0` lie in the augmentation ideal, and
the coefficient of `b^[0] = 1` is the augmentation. The divided power `dp R n m` of
`m = ∑ᵢ aᵢ b i` has the coordinates `∏ᵢ aᵢ ^ (e i)` on the monomials of degree `n`.

## Main declarations

* `DividedPowerAlgebra.dpMonomial v e`: the divided monomial `v^[e]`.
* `DividedPowerAlgebra.dpMonomial_mul_dpMonomial`: the product of two divided monomials.
* `DividedPowerAlgebra.dp_linearCombination`: the expansion of `dp R n (∑ᵢ aᵢ v i)` in divided
  monomials.
* `DividedPowerAlgebra.linearIndependent_dpMonomial`: divided monomials in a basis are linearly
  independent.
* `Module.Basis.dividedPowerAlgebra b`: the basis `e ↦ b^[e]` of `Γ_R(M)`, and the instance
  `DividedPowerAlgebra.instFree` that `Γ_R(M)` is free whenever `M` is.
* `Module.Basis.dividedPowerAlgebra_repr_apply_zero_eq_augmentation`: the coefficient of `1` is
  the augmentation.

## Implementation notes

The spanning statement is Mathlib's `DividedPowerAlgebra.submodule_span_prod_dp_eq_top`. For
linear independence, a finite set of exponents involves only a finite set `T` of basis vectors.
The projection of `M` onto the coordinates in `T` sends `b^[e]` either to zero or to a divided
monomial of `Γ_R(⨁_{i ∈ T} R)`. That algebra is the tensor product of rank-one divided power
algebras (`DividedPowerAlgebra.directSumEquiv`), each with the basis
`DividedPowerAlgebra.basisDpAtOne`, and the divided monomials there are the tensor products of
basis vectors.

## References

* [N. Roby, *Lois polynômes et lois formelles en théorie des modules* (1963), Théorème IV.2]
  [Roby-1963]
* [Stacks: Divided power algebra, Lemma 07H5 and Remark 07H6](https://stacks.math.columbia.edu/tag/07H5)
* Mathlib's `DividedPowerAlgebra`, with its spanning lemma
  `DividedPowerAlgebra.submodule_span_prod_dp_eq_top`, is the formalization of
  A. Chambert-Loir and M. I. de Frutos-Fernández.
-/

public section

noncomputable section

open Finsupp Module DirectSum

namespace DividedPowerAlgebra

section CommSemiring

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

variable (R) in
/-- The divided monomial `v^[e] = ∏ᵢ dp R (e i) (v i)` of a family of vectors `v : ι → M` with
exponent `e : ι →₀ ℕ`. -/
def dpMonomial (v : ι → M) (e : ι →₀ ℕ) : DividedPowerAlgebra R M :=
  e.prod fun i k ↦ dp R k (v i)

theorem dpMonomial_def (v : ι → M) (e : ι →₀ ℕ) :
    dpMonomial R v e = e.prod fun i k ↦ dp R k (v i) :=
  (rfl)

/-- Over a finite index type, a divided monomial is the product of all its factors. -/
theorem dpMonomial_eq_prod [Fintype ι] (v : ι → M) (e : ι →₀ ℕ) :
    dpMonomial R v e = ∏ i, dp R (e i) (v i) :=
  prod_fintype _ _ fun _ ↦ dp_zero

@[simp]
theorem dpMonomial_zero (v : ι → M) : dpMonomial R v 0 = 1 :=
  prod_zero_index

@[simp]
theorem dpMonomial_single (v : ι → M) (i : ι) (n : ℕ) :
    dpMonomial R v (single i n) = dp R n (v i) :=
  prod_single_index dp_zero

/-- Divided monomials multiply with a product of binomial coefficients:
`v^[e] * v^[f] = (∏ᵢ (e i + f i).choose (e i)) • v^[e + f]`, the product running over the support
of `e`. -/
theorem dpMonomial_mul_dpMonomial (v : ι → M) (e f : ι →₀ ℕ) :
    dpMonomial R v e * dpMonomial R v f =
      (e.prod fun i k ↦ (k + f i).choose k) • dpMonomial R v (e + f) := by
  classical
  have hs : ∀ g : ι →₀ ℕ, g.support ⊆ e.support ∪ f.support →
      dpMonomial R v g = ∏ i ∈ e.support ∪ f.support, dp R (g i) (v i) := fun g hg ↦
    prod_of_support_subset g hg _ fun _ _ ↦ dp_zero
  rw [hs e Finset.subset_union_left, hs f Finset.subset_union_right, hs _ support_add,
    ← Finset.prod_mul_distrib,
    prod_of_support_subset _ Finset.subset_union_left _ fun _ _ ↦ by simp,
    nsmul_eq_mul, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [dp_mul, nsmul_eq_mul, _root_.add_apply]

/-- The functorial map of divided power algebras sends divided monomials to divided monomials. -/
@[simp]
theorem map_dpMonomial {S N : Type*} [CommSemiring S] [Algebra R S] [AddCommMonoid N] [Module R N]
    [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N) (v : ι → M) (e : ι →₀ ℕ) :
    map S f (dpMonomial R v e) = dpMonomial S (f ∘ v) e := by
  simp [dpMonomial_def, Finsupp.prod, map_apply_dp]

/-- The augmentation sends `v^[0] = 1` to `1` and every other divided monomial to `0`. -/
@[simp]
theorem augmentation_dpMonomial [DecidableEq (ι →₀ ℕ)] (v : ι → M) (e : ι →₀ ℕ) :
    augmentation R M (dpMonomial R v e) = if e = 0 then 1 else 0 := by
  split_ifs with he
  · simp [he]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp he
    rw [dpMonomial_def, Finsupp.prod, map_prod]
    exact Finset.prod_eq_zero (mem_support_iff.mpr hi) (augmentation_dp_of_ne_zero hi _)

/-- Every divided monomial other than `v^[0] = 1` lies in the augmentation ideal. -/
theorem dpMonomial_mem_augmentationIdeal (v : ι → M) {e : ι →₀ ℕ} (he : e ≠ 0) :
    dpMonomial R v e ∈ augmentationIdeal R M := by
  classical
  simp [mem_augmentationIdeal, augmentation_dpMonomial, he]

/-- The divided monomial `v^[e]` is homogeneous of degree `∑ᵢ e i`. -/
theorem dpMonomial_mem_homogeneousSubmodule (v : ι → M) (e : ι →₀ ℕ) :
    dpMonomial R v e ∈ homogeneousSubmodule (R := R) (M := M) e.degree := by
  rw [dpMonomial_def, Finsupp.prod]
  exact prod_dp_mem_homogeneousSubmodule_of_sum_finset_eq e.support v (fun i ↦ e i)
    (degree_apply e).symm

/-- The divided power of a linear combination `∑ᵢ aᵢ v i` is a sum of divided monomials of
degree `n`: `dp R n (∑ᵢ aᵢ v i) = ∑_{|e| = n} (∏ᵢ aᵢ ^ (e i)) • v^[e]`, the sum running over the
exponents supported on the support of `a`. -/
theorem dp_linearCombination [DecidableEq ι] (v : ι → M) (a : ι →₀ R) (n : ℕ) :
    dp R n (linearCombination R v a) =
      ∑ e ∈ a.support.finsuppAntidiag n, (e.prod fun i k ↦ a i ^ k) • dpMonomial R v e := by
  have hsupp : ∀ k ∈ a.support.sym n, (Multiset.toFinsupp (k : Multiset ι)).support ⊆ a.support :=
    fun k hk i hi ↦ Finset.mem_sym_iff.mp hk i (by simpa [Multiset.toFinsupp_support] using hi)
  rw [linearCombination_apply, Finsupp.sum, dp_sum_smul]
  refine Finset.sum_bij' (fun k _ ↦ Multiset.toFinsupp (k : Multiset ι))
    (fun e he ↦ Sym.mk (Finsupp.toMultiset e) (by
      rw [Finsupp.card_toMultiset]
      exact (Finset.mem_finsuppAntidiag'.mp he).1)) (fun k hk ↦ ?_) (fun e he ↦ ?_)
    (fun k _ ↦ by ext1; simp) (fun e _ ↦ by simp) (fun k hk ↦ ?_)
  · refine Finset.mem_finsuppAntidiag'.mpr ⟨?_, hsupp k hk⟩
    have h := Finsupp.card_toMultiset (Multiset.toFinsupp (k : Multiset ι))
    rw [Multiset.toFinsupp_toMultiset, Sym.card_coe] at h
    exact h.symm
  · refine Finset.mem_sym_iff.mpr fun i hi ↦ ?_
    rw [Sym.mem_mk, Finsupp.mem_toMultiset] at hi
    exact (Finset.mem_finsuppAntidiag'.mp he).2 hi
  · rw [dpMonomial_def,
      prod_of_support_subset _ (hsupp k hk) (fun i k ↦ dp R k (v i)) fun _ _ ↦ dp_zero,
      prod_of_support_subset _ (hsupp k hk) (fun i k ↦ a i ^ k) fun _ _ ↦ pow_zero _]
    simp [Multiset.toFinsupp_apply]

/-- Restricting the exponent and the family to a set containing the support of the exponent does
not change a divided monomial. -/
private theorem dpMonomial_subtypeDomain {p : ι → Prop} (v : ι → M)
    {e : ι →₀ ℕ} (he : ∀ i ∈ e.support, p i) :
    dpMonomial R (fun i : Subtype p ↦ v i) (e.subtypeDomain p) = dpMonomial R v e :=
  prod_subtypeDomain_index (h := fun i k ↦ dp R k (v i)) he

/-- If a family `v` spans `M`, then the divided powers `dp R n (v i)` generate `Γ_R(M)` as an
`R`-algebra. -/
theorem adjoin_range_dp_eq_top {v : ι → M} (hv : Submodule.span R (Set.range v) = ⊤) :
    Algebra.adjoin R (Set.range fun p : ℕ × ι ↦ dp R p.1 (v p.2)) = ⊤ := by
  have hdp (m : M) (n : ℕ) :
      dp R n m ∈ Algebra.adjoin R (Set.range fun p : ℕ × ι ↦ dp R p.1 (v p.2)) := by
    induction (hv ▸ Submodule.mem_top : m ∈ Submodule.span R (Set.range v))
      using Submodule.span_induction generalizing n with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      exact Algebra.subset_adjoin ⟨(n, i), rfl⟩
    | zero =>
      rw [dp_null]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | add x y _ _ hx hy => rw [dp_add]; exact sum_mem fun k _ ↦ mul_mem (hx k.1) (hy k.2)
    | smul r x _ hx => rw [dp_smul]; exact Subalgebra.smul_mem _ (hx n) _
  refine eq_top_iff.mpr fun x _ ↦ ?_
  induction x using DividedPowerAlgebra.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ r
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | dp x n m hx => exact mul_mem (hx trivial) (hdp m n)

end CommSemiring

section CommRing

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The divided monomials in the standard basis vectors of `⨁_{i ∈ ι} R`, for finite `ι`, are
linearly independent: they are the tensor products of the basis vectors `dp R n 1` of the
rank-one factors. -/
private theorem linearIndependent_dpMonomial_lof [Finite ι] [DecidableEq ι] :
    LinearIndependent R (dpMonomial R fun i : ι ↦ lof R ι (fun _ ↦ R) i 1) := by
  have := Fintype.ofFinite ι
  let B := Basis.piTensorProduct fun _ : ι ↦ basisDpAtOne R
  have key : ∀ e : ι →₀ ℕ, dpMonomial R (fun i : ι ↦ lof R ι (fun _ ↦ R) i 1) e =
      (directSumEquiv R fun _ : ι ↦ R).symm (B e) := by
    intro e
    simp only [B, Basis.piTensorProduct_apply, basisDpAtOne_apply, directSumEquiv_symm_tprod,
      dpMonomial_eq_prod, map_apply_dp]
  refine LinearIndependent.of_comp (directSumEquiv R fun _ : ι ↦ R).toAlgHom.toLinearMap ?_
  convert B.linearIndependent.comp (fun e : ι →₀ ℕ ↦ ⇑e) DFunLike.coe_injective using 1
  funext e
  simp [key]

/-- The divided monomials `b^[e]` in a basis `b` of `M` are linearly independent in `Γ_R(M)`. -/
theorem linearIndependent_dpMonomial (b : Basis ι R M) :
    LinearIndependent R (dpMonomial R b) := by
  classical
  -- The monomials supported on a finite set `T` of indices are linearly independent: project
  -- `M` onto the coordinates in `T`.
  have hT : ∀ T : Finset ι, LinearIndepOn R (dpMonomial R b) {e | e.support ⊆ T} := by
    intro T
    let π : M →ₗ[R] ⨁ _ : T, R := ∑ i : T, (lof R T (fun _ ↦ R) i) ∘ₗ b.coord i
    have hπ : (fun i : T ↦ lof R T (fun _ ↦ R) i 1) = fun i : T ↦ π (b i) := by
      funext i
      simp only [π, LinearMap.sum_apply, LinearMap.comp_apply, Basis.coord_apply,
        Basis.repr_self, single_apply, Subtype.val_inj]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp
    have hinj : Function.Injective
        fun e : {e : ι →₀ ℕ | e.support ⊆ T} ↦ e.val.subtypeDomain (· ∈ T) :=
      (restrictSupportEquiv (T : Set ι) ℕ).injective
    refine LinearIndepOn.of_comp (map R π).toLinearMap ?_
    have h := (linearIndependent_dpMonomial_lof (R := R) (ι := T)).comp _ hinj
    rw [hπ] at h
    -- `LinearIndepOn` is the linear independence of the family restricted to the set
    rw [LinearIndepOn]
    convert h using 1
    funext e
    rw [Function.comp_apply, Function.comp_apply, dpMonomial_subtypeDomain (fun i ↦ π (b i))
      fun i hi ↦ e.property hi]
    simp [map_dpMonomial, Function.comp_def]
  refine linearIndependent_iff_linearIndepOn_finset.mpr fun s ↦ ?_
  exact (hT (s.biUnion support)).mono fun e he ↦ Finset.subset_biUnion_of_mem _ he

/-- The divided monomial basis `e ↦ b^[e] = ∏ᵢ dp R (e i) (b i)` of the divided power algebra of a
module with basis `b`. -/
def _root_.Module.Basis.dividedPowerAlgebra (b : Basis ι R M) :
    Basis (ι →₀ ℕ) R (DividedPowerAlgebra R M) :=
  .mk (linearIndependent_dpMonomial b) (submodule_span_prod_dp_eq_top b.span_eq).ge

@[simp]
theorem _root_.Module.Basis.dividedPowerAlgebra_apply (b : Basis ι R M) (e : ι →₀ ℕ) :
    b.dividedPowerAlgebra e = dpMonomial R b e :=
  Basis.mk_apply _ _ e

/-- The coordinates of a basis vector `b^[e]` in the divided monomial basis. -/
@[simp]
theorem _root_.Module.Basis.dividedPowerAlgebra_repr_dpMonomial (b : Basis ι R M) (e : ι →₀ ℕ) :
    b.dividedPowerAlgebra.repr (dpMonomial R b e) = single e 1 := by
  rw [← Basis.dividedPowerAlgebra_apply, Basis.repr_self]

/-- The divided power algebra of a free module is free. -/
instance instFree [Module.Free R M] : Module.Free R (DividedPowerAlgebra R M) :=
  .of_basis (Module.Free.chooseBasis R M).dividedPowerAlgebra

/-- The coefficient of the basis vector `b^[0] = 1` is the augmentation. -/
@[simp]
theorem _root_.Module.Basis.dividedPowerAlgebra_repr_apply_zero_eq_augmentation (b : Basis ι R M)
    (z : DividedPowerAlgebra R M) :
    b.dividedPowerAlgebra.repr z 0 = augmentation R M z := by
  classical
  have h : b.dividedPowerAlgebra.coord 0 = (augmentation R M).toLinearMap :=
    b.dividedPowerAlgebra.ext fun e ↦ by
      simp [augmentation_dpMonomial, single_apply, eq_comm]
  simpa using LinearMap.congr_fun h z

/-- The coordinates of a divided power in the divided monomial basis: the coefficient of `b^[e]`
in `dp R n m` is `∏ᵢ mᵢ ^ (e i)` if `e` has degree `n`, and `0` otherwise, where `mᵢ` are the
coordinates of `m` in the basis `b`. -/
theorem _root_.Module.Basis.dividedPowerAlgebra_repr_dp (b : Basis ι R M) (n : ℕ) (m : M)
    (e : ι →₀ ℕ) :
    b.dividedPowerAlgebra.repr (dp R n m) e =
      if e.degree = n then e.prod fun i k ↦ b.repr m i ^ k else 0 := by
  classical
  have hdeg : ∀ f : ι →₀ ℕ, f.support ⊆ (b.repr m).support →
      ∑ i ∈ (b.repr m).support, f i = f.degree := fun f hf ↦
    (Finset.sum_subset hf fun i _ hi ↦ notMem_support_iff.mp hi).symm
  conv_lhs => rw [← b.linearCombination_repr m, dp_linearCombination, map_sum, _root_.sum_apply]
  simp only [map_smul, Basis.dividedPowerAlgebra_repr_dpMonomial, _root_.smul_apply, single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : e.support ⊆ (b.repr m).support
  · simp [hs, hdeg e hs]
  · -- some coordinate of `m` on the support of `e` vanishes, so the product is zero
    obtain ⟨i, hi, hm⟩ := Finset.not_subset.mp hs
    have hprod : (e.prod fun i k ↦ b.repr m i ^ k) = 0 :=
      Finset.prod_eq_zero hi (by simp [notMem_support_iff.mp hm, mem_support_iff.mp hi])
    simp [hs, hprod]

end CommRing

end DividedPowerAlgebra
