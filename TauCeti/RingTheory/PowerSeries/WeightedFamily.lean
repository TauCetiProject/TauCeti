/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Products of generating series of weighted types

Let `α i` be a family of types with weight functions `w i : α i → ℕ`, and let `c i : α i → R` be
coefficients in a commutative semiring. The generating series of `α i` is `∑ a, c i a * X ^ w i a`.
This file expands a product of such series: the coefficient of `X ^ n` is the sum of
`∏ i, c i (x i)` over the families `x` with `x i : α i` of total weight `n`.

For an infinite index type the product is taken in the coefficientwise topology. It converges
when each `α i` has exactly one element of weight zero, with coefficient one, and only finitely many
elements of all the `α i` together have a given nonzero weight. The families `x` that occur have
nonzero weight at finitely many indices only.

Euler products over the monic irreducible polynomials of a finite field are of this kind, `α i`
being the set of powers of the `i`-th polynomial, weighted by degree. When `α i` is the set of all
partitions, the expansion is the step from conjugacy classes to primary components in the cycle
index of the matrices over a finite field.

## Main results

* `TauCeti.PowerSeries.coeff_prod_mk_finsum_mem`: the coefficients of a finite product.
* `TauCeti.PowerSeries.hasProd_mk_finsum_mem`: the expansion of an infinite product.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.10, proof of Theorem 1.10.4.
* The proof abstracts the steps `coeff_prod_cycleFactorTrunc`,
  `sum_image_orbitType_eq_sum_filter_piFinset` and `coeff_prod_cycleFactor` of
  `EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Colin Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Finset PowerSeries

namespace TauCeti.PowerSeries

variable {ι R : Type*} {α : ι → Type*} [CommSemiring R] {w : ∀ i, α i → ℕ} {c : ∀ i, α i → R}

/-- **Coefficients of a finite product of generating series.** For finitely many types `α i` with
weights `w i`, each weight being taken finitely often, the coefficient of `X ^ n` in
`∏ i, ∑ a, c i a * X ^ w i a` is the sum of `∏ i, c i (x i)` over the families `x` of total
weight `n`. -/
theorem coeff_prod_mk_finsum_mem [Fintype ι] (hw : ∀ i n, {a | w i a = n}.Finite) (n : ℕ) :
    coeff n (∏ i, PowerSeries.mk fun m ↦ ∑ᶠ a ∈ {a | w i a = m}, c i a) =
      ∑ᶠ x ∈ {x : ∀ i, α i | ∑ i, w i (x i) = n}, ∏ i, c i (x i) := by
  classical
  have hfin : {x : ∀ i, α i | ∑ i, w i (x i) = n}.Finite := by
    refine (Set.Finite.pi' fun i ↦ (Set.finite_Iic n).preimage' fun m _ ↦ hw i m).subset ?_
    rintro x rfl i
    exact single_le_sum (f := fun i ↦ w i (x i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  -- Group the families `x` by their weights `l i = w i (x i)`.
  rw [coeff_prod, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (t := finsuppAntidiag univ n)
    (g := fun x : ∀ i, α i ↦ Finsupp.equivFunOnFinite.symm fun i ↦ w i (x i)) (by simp) _)
  refine sum_congr rfl fun l hl ↦ ?_
  simp_rw [coeff_mk, finsum_mem_eq_finite_toFinset_sum _ (hw _ _), prod_univ_sum]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext x
  have hl' : ∑ i, l i = n := (mem_finsuppAntidiag.1 hl).1
  simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_filter,
    Finsupp.ext_iff, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact ⟨fun h ↦ ⟨by simp only [h, hl'], h⟩, And.right⟩

/-- Suppose that each `α i` has exactly one element of weight zero, and that every index carrying an
element of nonzero weight at most `n` lies in the finite set `s`. Then restriction to `s` is a
bijection from the families of total weight `n`, of nonzero weight at finitely many indices, onto
the families over `s` of total weight `n`. -/
private theorem bijOn_restrict (hw : ∀ i, ∃! a, w i a = 0) {s : Finset ι} {n : ℕ}
    (hs : ∀ i a, w i a ≠ 0 → w i a ≤ n → i ∈ s) :
    Set.BijOn (fun (x : ∀ i, α i) (i : s) ↦ x i)
      {x | {i | w i (x i) ≠ 0}.Finite ∧ ∑ᶠ i, w i (x i) = n}
      {x | ∑ i : s, w i (x i) = n} := by
  classical
  have hzero {x : ∀ i, α i} (hx : {i | w i (x i) ≠ 0}.Finite ∧ ∑ᶠ i, w i (x i) = n) {i : ι}
      (hi : i ∉ s) : w i (x i) = 0 := by
    by_contra h
    exact hi <| hs i _ h <| hx.2 ▸ single_le_finsum i hx.1 fun _ ↦ Nat.zero_le _
  have hsum {x : ∀ i, α i} (h : ∀ i ∉ s, w i (x i) = 0) :
      ∑ᶠ i, w i (x i) = ∑ i : s, w i (x i) := by
    rw [sum_coe_sort s fun i ↦ w i (x i)]
    exact finsum_eq_sum_of_support_subset _ fun i hi ↦ by_contra fun his ↦ hi (h i his)
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hsum fun i ↦ hzero hx).symm.trans hx.2
  · funext i
    by_cases hi : i ∈ s
    · exact congrFun hxy ⟨i, hi⟩
    · exact (hw i).unique (hzero hx hi) (hzero hy hi)
  · choose z hz _ using hw
    let y : ∀ i, α i := fun i ↦ if h : i ∈ s then x ⟨i, h⟩ else z i
    have hy : ∀ i ∉ s, w i (y i) = 0 := fun i hi ↦ by simp [y, hi, hz]
    have hyx : (fun i : s ↦ y i) = x := by
      funext i
      simp [y]
    refine ⟨y, ⟨s.finite_toSet.subset fun i hi ↦ by_contra fun his ↦ hi (hy i his), ?_⟩, hyx⟩
    rw [hsum hy, ← hx.out, ← hyx]

open PowerSeries.WithPiTopology in
/-- **Expansion of an infinite product of generating series.** Let the types `α i` have weights
`w i` such that each `α i` has exactly one element of weight zero, whose coefficient is one, and
such that for each `n` only finitely many elements of all the `α i` together have nonzero weight at
most `n`. Then `∏ i, ∑ a, c i a * X ^ w i a` converges in the coefficientwise topology, for every
topology on the coefficients, and the coefficient of `X ^ n` in the product is the sum of
`∏ i, c i (x i)` over the families `x`, of nonzero weight at finitely many `i`, of total
weight `n`. -/
theorem hasProd_mk_finsum_mem [TopologicalSpace R] (hw : ∀ i, ∃! a, w i a = 0)
    (hfin : ∀ n, {p : Σ i, α i | w p.1 p.2 ≠ 0 ∧ w p.1 p.2 ≤ n}.Finite)
    (hc : ∀ i a, w i a = 0 → c i a = 1) :
    HasProd (fun i ↦ PowerSeries.mk fun m ↦ ∑ᶠ a ∈ {a | w i a = m}, c i a)
      (PowerSeries.mk fun n ↦
        ∑ᶠ x ∈ {x : ∀ i, α i | {i | w i (x i) ≠ 0}.Finite ∧ ∑ᶠ i, w i (x i) = n},
          ∏ᶠ i, c i (x i)) := by
  classical
  have hfiber (i : ι) (n : ℕ) : {a | w i a = n}.Finite := by
    obtain rfl | hn := eq_or_ne n 0
    · exact Set.Subsingleton.finite fun a ha b hb ↦ (hw i).unique ha hb
    · exact ((hfin n).preimage sigma_mk_injective.injOn).subset fun a ha ↦
        ⟨ha.out.trans_ne hn, ha.out.le⟩
  rw [HasProd, tendsto_iff_coeff_tendsto]
  refine fun n ↦ tendsto_atTop_of_eventually_const
    (i₀ := (hfin n).toFinset.image Sigma.fst) fun s hs ↦ ?_
  have hs' (i : ι) (a : α i) (h0 : w i a ≠ 0) (hn : w i a ≤ n) : i ∈ s :=
    hs <| mem_image.2 ⟨⟨i, a⟩, (hfin n).mem_toFinset.2 ⟨h0, hn⟩, rfl⟩
  rw [coeff_mk, ← prod_coe_sort, coeff_prod_mk_finsum_mem fun i : s ↦ hfiber i]
  refine (finsum_mem_eq_of_bijOn _ (bijOn_restrict hw hs') fun x hx ↦ ?_).symm
  rw [prod_coe_sort s fun i ↦ c i (x i)]
  refine finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ by_contra fun his ↦ hi <| hc i _ ?_
  by_contra h
  exact his <| hs' i _ h <| hx.2 ▸ single_le_finsum i hx.1 fun _ ↦ Nat.zero_le _

end TauCeti.PowerSeries
