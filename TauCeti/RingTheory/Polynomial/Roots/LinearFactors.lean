/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Minpoly.Orbit
public import TauCeti.RingTheory.Polynomial.Roots

/-!
# Linear factors and their multiplicities

For a label at tame level one, its nonzero roots in the algebraic closure already lie in the
ground field when their orders divide the order of the ground field's multiplicative group.
A monic polynomial that splits and has nonzero constant term then has a factorization
indexed by units. Mapping the roots of a split product of powers of linear factors keeps their
multiplicities.

## Main results

* `Polynomial.splits_of_forall_aeval_eq_zero_pow_card_sub_one_eq_one`: the level-one splitting test.
* `Polynomial.Monic.exists_eq_prod_X_sub_C_units_of_splits`: factorization indexed by unit roots.
* `Polynomial.prod_map_aroots_prod_X_sub_C_pow`: the character polynomial of a split product.

Adapted from `src/Lib/LocalGL/Green/LabelCharacters.lean` and
`src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of the community Riemann Hypothesis
repository at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Polynomial

variable {k K : Type*} [Field k] [Finite k] [Field K] [IsAlgClosed K] [Algebra k K]
  {P : k[X]}

/-- Roots in the algebraic closure whose orders divide the order of the ground field's
multiplicative group already lie in the ground field. -/
theorem splits_of_forall_aeval_eq_zero_pow_card_sub_one_eq_one
    (h : ∀ x : K, aeval x P = 0 → x ^ (Nat.card k - 1) = 1) : P.Splits := by
  refine .of_splits_map_of_injective (algebraMap k K).injective (IsAlgClosed.splits _) fun x hx ↦ ?_
  apply (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := k) x).1
  calc
    x ^ Nat.card k = x ^ (Nat.card k - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ Nat.card k from Nat.card_pos)]
    _ = x := by rw [h x (mem_aroots.mp hx).2, one_mul]

omit [Finite k] in
/-- A monic polynomial split over the ground field, with nonzero constant term, is a product
of linear factors indexed by unit roots. -/
theorem Monic.exists_eq_prod_X_sub_C_units_of_splits (hP : P.Monic) (hP₀ : P.coeff 0 ≠ 0)
    (hs : P.Splits) : ∃ x : Fin P.natDegree → kˣ, P = ∏ i, (X - C (x i).val) := by
  let r := P.roots.toList
  have hr : r.length = P.natDegree := by simp [r, hs.natDegree_eq_card_roots]
  let b (i : Fin P.natDegree) : k := r.get (i.cast hr.symm)
  have hb (i) : b i ≠ 0 := by
    have hm : b i ∈ P.roots := Multiset.mem_toList.mp (r.get_mem (i.cast hr.symm))
    intro h
    have he := (mem_roots hP.ne_zero).1 hm
    exact hP₀ (by simpa [h, IsRoot, coeff_zero_eq_eval_zero] using he)
  refine ⟨fun i ↦ Units.mk0 (b i) (hb i), ?_⟩
  have hprod : (r.map fun b ↦ X - C b).prod = ∏ i, (X - C (b i)) := by
    calc
      _ = ((List.ofFn r.get).map fun b ↦ X - C b).prod :=
        congrArg (fun l : List k ↦ (l.map fun b ↦ X - C b).prod) (List.ofFn_get r).symm
      _ = ∏ i : Fin r.length, (X - C (r.get i)) := by
        simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
      _ = _ := Fintype.prod_equiv (finCongr hr) _ _ (by simp [b])
  change P = ∏ i, (X - C (b i))
  rw [← hprod]
  simpa [r] using hs.eq_prod_roots_of_monic hP


/-- For a product of powers of linear factors, applying a function to its roots in an extension
field and forming the resulting polynomial preserves the indicated multiplicities. -/
theorem prod_map_aroots_prod_X_sub_C_pow {ι k K L : Type*} [Fintype ι] [Field k] [Field K]
    [Algebra k K] [CommRing L] (α : ι → k) (e : ι → ℕ) (g : K → L) :
    (((∏ i : ι, (X - C (α i)) ^ e i).aroots K).map fun y ↦ X - C (g y)).prod =
      ∏ i : ι, (X - C (g (algebraMap k K (α i)))) ^ e i := by
  classical
  rw [aroots, Polynomial.map_prod]
  simp_rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  rw [roots_prod_X_sub_C_pow]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.map_add, Multiset.prod_add, ih]
    simp [Multiset.map_nsmul, Multiset.prod_nsmul]

end Polynomial
