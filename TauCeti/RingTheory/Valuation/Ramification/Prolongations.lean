/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.Ramification.ResidueDegree
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Integral.Prufer
import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValueGroupTransport

/-!
# The fundamental inequality for all prolongations of a valuation

Let `V` be a valuation subring of a field `K`, of any height, and let `L / K` be a finite extension.
The *prolongations* of `V` to `L` are the valuation subrings `W` of `L` with `W ∩ K = V`; there are
finitely many. With `e(W/V)` the ramification index and `f(W/V)` the residue degree of `W`, the
**fundamental inequality** states that

`∑ e(W/V) · f(W/V) ≤ [L : K]`,

the sum over all prolongations. Extensions for which it is an equality are studied in
`TauCeti.RingTheory.Valuation.Ramification.DefectlessIn`.

## Method

The proof uses neither henselizations nor a reduction to independent valuations. For one
prolongation `W`, there are `e · f` elements of `L` that are valuation independent over `K` for `W`
(`Valuation.HasExtension.exists_valuationIndependent_fin`). The families for different `W` become
linearly independent together once each member `x` of the family of `W` has a smaller value at every
other prolongation than at `W`
(`Valuation.ValuationIndependent.linearIndependent_sigma`).

To compare values at different prolongations, let `n` be the product of the ramification indices.
The `n`-th power of the value of every `x ∈ L` is the value of an element of `K`, so each `W` is
the valuation ring of a valuation `u` on `L` that takes its values in the same group as the
valuation of `K` and restricts to the `n`-th power of the latter
(`Valuation.HasExtension.exists_isEquiv_map_algebraMap_eq_pow`). These valuations agree on `K`.

It remains to multiply the family of `W` by an element `z` of value `1` at `W` that makes all its
members small elsewhere (`Valuation.exists_map_eq_one_and_forall_map_mul_lt`).

## Main results

* `Valuation.HasExtension.sum_ramificationIdx_mul_residueDegree_le_finrank`: the fundamental
  inequality for finitely many pairwise inequivalent extensions of a valuation.
* `ValuationSubring.finsum_ramificationIdx_mul_residueDegree_le_finrank`: **the fundamental
  inequality** for all prolongations of a valuation subring.
* `ValuationSubring.finsum_ramificationIdx_mul_residueDegree_tower`: in a tower `M / L / K`, the sum
  for `M / K` in terms of those for `L / K` and `M / L`.

## References

* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005,
  Theorem 3.3.4.
* N. Bourbaki, *Commutative Algebra*, Chapter VI, §8, no. 3, Theorem 1.
* F.-V. Kuhlmann, *A classification of Artin–Schreier defect extensions and characterizations of
  defectless fields*, Illinois J. Math. 54 (2010), 397–448, (1.2).
-/

public section

open Module

namespace Valuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable [FiniteDimensional K L]

/-- **The fundamental inequality for several extensions of a valuation**: for finitely many pairwise
inequivalent valuations `v i` on a finite extension `L / K` that extend a valuation `vK` on `K`,
`∑ eᵢ · fᵢ ≤ [L : K]`, where `eᵢ` is the ramification index and `fᵢ` the residue degree of `v i`. -/
theorem HasExtension.sum_ramificationIdx_mul_residueDegree_le_finrank {ι Γ₀ : Type*} [Fintype ι]
    {Γ : ι → Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [∀ i, LinearOrderedCommGroupWithZero (Γ i)] (vK : Valuation K Γ₀)
    (v : ∀ i, Valuation L (Γ i)) [∀ i, vK.HasExtension (v i)]
    (hne : Pairwise fun i j ↦ ¬ (v i).IsEquiv (v j)) :
    ∑ i, (v i).ramificationIdx K * (v i).residueDegree K ≤ finrank K L := by
  classical
  -- Replace the `v i` by equivalent valuations `u i` with values in the value group of `K`.
  let n := ∏ i, (v i).ramificationIdx K
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ (v i).ramificationIdx_pos.ne'
  have hpow (i : ι) (x : L) : ∃ a : K, v i (algebraMap K L a) = v i x ^ n :=
    (v i).exists_map_algebraMap_eq_pow_of_ramificationIdx_dvd x
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  choose u huv huK using fun i ↦ exists_isEquiv_map_algebraMap_eq_pow vK (v i) hn (hpow i)
  have hu (i j : ι) (a : K) : u i (algebraMap K L a) = u j (algebraMap K L a) := by
    rw [huK, huK]
  -- Each `v i` has a valuation independent family with `e i * f i` members. Multiply it by an
  -- element of value `1` for `u i` which makes its members small for the other `u j`.
  choose b hb0 hb using fun i ↦
    exists_valuationIndependent_fin ((v i).comap (algebraMap K L)) (v i)
  choose z hz1 hz using fun i ↦ exists_map_eq_one_and_forall_map_mul_lt (fun j ↦ hu j i)
    (fun j hj h ↦ hne hj ((huv j).symm.trans (h.trans (huv i)))) (Finset.univ.image (b i))
  have hval (i : ι) (k) : u i (z i * b i k) = u i (b i k) := by rw [map_mul, hz1, one_mul]
  have hli := ValuationIndependent.linearIndependent_sigma (u := u) (b := fun i k ↦ z i * b i k)
    (fun i ↦ ((huv i).valuationIndependent_iff.2 (hb i)).mul_left (z i))
    (fun i k ↦ (hval i k).trans_ne ((u i).ne_zero_iff.2 (hb0 i k))) hu
    fun i j hij k ↦ (hval j k).symm ▸
      hz j i hij _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)) (hb0 j k)
  simpa only [residueDegree_def, Fintype.card_sigma, Fintype.card_fin] using
    hli.fintype_card_le_finrank

end Valuation

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **The fundamental inequality**: for a finite extension `L / K` and a valuation subring `V` of
`K`, `∑ e(W/V) · f(W/V) ≤ [L : K]`, the sum over the prolongations `W` of `V` to `L`, of which there
are finitely many (`ValuationSubring.finite_setOf_comap_eq`). -/
theorem finsum_ramificationIdx_mul_residueDegree_le_finrank [FiniteDimensional K L]
    (V : ValuationSubring K) :
    ∑ᶠ W : {W : ValuationSubring L // W.comap (algebraMap K L) = V},
      W.val.valuation.ramificationIdx K * W.val.valuation.residueDegree K ≤ finrank K L := by
  have := (finite_setOf_comap_eq V (L := L)).to_subtype
  let _ := Fintype.ofFinite {W : ValuationSubring L // W.comap (algebraMap K L) = V}
  have (W : {W : ValuationSubring L // W.comap (algebraMap K L) = V}) :=
    hasExtension_valuation_of_comap_eq W.property
  rw [finsum_eq_sum_of_fintype]
  refine Valuation.HasExtension.sum_ramificationIdx_mul_residueDegree_le_finrank V.valuation
    (fun W : {W : ValuationSubring L // W.comap (algebraMap K L) = V} ↦ W.val.valuation)
    fun W W' hne h ↦ hne (Subtype.ext ?_)
  simpa using (Valuation.isEquiv_iff_valuationSubring _ _).1 h

section Tower

variable {M : Type*} [Field M] [Algebra K M]

/-- **The sum of the fundamental inequality in a tower** `M / L / K` with `M / K` finite: the sum
over the prolongations of `V` to `M` is
`∑ e(W/V) · f(W/V) · ∑ e(U/W) · f(U/W)`, the outer sum over the prolongations `W` of `V` to `L` and
the inner one over the prolongations `U` of `W` to `M`. -/
theorem finsum_ramificationIdx_mul_residueDegree_tower [FiniteDimensional K M]
    (V : ValuationSubring K) (L : Type*) [Field L] [Algebra K L] [Algebra L M]
    [IsScalarTower K L M] :
    ∑ᶠ U : {U : ValuationSubring M // U.comap (algebraMap K M) = V},
        U.val.valuation.ramificationIdx K * U.val.valuation.residueDegree K =
      ∑ᶠ W : {W : ValuationSubring L // W.comap (algebraMap K L) = V},
        W.val.valuation.ramificationIdx K * W.val.valuation.residueDegree K *
          ∑ᶠ U : {U : ValuationSubring M // U.comap (algebraMap L M) = W},
            U.val.valuation.ramificationIdx L * U.val.valuation.residueDegree L := by
  have : FiniteDimensional K L := .left K L M
  have : FiniteDimensional L M := .right K L M
  have := (finite_setOf_comap_eq V (L := L)).to_subtype
  have (W : ValuationSubring L) := (finite_setOf_comap_eq W (L := M)).to_subtype
  let _ := Fintype.ofFinite {W : ValuationSubring L // W.comap (algebraMap K L) = V}
  let _ (W : ValuationSubring L) :=
    Fintype.ofFinite {U : ValuationSubring M // U.comap (algebraMap L M) = W}
  -- Group the prolongations of `V` to `M` by their restrictions to `L`.
  have hE (U : ValuationSubring M) : U.comap (algebraMap K M) = V ↔
      (U.comap (algebraMap L M)).comap (algebraMap K L) = V := by
    rw [comap_comap_algebraMap]
  let E := Equiv.sigmaSubtypeFiberEquivSubtype (fun U : ValuationSubring M ↦
    U.comap (algebraMap L M)) (q := fun W ↦ W.comap (algebraMap K L) = V) hE
  rw [← finsum_comp_equiv E]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun U _ ↦ ?_
  have := hasExtension_valuation_of_comap_eq U.property
  have hU : (E ⟨W, U⟩).val = U.val := rfl
  rw [hU, Valuation.ramificationIdx_tower K W.val.valuation U.val.valuation,
    Valuation.residueDegree_tower K W.val.valuation U.val.valuation]
  exact mul_mul_mul_comm _ _ _ _

end Tower

end ValuationSubring
