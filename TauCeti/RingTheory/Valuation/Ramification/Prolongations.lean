/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.ResidueDegree
import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Integral.Prufer
import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
import TauCeti.RingTheory.Valuation.ValuationSubring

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
members small elsewhere (`Valuation.exists_map_eq_one_and_forall_map_mul_lt`). Given `x ≠ 0`, some
power `x ^ m` has the value at `W` of an element `a` of `K`, so `x ^ m / a` is a unit of `W`. As `W`
is a localization of the integral closure `D` of `V` in `L`, `x ^ m / a = d / s` with `d, s ∈ D` and
`s` a unit of `W`. At any other prolongation `d` and `s` have value at most `1`, so the value of
`(s x) ^ m = s ^ (m - 1) d a` is at most that of `a`. An additional factor that is a unit of `W` and
a nonunit of the other prolongations makes the inequality strict.

## Main results

* `Valuation.HasExtension.exists_isEquiv_map_algebraMap_eq_pow`: valuations of `L` that extend `vK`
  can be replaced by equivalent ones with values in the codomain of `vK` that agree on `K`.
* `Valuation.exists_map_eq_one_and_forall_map_mul_lt`: separation of the prolongations relative to a
  finite set of elements.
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

/-- **Prolongations with values in the base value group.** Let `vL` extend `vK`, and suppose that
the `n`-th power of every value of `vL` is the value of an element of `K`, where `n ≠ 0`. Then `vL`
is equivalent to a valuation `u` with values in the codomain of `vK` that restricts to the `n`-th
power of `vK`. Different extensions of `vK` thereby become comparable. -/
theorem HasExtension.exists_isEquiv_map_algebraMap_eq_pow {K L Γ₀ Γ₁ : Type*}
    [CommRing K] [Ring L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
    (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL] {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : L, ∃ a : K, vL (algebraMap K L a) = vL x ^ n) :
    ∃ u : Valuation L Γ₀, u.IsEquiv vL ∧ ∀ a : K, u (algebraMap K L a) = vK a ^ n := by
  choose f hf using h
  have hle {x y : L} : vK (f x) ≤ vK (f y) ↔ vL x ≤ vL y := by
    rw [← val_map_le_iff vK vL, hf, hf, pow_le_pow_iff_left₀ zero_le zero_le hn]
  let u : Valuation L Γ₀ :=
    { toFun x := vK (f x)
      map_zero' := by
        rw [← map_zero vK, ← val_map_eq_iff vK vL, hf, map_zero, map_zero, map_zero, zero_pow hn]
      map_one' := by
        rw [← map_one vK, ← val_map_eq_iff vK vL, hf, map_one, map_one, map_one, one_pow]
      map_mul' x y := by
        rw [← map_mul, ← val_map_eq_iff vK vL, map_mul, map_mul, hf, hf, hf, map_mul, mul_pow]
      map_add_le_max' x y := by
        rw [le_max_iff, hle, hle, ← le_max_iff]
        exact vL.map_add x y }
  have hu (x : L) : u x = vK (f x) := rfl
  refine ⟨u, fun x y ↦ hle, fun a ↦ ?_⟩
  rw [hu, ← map_pow, ← val_map_eq_iff vK vL, hf, map_pow, map_pow]

section Separation

variable [Algebra.IsAlgebraic K L] {Γ ι : Type*} [LinearOrderedCommGroupWithZero Γ] [Finite ι]
  {u : ι → Valuation L Γ} {i : ι}

/-- If the valuations `u j` agree on `K` and `u i` is not equivalent to any other of them, then some
element of `L` has value `1` for `u i` and value less than `1` for the others. -/
private theorem exists_map_eq_one_and_forall_map_lt_one
    (hu : ∀ j (a : K), u j (algebraMap K L a) = u i (algebraMap K L a))
    (hne : ∀ j ≠ i, ¬ (u j).IsEquiv (u i)) :
    ∃ t : L, u i t = 1 ∧ ∀ j ≠ i, u j t < 1 := by
  classical
  let _ := Fintype.ofFinite ι
  let W (j : ι) : ValuationSubring L := (u j).valuationSubring
  obtain ⟨t, ht⟩ := ValuationSubring.exists_valuation_eq_one_and_lt_one
    ((W i).comap (algebraMap K L)) (Finset.univ.image W) fun A hA ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hA
      ext a
      simp [W, hu j]
  obtain ⟨h1, h2⟩ := ht (W i) (Finset.mem_image_of_mem W (Finset.mem_univ i))
  refine ⟨t (W i), (u i).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.2 h1,
    fun j hj ↦ (u j).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2
      (h2 (W j) (Finset.mem_image_of_mem W (Finset.mem_univ j)) fun h ↦ hne j hj ?_)⟩
  exact (isEquiv_iff_valuationSubring _ _).2 h

/-- The case of one element of `Valuation.exists_map_eq_one_and_forall_map_mul_lt`, with an element
`z` of value at most `1` for all the valuations. -/
private theorem exists_map_eq_one_and_forall_map_mul_lt_of_ne_zero
    (hu : ∀ j (a : K), u j (algebraMap K L a) = u i (algebraMap K L a))
    (hne : ∀ j ≠ i, ¬ (u j).IsEquiv (u i)) {x : L}
    (hx : x ≠ 0) :
    ∃ z : L, u i z = 1 ∧ (∀ j, u j z ≤ 1) ∧ ∀ j ≠ i, u j (z * x) < u i x := by
  let W : ValuationSubring L := (u i).valuationSubring
  let O : ValuationSubring K := W.comap (algebraMap K L)
  -- Some power of `x` has the value of some `a ∈ K`; then `x ^ n / a` is a unit of `W`.
  obtain ⟨n, a, hn, -, ha⟩ := (u i).exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  have ha0 : u i (algebraMap K L a) ≠ 0 := ha ▸ pow_ne_zero n ((u i).ne_zero_iff.2 hx)
  have haL : algebraMap K L a ≠ 0 := (u i).ne_zero_iff.1 ha0
  have hy : x ^ n / algebraMap K L a ∈ W := by simp [W, ha, div_self ha0]
  -- As `W` is a localization of the integral closure `D` of `O`, `x ^ n / a = d / s` with
  -- `d, s ∈ D` and `s` a unit of `W`.
  have hD (j : ι) (d : integralClosure O L) : u j (algebraMap _ L d) ≤ 1 :=
    ValuationSubring.algebraMap_integralClosure_mem (A := (u j).valuationSubring)
      (fun b hb ↦ by simpa [O, W, hu j] using hb) d
  have hc := W.isCenteredAt_centerIdeal fun d : integralClosure O L ↦
    (W.valuation_le_one_iff _).2 (hD i d)
  have := hc.isPrime
  obtain ⟨d, s, hs, hds⟩ := hc.exists_eq_mul_inv hy
  have hs1 : u i (algebraMap _ L s) = 1 := hc.apply_algebraMap_eq_one_iff.2 hs
  have hs0 : algebraMap _ L s ≠ 0 := (u i).ne_zero_iff.1 (hs1 ▸ one_ne_zero)
  have hxs : x ^ n * algebraMap _ L s = algebraMap _ L d * algebraMap K L a := by
    field_simp at hds
    linear_combination hds
  -- Multiply `s` by an element separating `W` from the other prolongations.
  obtain ⟨t, ht1, ht⟩ := exists_map_eq_one_and_forall_map_lt_one hu hne
  refine ⟨algebraMap _ L s * t, by rw [map_mul, hs1, ht1, one_mul], fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [map_mul]
    refine mul_le_one (hD j s) ?_
    rcases eq_or_ne j i with rfl | hj
    exacts [ht1.le, (ht j hj).le]
  · -- `(s t x) ^ n = s ^ (n - 1) d t ^ n a` has value less than that of `a` for `u j`.
    refine lt_of_pow_lt_pow_left₀ n zero_le ?_
    have hstx : (algebraMap _ L s * t * x) ^ n =
        algebraMap _ L s ^ (n - 1) * algebraMap _ L d * (t ^ n * algebraMap K L a) := by
      rw [mul_pow, mul_pow, ← pow_sub_one_mul hn.ne' (algebraMap _ L s)]
      linear_combination algebraMap _ L s ^ (n - 1) * t ^ n * hxs
    rw [ha, ← hu j, ← map_pow, hstx, map_mul, map_mul, map_mul, map_pow, map_pow]
    refine (mul_le_of_le_one_left' (mul_le_one (pow_le_one (hD j s) _) (hD j d))).trans_lt ?_
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 ((hu j a).symm ▸ ha0))
      (pow_lt_one₀ zero_le (ht j hj) hn.ne')

/-- **Separating prolongations relative to a finite set.** Let `L / K` be algebraic and let `u j` be
finitely many valuations on `L`, with values in one group, that agree on `K`. Suppose that `u i` is
not equivalent to any other `u j`. For each finite set `s` of elements of `L` there is `z` with
`u i z = 1` such that every nonzero `x ∈ s` satisfies `u j (z * x) < u i x` for all `j ≠ i`.
The valuations may have any height, and may have common coarsenings. -/
theorem exists_map_eq_one_and_forall_map_mul_lt
    (hu : ∀ j (a : K), u j (algebraMap K L a) = u i (algebraMap K L a))
    (hne : ∀ j ≠ i, ¬ (u j).IsEquiv (u i)) (s : Finset L) :
    ∃ z : L, u i z = 1 ∧ ∀ j ≠ i, ∀ x ∈ s, x ≠ 0 → u j (z * x) < u i x := by
  classical
  suffices h : ∃ z : L, u i z = 1 ∧ (∀ j, u j z ≤ 1) ∧ ∀ j ≠ i, ∀ x ∈ s, x ≠ 0 →
      u j (z * x) < u i x from h.imp fun z hz ↦ ⟨hz.1, hz.2.2⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x s hxs ih =>
    obtain ⟨z, hz1, hz, hzs⟩ := ih
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨z, hz1, hz, fun j hj y hy hy0 ↦
        hzs j hj y ((Finset.mem_insert.1 hy).resolve_left hy0) hy0⟩
    obtain ⟨z', hz1', hz', hzx⟩ := exists_map_eq_one_and_forall_map_mul_lt_of_ne_zero hu hne hx
    refine ⟨z * z', by rw [map_mul, hz1, hz1', one_mul],
      fun j ↦ (map_mul (u j) z z').trans_le (mul_le_one (hz j) (hz' j)), fun j hj y hy hy0 ↦ ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [mul_assoc, map_mul]
      exact (mul_le_of_le_one_left' (hz j)).trans_lt (hzx j hj)
    · rw [mul_right_comm, map_mul]
      exact (mul_le_of_le_one_right' (hz' j)).trans_lt (hzs j hj y hy hy0)

end Separation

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
