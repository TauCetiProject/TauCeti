/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Valuation.Extension

/-!
# The Abhyankar inequality

Let `vL` be a valuation on a field `L` extending a valuation `vK` on a subfield `K`. If the values
of `x : ι → L` are independent modulo the value group of `K`, in the sense that no monomial
`∏ x_i ^ n_i` with `n ≠ 0` has the value of an element of `K`, and the residues of
`y : κ → 𝒪_L` are algebraically independent over the residue field of `K`, then the family
`(x, y)` is algebraically independent over `K`.

Consequently the number of elements of `x` plus the number of elements of `y` is at most the
transcendence degree of `L / K`, and passing to suprema gives the Abhyankar inequality
`rr(Γ_L / Γ_K) + trdeg(κ_L / κ_K) ≤ trdeg(L / K)`. Here `Γ_L` is the value group of `vL`, `Γ_K`
the subgroup of values of elements of `K`, `κ_K` and `κ_L` the residue fields, and the rational
rank `rr` of an abelian group is its rank as a `ℤ`-module. This is the input for bounding the
height of a valuation on a field of finite transcendence degree.

## Main results

* `Valuation.HasExtension.algebraicIndependent_sumElim`: values independent modulo the value
  group of `K` together with algebraically independent residues give an algebraically independent
  family over `K`.
* `Valuation.HasExtension.lift_cardinalMk_add_le_trdeg`: the resulting bound on the numbers of
  such elements.
* `Valuation.HasExtension.lift_rank_add_lift_trdeg_le`: the Abhyankar inequality
  `rr(Γ_L / Γ_K) + trdeg(κ_L / κ_K) ≤ trdeg(L / K)`.

## Implementation notes

In a polynomial relation among the `x_i` and `y_j`, the monomials of largest value, ignoring the
`y_j` (which have value at most one), all carry the same exponent of `x`, because the values of
the `x_i` are independent modulo `Γ_K`. Divided by one of them, these monomials give an element
whose residue is a nonzero polynomial in the residues of the `y_j`, so it has value one, and the
remaining monomials have strictly smaller value. Hence the relation cannot vanish.

## References

* F.-V. Kuhlmann, K. Kuhlmann and C. Visan, *Valuations on rational function fields that are
  invariant under permutation of the variables*, J. Algebra 464 (2016), 279–296, Lemma 2.1 and
  inequality (12).
* S. Abhyankar, *On the valuations centered in a local domain*, Amer. J. Math. 78 (1956),
  321–348.
-/

public section

open IsLocalRing MvPolynomial

namespace Valuation.HasExtension

universe u v w₁ w₂

variable {K : Type*} {L : Type v} {Γ₀ : Type*} {Γ₁ : Type u} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁)

local notation "K₀" => vK.valuationSubring
local notation "L₀" => vL.valuationSubring

section Monomial

variable {ι : Type*} {x : ι → L}

/-- If no monomial `∏ x_i ^ n_i` with `n ≠ 0` has the value of an element of `K`, then every
`x_i` is nonzero. -/
private lemma ne_zero_of_forall_map_prod_ne
    (hx : ∀ n : ι →₀ ℤ, n ≠ 0 → ∀ a : K, vL (n.prod fun i k ↦ x i ^ k) ≠ vL (algebraMap K L a))
    (i : ι) : x i ≠ 0 := by
  intro h
  apply hx (Finsupp.single i 1) (by simp) 0
  simp [h]

/-- A monomial with integer exponents `α - β` times the monomial with exponents `β` is the
monomial with exponents `α`, when every `x_i` is nonzero. -/
private lemma prod_zpow_sub_mul_prod_pow (hx : ∀ i, x i ≠ 0) (α β : ι →₀ ℕ) :
    ((α.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero - β.mapRange Nat.cast Nat.cast_zero).prod
      fun i k ↦ x i ^ k) * (β.prod fun i k ↦ x i ^ k) = α.prod fun i k ↦ x i ^ k := by
  have hnat (γ : ι →₀ ℕ) : ((γ.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero).prod
      fun i k ↦ x i ^ k) = γ.prod fun i k ↦ x i ^ k := by
    rw [Finsupp.prod_mapRange_index fun _ ↦ zpow_zero _]
    simp
  rw [← hnat β, ← Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
    (fun i _ _ ↦ zpow_add₀ (hx i) _ _), sub_add_cancel, hnat]

/-- If the values of the `x_i` are independent modulo the value group of `K`, then two terms
`a · x^α` and `b · x^β` with `a, b ∈ K` and `a ≠ 0` of the same value have the same exponent. -/
private lemma eq_of_map_mul_prod_eq
    (hx : ∀ n : ι →₀ ℤ, n ≠ 0 → ∀ a : K, vL (n.prod fun i k ↦ x i ^ k) ≠ vL (algebraMap K L a))
    {a b : K} (ha : a ≠ 0) {α β : ι →₀ ℕ}
    (h : vL (algebraMap K L a * α.prod fun i k ↦ x i ^ k) =
      vL (algebraMap K L b * β.prod fun i k ↦ x i ^ k)) : α = β := by
  by_contra hne
  have hx0 := ne_zero_of_forall_map_prod_ne vL hx
  have hβ : vL (β.prod fun i k ↦ x i ^ k) ≠ 0 := by
    rw [Valuation.ne_zero_iff, Finsupp.prod_ne_zero_iff]
    exact fun i _ ↦ pow_ne_zero _ (hx0 i)
  have ha' : vL (algebraMap K L a) ≠ 0 := by simpa using ha
  refine hx (α.mapRange Nat.cast Nat.cast_zero - β.mapRange Nat.cast Nat.cast_zero)
    (sub_ne_zero.2 fun h' ↦ hne (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective h'))
    (b / a) ?_
  rw [← prod_zpow_sub_mul_prod_pow hx0 α β, ← mul_assoc, map_mul, map_mul, map_mul] at h
  rw [map_div₀, map_div₀, eq_div_iff ha', mul_comm]
  exact mul_right_cancel₀ hβ h

end Monomial

variable [vK.HasExtension vL]

/-- A sum `∑ c_i · y^{β_i}` with coefficients `c_i` in the valuation ring of `K`, one of them
equal to `1`, and pairwise distinct exponents `β_i` has value one, when the residues of the `y_j`
are algebraically independent over the residue field of `K`. -/
private lemma map_sum_algebraMap_mul_prod_eq_one {κ σ : Type*} {y : κ → L₀}
    (hy : AlgebraicIndependent (ResidueField K₀) fun j ↦ residue L₀ (y j)) {s : Finset σ}
    {β : σ → κ →₀ ℕ} (hβ : Set.InjOn β s) {c : σ → K} (hc : ∀ i ∈ s, vK (c i) ≤ 1)
    {i₀ : σ} (hi₀ : i₀ ∈ s) (hc₀ : c i₀ = 1) :
    vL (∑ i ∈ s, algebraMap K L (c i) * (((β i).prod fun j k ↦ y j ^ k : L₀) : L)) = 1 := by
  classical
  -- Move the coefficients into the valuation ring of `K`.
  let c' : σ → K₀ := fun i ↦ if h : vK (c i) ≤ 1 then ⟨c i, h⟩ else 0
  have hc' (i) (hi : i ∈ s) : (c' i : K) = c i := by simp only [c', hc i hi, ↓reduceDIte]
  let r : L₀ := ∑ i ∈ s, algebraMap K₀ L₀ (c' i) * (β i).prod fun j k ↦ y j ^ k
  have hr : (r : L) = ∑ i ∈ s, algebraMap K L (c i) * (((β i).prod fun j k ↦ y j ^ k : L₀) : L) :=
    by simp +contextual [r, hc']
  -- The residue of `r` is a nonzero polynomial in the residues of the `y_j`.
  let q : MvPolynomial κ (ResidueField K₀) := ∑ i ∈ s, monomial (β i) (residue K₀ (c' i))
  have hq : q ≠ 0 := by
    have hcoeff : q.coeff (β i₀) = 1 := by
      rw [coeff_sum, Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi hne ↦
        by simp [coeff_monomial, hβ.ne hi hi₀ hne]]
      simp [show c' i₀ = 1 from Subtype.ext ((hc' i₀ hi₀).trans hc₀)]
    rintro h
    simp [h] at hcoeff
  have hres : residue L₀ r = aeval (fun j ↦ residue L₀ (y j)) q := by
    simp only [r, q, map_sum, map_mul, aeval_monomial, map_finsuppProd, map_pow]
    rfl
  rw [← hr]
  refine le_antisymm r.property (not_lt.1 fun hlt ↦ hq (hy.eq_zero_of_aeval_eq_zero q ?_))
  rw [← hres, residue_eq_zero_iff]
  exact vL.mem_maximalIdeal_iff.2 hlt

/-- The key estimate: under the hypotheses of `algebraicIndependent_sumElim`, a nonempty sum
`∑ c_i · x^{α_i} · y^{β_i}` with nonzero coefficients `c_i ∈ K` and pairwise distinct exponent
pairs `(α_i, β_i)` does not vanish. The terms whose value ignoring `y` is largest all share one
`x`-exponent and add up to a term of that value; every other term has smaller value. -/
private lemma sum_ne_zero {ι κ σ : Type*} {x : ι → L}
    (hx : ∀ n : ι →₀ ℤ, n ≠ 0 → ∀ a : K, vL (n.prod fun i k ↦ x i ^ k) ≠ vL (algebraMap K L a))
    {y : κ → L₀} (hy : AlgebraicIndependent (ResidueField K₀) fun j ↦ residue L₀ (y j))
    {S : Finset σ} (hS : S.Nonempty) {c : σ → K} (hc : ∀ i ∈ S, c i ≠ 0) {α : σ → ι →₀ ℕ}
    {β : σ → κ →₀ ℕ} (hαβ : ∀ i ∈ S, ∀ j ∈ S, α i = α j → β i = β j → i = j) :
    ∑ i ∈ S, algebraMap K L (c i) * (α i).prod (fun i k ↦ x i ^ k) *
      (((β i).prod fun j k ↦ y j ^ k : L₀) : L) ≠ 0 := by
  classical
  have hx0 := ne_zero_of_forall_map_prod_ne vL hx
  let X : (ι →₀ ℕ) → L := fun α ↦ α.prod fun i k ↦ x i ^ k
  let Y : (κ →₀ ℕ) → L₀ := fun β ↦ β.prod fun j k ↦ y j ^ k
  -- The weight of a term ignores its `y`-part.
  let w : σ → Γ₁ := fun i ↦ vL (algebraMap K L (c i) * X (α i))
  have hX (γ : ι →₀ ℕ) : X γ ≠ 0 := Finsupp.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hx0 i)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image S w hS
  have hw₀ : w i₀ ≠ 0 := by simp [w, hc i₀ hi₀, hX]
  -- The terms of maximal weight all have the `x`-exponent of `i₀`.
  let T := S.filter fun i ↦ w i = w i₀
  have hi₀T : i₀ ∈ T := Finset.mem_filter.2 ⟨hi₀, rfl⟩
  have hαT (i) (hi : i ∈ T) : α i = α i₀ :=
    eq_of_map_mul_prod_eq vL hx (hc i (Finset.mem_filter.1 hi).1) (Finset.mem_filter.1 hi).2
  have hvT (i) (hi : i ∈ T) : vK (c i / c i₀) ≤ 1 := by
    have h := (Finset.mem_filter.1 hi).2
    simp only [w, map_mul, hαT i hi] at h
    rw [map_div₀, div_le_one₀ ((vK.pos_iff).2 (hc i₀ hi₀)), ← val_map_le_iff vK vL,
      mul_right_cancel₀ (by simpa using hX (α i₀)) h]
  have hβT : Set.InjOn β T := fun i hi j hj h ↦
    hαβ i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1
      ((hαT i hi).trans (hαT j hj).symm) h
  -- Divided by `c i₀ · x^{α i₀}`, the terms of maximal weight sum to an element of value one.
  have hr := map_sum_algebraMap_mul_prod_eq_one vK vL hy hβT hvT hi₀T (div_self (hc i₀ hi₀))
  have hT : ∑ i ∈ T, algebraMap K L (c i) * X (α i) * Y (β i) =
      (∑ i ∈ T, algebraMap K L (c i / c i₀) * Y (β i)) * (algebraMap K L (c i₀) * X (α i₀)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hαT i hi, map_div₀]
    field_simp [show algebraMap K L (c i₀) ≠ 0 by simpa using hc i₀ hi₀]
  have hvT' : vL (∑ i ∈ T, algebraMap K L (c i) * X (α i) * Y (β i)) = w i₀ := by
    rw [hT, map_mul, hr, one_mul]
  have hlt : vL (∑ i ∈ S.filter fun i ↦ w i ≠ w i₀,
      algebraMap K L (c i) * X (α i) * Y (β i)) < w i₀ := by
    refine Valuation.map_sum_lt vL hw₀ fun i hi ↦ ?_
    obtain ⟨hi, hne⟩ := Finset.mem_filter.1 hi
    calc vL (algebraMap K L (c i) * X (α i) * Y (β i)) = w i * vL (Y (β i) : L) := map_mul _ _ _
      _ ≤ w i := mul_le_of_le_one_right' (Y (β i)).property
      _ < w i₀ := lt_of_le_of_ne (hmax i hi) hne
  rw [← Finset.sum_filter_add_sum_filter_not S fun i ↦ w i = w i₀]
  refine (Valuation.ne_zero_iff vL).1 ?_
  rwa [Valuation.map_add_eq_of_lt_left vL (by rwa [hvT']), hvT']

/-- **Abhyankar's lemma on independence.** Let `vL` extend `vK`. If the values of `x : ι → L`
are independent modulo the value group of `K` (no monomial `∏ x_i ^ n_i` with `n ≠ 0` has the
value of an element of `K`), and the residues of `y : κ → 𝒪_L` are algebraically independent over
the residue field of `K`, then the family `(x, y)` is algebraically independent over `K`. -/
theorem algebraicIndependent_sumElim {ι κ : Type*} {x : ι → L}
    (hx : ∀ n : ι →₀ ℤ, n ≠ 0 → ∀ a : K, vL (n.prod fun i k ↦ x i ^ k) ≠ vL (algebraMap K L a))
    {y : κ → L₀} (hy : AlgebraicIndependent (ResidueField K₀) fun j ↦ residue L₀ (y j)) :
    AlgebraicIndependent K (Sum.elim x fun j ↦ (y j : L)) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  -- Split each exponent `m` into its `x`-part `a m` and its `y`-part `b m`.
  let a : (ι ⊕ κ →₀ ℕ) → ι →₀ ℕ := fun m ↦ m.comapDomain Sum.inl Sum.inl_injective.injOn
  let b : (ι ⊕ κ →₀ ℕ) → κ →₀ ℕ := fun m ↦ m.comapDomain Sum.inr Sum.inr_injective.injOn
  have hcoe (β : κ →₀ ℕ) : ((β.prod fun j k ↦ y j ^ k : L₀) : L) = β.prod fun j k ↦ (y j : L) ^ k :=
    by simp [Finsupp.prod]
  refine sum_ne_zero vK vL hx hy (Finset.ne_empty_iff_nonempty.1 (mt support_eq_empty.1 hp0))
    (fun m hm ↦ mem_support_iff.1 hm) (α := a) (β := b) (fun m _ m' _ ha hb ↦ ?_) ?_
  · rw [← Finsupp.comapDomain_sumElim_comapDomain m,
      ← Finsupp.comapDomain_sumElim_comapDomain m']
    exact congrArg₂ _ ha hb
  rw [← hp]
  conv_rhs => rw [p.as_sum]
  refine ((map_sum _ _ _).trans (Finset.sum_congr rfl fun m _ ↦ ?_)).symm
  conv_lhs => rw [aeval_monomial, ← Finsupp.comapDomain_sumElim_comapDomain m,
    Finsupp.prod_sumElim]
  simp [hcoe, a, b, mul_assoc, Function.comp_def]

/-- **The Abhyankar inequality, elementwise.** Under the hypotheses of
`Valuation.HasExtension.algebraicIndependent_sumElim`, the number of elements of `x` plus the
number of elements of `y` is at most the transcendence degree of `L / K`. -/
theorem lift_cardinalMk_add_le_trdeg {ι : Type w₁} {κ : Type w₂} {x : ι → L}
    (hx : ∀ n : ι →₀ ℤ, n ≠ 0 → ∀ a : K, vL (n.prod fun i k ↦ x i ^ k) ≠ vL (algebraMap K L a))
    {y : κ → L₀} (hy : AlgebraicIndependent (ResidueField K₀) fun j ↦ residue L₀ (y j)) :
    Cardinal.lift.{max v w₂} (Cardinal.mk ι) + Cardinal.lift.{max v w₁} (Cardinal.mk κ) ≤
      Cardinal.lift.{max w₁ w₂} (Algebra.trdeg K L) := by
  have := (algebraicIndependent_sumElim vK vL hx hy).lift_cardinalMk_le_trdeg
  simpa [Cardinal.mk_sum] using this

/-- Elements of `Γ_L / Γ_K` that are linearly independent over `ℤ`, lifted to elements of `L`,
satisfy the hypothesis of `Valuation.HasExtension.algebraicIndependent_sumElim` on values. -/
private lemma map_prod_ne_of_linearIndependent {ι : Type*}
    {q : ι → Additive (vL.valueGroup ⧸ (vL.comap (algebraMap K L)).valueGroup.subgroupOf
      vL.valueGroup)}
    (hq : LinearIndependent ℤ q) {g : ι → vL.valueGroup}
    (hg : ∀ i, Additive.ofMul (QuotientGroup.mk (g i)) = q i) {x : ι → L}
    (hx : ∀ i, vL (x i) = ((g i : Γ₁ˣ) : Γ₁)) (n : ι →₀ ℤ) (hn : n ≠ 0) (a : K) :
    vL (n.prod fun i k ↦ x i ^ k) ≠ vL (algebraMap K L a) := by
  intro h
  have hval : vL (n.prod fun i k ↦ x i ^ k) = (((n.prod fun i k ↦ g i ^ k :
      vL.valueGroup) : Γ₁ˣ) : Γ₁) := by
    simp [Finsupp.prod, hx]
  apply hn
  refine linearIndependent_iff.1 hq n ?_
  have hmem : (n.prod fun i k ↦ g i ^ k) ∈
      (vL.comap (algebraMap K L)).valueGroup.subgroupOf vL.valueGroup := by
    rw [Subgroup.mem_subgroupOf]
    exact MonoidWithZeroHom.mem_valueGroup _ ⟨a, by rw [← hval, h]; rfl⟩
  rw [← QuotientGroup.eq_one_iff] at hmem
  simp only [Finsupp.prod, QuotientGroup.mk_prod, QuotientGroup.mk_zpow] at hmem
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, ← hg, ofMul_prod, ofMul_zpow,
    ofMul_one] using congrArg Additive.ofMul hmem

/-- **The Abhyankar inequality.** If `vL` extends `vK`, then the rational rank of `Γ_L / Γ_K`
plus the transcendence degree of the residue field extension is at most the transcendence degree
of `L / K`. Here `Γ_L` is the value group of `vL`, `Γ_K` its subgroup of values of elements of
`K`, and the rational rank of an abelian group is its rank as a `ℤ`-module. -/
theorem lift_rank_add_lift_trdeg_le :
    Cardinal.lift.{v} (Module.rank ℤ (Additive (vL.valueGroup ⧸
      (vL.comap (algebraMap K L)).valueGroup.subgroupOf vL.valueGroup))) +
      Cardinal.lift.{u} (Algebra.trdeg (ResidueField K₀) (ResidueField L₀)) ≤
      Cardinal.lift.{u} (Algebra.trdeg K L) := by
  classical
  rw [Module.rank_def, Algebra.trdeg, Cardinal.lift_iSup Cardinal.bddAbove_of_small,
    Cardinal.lift_iSup Cardinal.bddAbove_of_small,
    Cardinal.ciSup_add_ciSup _ Cardinal.bddAbove_of_small _ Cardinal.bddAbove_of_small]
  refine ciSup_le' fun s ↦ ciSup_le' fun t ↦ ?_
  -- Lift the elements of `s` to elements of `L` and those of `t` to the valuation ring.
  choose g hg using fun q : s.val ↦ QuotientGroup.mk_surjective (Additive.toMul q.val)
  have hrange (q : s.val) : ((g q : Γ₁ˣ) : Γ₁) ∈ Set.range vL := by
    have := (g q).property
    rwa [← SetLike.mem_coe, ← MonoidWithZeroHom.valueMonoid_eq_valueGroup'] at this
  choose x hx using hrange
  choose y hy using fun j : t.val ↦ residue_surjective (R := L₀) j.val
  have hx' := map_prod_ne_of_linearIndependent vL (q := fun q : s.val ↦ q.val) s.property
    (fun q ↦ by rw [hg, ofMul_toMul]) hx
  have hy' : AlgebraicIndependent (ResidueField K₀) fun j ↦ residue L₀ (y j) := by
    rw [funext hy]
    exact t.property
  have := lift_cardinalMk_add_le_trdeg vK vL hx' hy'
  rwa [Cardinal.lift_umax.{v, u}] at this

end Valuation.HasExtension
