/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.Algebra.BigOperators.Finsupp.ZPow
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.GroupTheory.Subgroup.AdditiveRank
import TauCeti.Order.KrullDimension
import TauCeti.RingTheory.AlgebraicIndependent.Basic
import TauCeti.RingTheory.Valuation.Height
import TauCeti.RingTheory.Valuation.LinearIndependent
import TauCeti.RingTheory.Valuation.Ramification.Tower
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The Abhyankar inequality and the height bound

Let `vL` be a valuation on a field `L` extending a valuation `vK` on a subfield `K`. If the values
of `x : ι → L` are independent modulo the value group of `K`, in the sense that no monomial
`∏ x_i ^ n_i` with `n ≠ 0` has the value of an element of `K`, and the residues of
`y : κ → 𝒪_L` are algebraically independent over the residue field of `K`, then the family
`(x, y)` is algebraically independent over `K`.

Consequently the number of elements of `x` plus the number of elements of `y` is at most the
transcendence degree of `L / K`, and passing to suprema gives the Abhyankar inequality
`rr(Γ_L / Γ_K) + trdeg(κ_L / κ_K) ≤ trdeg(L / K)`. Here `Γ_L` is the value group of `vL`, `Γ_K`
the subgroup of values of elements of `K`, `κ_K` and `κ_L` the residue fields, and the rational
rank `rr` of an abelian group is its rank as a `ℤ`-module. More generally, `trdeg(L / K)` can be
replaced by `trdeg(E / K)` for a `K`-algebra `E` that approximates `L`: every `y ≠ 0` in `L` has the
same leading term as the image of an element of `E`. So the inequality holds for a dense subfield.
The image of `E` may also lie in a valued extension `M` of `L` and approximate the image of `L`
there, as a dense subfield of `M` does.

It also bounds heights: the height `ringKrullDim W` of a valuation subring `W` of `L` is at most
the height of its pullback `W ∩ K` plus `trdeg(L / K)`. The coarsenings of `W` form a chain, and
pulling them back to `K` gives a monotone map onto coarsenings of `W ∩ K`. Along a strict chain of
coarsenings of `W`, the steps at which the pullback grows are at most the height of `W ∩ K` in
number. At each of the other steps choose an element of the larger coarsening outside the smaller
one. If a monomial in these elements had the value of an element `a` of `K`, then at the last step
it involves, `a` would be a unit of the larger coarsening and so, since the pullbacks agree, of the
smaller one, which forces the chosen element to be a unit of the smaller coarsening. So their
values are independent modulo the value group of `K`, and Abhyankar's lemma bounds their number
by `trdeg(L / K)`. Hence a valuation on a field of finite transcendence degree over `K` has finite
height when its restriction to `K` does.

## Main results

* `Valuation.HasExtension.algebraicIndependent_sumElim`: values independent modulo the value
  group of `K` together with algebraically independent residues give an algebraically independent
  family over `K`.
* `Valuation.HasExtension.lift_cardinalMk_add_le_trdeg`: the resulting bound on the numbers of
  such elements.
* `Valuation.HasExtension.lift_rank_add_lift_trdeg_le`: the Abhyankar inequality
  `rr(Γ_L / Γ_K) + trdeg(κ_L / κ_K) ≤ trdeg(L / K)`.
* `Valuation.HasExtension.rank_valueGroup_add_trdeg_le_rank_add_trdeg`: the same inequality with
  the value groups of the valuation subrings of `K` and `L`, in the additive form
  `rr(Γ_L) + trdeg(κ_L / κ_K) ≤ rr(Γ_K) + trdeg(L / K)`, in `ℕ∞`.
* `Valuation.HasExtension.lift_rank_add_lift_trdeg_le_of_forall_exists_map_sub_lt`: the same with
  `trdeg(E / K)` on the right, for a `K`-algebra `E` that approximates `L`.
* `Valuation.HasExtension.lift_rank_add_lift_trdeg_le_of_forall_exists_map_sub_algebraMap_lt`: the
  same for a `K`-algebra `E` that approximates the image of `L` in a valued extension `M`.
* `ValuationSubring.ringKrullDim_le_ringKrullDim_comap_add`: the height bound
  `ht W ≤ ht (W ∩ K) + trdeg(L / K)`.
* `LTSeries.length_le_toENat_trdeg_of_comap_eq_top`: a strict chain of valuation subrings
  of `L` whose least member is trivial on `K` has length at most `trdeg(L / K)`.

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
* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), 97–126, proof of Theorem 2.6.6, for the height bound.
-/

public section

open IsLocalRing MvPolynomial

namespace Valuation.HasExtension

universe u v w w₁ w₂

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
  rw [← Finsupp.prod_zpow_sub_mul_prod_pow hx0 α β, ← mul_assoc, map_mul, map_mul, map_mul] at h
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
  -- The residues of the monomials `y ^ β i` with `i ∈ s` are linearly independent.
  have hli : LinearIndepOn (ResidueField K₀)
      (fun i ↦ residue L₀ ((β i).prod fun j k ↦ y j ^ k)) (s : Set σ) := by
    have hmon := TauCeti.algebraicIndependent_iff_linearIndependent_monomial.1 hy
    convert (hmon.linearIndepOn _).comp_of_image hβ using 1
    ext i
    simp [map_finsuppProd]
  simp_rw [← Algebra.smul_def]
  rw [map_sum_smul_eq_sup vK vL hli]
  refine le_antisymm (Finset.sup_le fun i hi ↦ (val_map_le_one_iff vK vL _).2 (hc i hi)) ?_
  simpa [hc₀] using Finset.le_sup (f := fun i ↦ vL (algebraMap K L (c i))) hi₀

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
      _ ≤ w i :=
        mul_le_of_le_one_right' ((vL.mem_valuationSubring_iff _).1 (Y (β i)).property)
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
    exact MonoidWithZeroHom.mem_valueGroup _
      ⟨a, by rw [coe_toMonoidWithZeroHom, comap_apply, ← h, hval]⟩
  rw [← QuotientGroup.eq_one_iff] at hmem
  simp only [Finsupp.prod, QuotientGroup.mk_prod, QuotientGroup.mk_zpow] at hmem
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, ← hg, ofMul_prod, ofMul_zpow,
    ofMul_one] using congrArg Additive.ofMul hmem

/-- **The Abhyankar inequality for an approximating algebra in an extension.** Let `vL` extend
`vK` and `vM` extend `vL`, and let `f : E → M` be a map of `K`-algebras approximating the image of
`L` in `M`: every nonzero `y : L` has some `a : E` with `vM (f a - y) < vM y`. Then the rational
rank of `Γ_L / Γ_K` plus the transcendence degree of the residue field extension of `L / K` is at
most the transcendence degree of `E` over `K`. For example, `E` can be a subfield of an extension
`M` of `L` that is dense for the topology of `vM`. -/
theorem lift_rank_add_lift_trdeg_le_of_forall_exists_map_sub_algebraMap_lt {M : Type*} [Field M]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M] {Γ₂ : Type*}
    [LinearOrderedCommGroupWithZero Γ₂] (vM : Valuation M Γ₂) [vL.HasExtension vM]
    {E : Type w} [CommRing E] [Algebra K E] (f : E →ₐ[K] M)
    (hf : ∀ y : L, y ≠ 0 → ∃ a : E, vM (f a - algebraMap L M y) < vM (algebraMap L M y)) :
    Cardinal.lift.{max v w} (Module.rank ℤ (Additive (vL.valueGroup ⧸
      (vL.comap (algebraMap K L)).valueGroup.subgroupOf vL.valueGroup))) +
      Cardinal.lift.{max u w} (Algebra.trdeg (ResidueField K₀) (ResidueField L₀)) ≤
      Cardinal.lift.{max u v} (Algebra.trdeg K E) := by
  classical
  have := HasExtension.comp vK vL vM
  rw [Module.rank_def, Algebra.trdeg, Cardinal.lift_iSup Cardinal.bddAbove_of_small,
    Cardinal.lift_iSup Cardinal.bddAbove_of_small,
    Cardinal.ciSup_add_ciSup _ Cardinal.bddAbove_of_small _ Cardinal.bddAbove_of_small]
  refine ciSup_le' fun s ↦ ciSup_le' fun t ↦ ?_
  -- Lift the elements of `s` to elements of `L` with the given values.
  choose g hg using fun q : s.val ↦ QuotientGroup.mk_surjective (Additive.toMul q.val)
  have hrange (q : s.val) : ∃ x : L, vL x = ((g q : Γ₁ˣ) : Γ₁) := by
    obtain ⟨x, hx⟩ := MonoidWithZeroHom.mem_valueGroup_iff.1 (g q).property
    exact ⟨x, by rwa [coe_toMonoidWithZeroHom] at hx⟩
  choose x hx using hrange
  have hx' := map_prod_ne_of_linearIndependent vL (q := fun q : s.val ↦ q.val) s.property
    (fun q ↦ by rw [hg, ofMul_toMul]) hx
  -- Replace them by elements of `E` whose images in `M` have the same values.
  have happrox (q : s.val) : ∃ a : E, vM (f a) = vM (algebraMap L M (x q)) := by
    have hne : x q ≠ 0 := vL.ne_zero_iff.1 (by rw [hx]; exact Units.ne_zero _)
    obtain ⟨a, ha⟩ := hf _ hne
    exact ⟨a, vM.map_eq_of_sub_lt ha⟩
  choose a ha using happrox
  have ha' (n : s.val →₀ ℤ) (hn : n ≠ 0) (c : K) :
      vM (n.prod fun i k ↦ f (a i) ^ k) ≠ vM (algebraMap K M c) := by
    intro h
    refine hx' n hn c ((HasExtension.val_map_eq_iff vL vM _ _).1 ?_)
    rw [← IsScalarTower.algebraMap_apply, ← h]
    simp [Finsupp.prod, ha]
  -- Lift the elements of `t` to elements of `E` whose images in `M` have the image residues.
  choose y hy₀ hy using fun j : t.val ↦
    exists_residue_eq_algebraMap_of_forall_exists_map_sub_lt vL vM f (fun z hz ↦
      (hf z (vL.ne_zero_iff.1 (hz ▸ one_ne_zero))).imp fun _ ha ↦
        ha.trans_eq ((val_map_eq_one_iff vL vM z).2 hz)) j.val
  have hy' : AlgebraicIndependent (ResidueField K₀)
      fun j ↦ residue vM.valuationSubring ⟨f (y j), hy₀ j⟩ := by
    rw [funext hy]
    exact t.property.map' (f := IsScalarTower.toAlgHom _ _ _) (RingHom.injective _)
  -- The family is algebraically independent in `E` because its image in `M` is.
  have hxy : AlgebraicIndependent K (Sum.elim a y) := by
    refine AlgebraicIndependent.of_comp f ?_
    rw [Sum.comp_elim]
    exact algebraicIndependent_sumElim vK vM (y := fun j ↦ ⟨f (y j), hy₀ j⟩) ha' hy'
  simpa [Cardinal.mk_sum] using hxy.lift_cardinalMk_le_trdeg

/-- **The Abhyankar inequality for an approximating algebra.** Let `vL` extend `vK`, and let
`f : E → L` be a map of `K`-algebras such that every nonzero `y : L` has some `a : E` with
`vL (f a - y) < vL y`. Then the rational rank of `Γ_L / Γ_K` plus the transcendence degree of the
residue field extension is at most the transcendence degree of `E` over `K`. For example, `E` can
be a subfield of `L` that is dense for the topology of `vL`. -/
theorem lift_rank_add_lift_trdeg_le_of_forall_exists_map_sub_lt {E : Type w} [CommRing E]
    [Algebra K E] (f : E →ₐ[K] L) (hf : ∀ y : L, y ≠ 0 → ∃ a : E, vL (f a - y) < vL y) :
    Cardinal.lift.{max v w} (Module.rank ℤ (Additive (vL.valueGroup ⧸
      (vL.comap (algebraMap K L)).valueGroup.subgroupOf vL.valueGroup))) +
      Cardinal.lift.{max u w} (Algebra.trdeg (ResidueField K₀) (ResidueField L₀)) ≤
      Cardinal.lift.{max u v} (Algebra.trdeg K E) :=
  lift_rank_add_lift_trdeg_le_of_forall_exists_map_sub_algebraMap_lt vK vL vL f fun y hy ↦ by
    simpa using hf y hy

/-- **The Abhyankar inequality.** If `vL` extends `vK`, then the rational rank of `Γ_L / Γ_K`
plus the transcendence degree of the residue field extension is at most the transcendence degree
of `L / K`. Here `Γ_L` is the value group of `vL`, `Γ_K` its subgroup of values of elements of
`K`, and the rational rank of an abelian group is its rank as a `ℤ`-module. -/
theorem lift_rank_add_lift_trdeg_le :
    Cardinal.lift.{v} (Module.rank ℤ (Additive (vL.valueGroup ⧸
      (vL.comap (algebraMap K L)).valueGroup.subgroupOf vL.valueGroup))) +
      Cardinal.lift.{u} (Algebra.trdeg (ResidueField K₀) (ResidueField L₀)) ≤
      Cardinal.lift.{u} (Algebra.trdeg K L) := by
  rw [← Cardinal.lift_umax.{v, u}]
  exact lift_rank_add_lift_trdeg_le_of_forall_exists_map_sub_lt vK vL (AlgHom.id K L) fun y hy ↦
    ⟨y, by simpa [pos_iff_ne_zero] using hy⟩

end Valuation.HasExtension

namespace Valuation

variable {K : Type u} {Γ₀ : Type v} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- The value group of a valuation `v` on a field, as a subgroup of the units of its codomain, has
the rank over `ℤ` of the value group of the valuation subring of `v`. -/
theorem lift_rank_valueGroup_eq_lift_rank_valuationSubring (v : Valuation K Γ₀) :
    Cardinal.lift.{u} (Module.rank ℤ (Additive v.valueGroup)) =
      Cardinal.lift.{v} (Module.rank ℤ (Additive v.valuationSubring.ValueGroupˣ)) :=
  (v.isEquiv_valuation_valuationSubring.orderMonoidIso.toMulEquiv.trans
    ((MulEquiv.subgroupCongr (MonoidWithZeroHom.valueGroup_eq_top_of_surjective _
      v.valuationSubring.valuation_surjective)).trans
        Subgroup.topEquiv)).toAdditive.toIntLinearEquiv.lift_rank_eq

namespace HasExtension

variable {L : Type*} [Field L] [Algebra K L] {Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]

/-- **The Abhyankar inequality, additive form.** If `vL` extends `vK`, then the rational rank of
the value group of `L`, plus the transcendence degree of the residue field extension, is at most
the rational rank of the value group of `K` plus the transcendence degree of `L / K`:
`rr(Γ_L) + trdeg(κ_L / κ_K) ≤ rr(Γ_K) + trdeg(L / K)`. The value groups are those of the valuation
subrings, and the two sides are compared in `ℕ∞`. -/
theorem rank_valueGroup_add_trdeg_le_rank_add_trdeg :
    ((Module.rank ℤ (Additive vL.valuationSubring.ValueGroupˣ)).toENat +
      (Algebra.trdeg (ResidueField vK.valuationSubring)
        (ResidueField vL.valuationSubring)).toENat : ℕ∞) ≤
      (Module.rank ℤ (Additive vK.valuationSubring.ValueGroupˣ)).toENat +
        (Algebra.trdeg K L).toENat := by
  have h := OrderHomClass.mono Cardinal.toENat (lift_rank_add_lift_trdeg_le vK vL)
  simp only [map_add, Cardinal.toENat_lift] at h
  -- `Γ_L` has the rank of `Γ_L / Γ_K` plus the rank of the image `H` of `Γ_K`.
  set H := (vL.comap (algebraMap K L)).valueGroup.subgroupOf vL.valueGroup
  have hH := congrArg Cardinal.toENat ((Subgroup.subgroupOfEquivOfLe
    (valueGroup_comap_le vL (algebraMap K L))).trans (val_isEquiv_comap (vR := vK)
      (vA := vL)).symm.orderMonoidIso.toMulEquiv).toAdditive.toIntLinearEquiv.lift_rank_eq
  have hK := congrArg Cardinal.toENat (lift_rank_valueGroup_eq_lift_rank_valuationSubring vK)
  have hL := congrArg Cardinal.toENat (lift_rank_valueGroup_eq_lift_rank_valuationSubring vL)
  simp only [Cardinal.toENat_lift] at hH hK hL
  rw [← hK, ← hL, ← Subgroup.rank_additive_quotient_add_rank_additive H, map_add, hH]
  calc _ = (Module.rank ℤ (Additive vK.valueGroup)).toENat +
        ((Module.rank ℤ (Additive (vL.valueGroup ⧸ H))).toENat +
          (Algebra.trdeg (ResidueField vK.valuationSubring)
            (ResidueField vL.valuationSubring)).toENat) := by ring
    _ ≤ _ := add_le_add le_rfl h

end HasExtension

end Valuation

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (W : ValuationSubring L)

/-- The pullback to `K` of a coarsening of `W` is a coarsening of `W.comap (algebraMap K L)`. -/
private def comapIci (S : Set.Ici W) : Set.Ici (W.comap (algebraMap K L)) :=
  ⟨S.val.comap (algebraMap K L), fun _ hx ↦ S.property hx⟩

private theorem comapIci_mono : Monotone (comapIci (K := K) W) :=
  fun _ _ h _ hx ↦ h hx

/-- **Values along a chain of coarsenings.** Let `S` be a chain of coarsenings of `W` and `s` a
set of steps of the chain at which the pullback to `K` does not grow. Elements `x i` of `S i.succ`
outside `S i.castSucc`, for `i ∈ s`, have values independent modulo the value group of `K`: no
monomial `∏ x_i ^ n_i` with `n ≠ 0` has the value of an element of `K`. -/
private theorem valuation_prod_ne_of_comap_eq {m : ℕ} {S : Fin (m + 1) → ValuationSubring L}
    (hS : Monotone S) (hWS : ∀ k, W ≤ S k) {s : Set (Fin m)}
    (hcomap : ∀ i ∈ s, (S i.castSucc).comap (algebraMap K L) = (S i.succ).comap (algebraMap K L))
    {x : s → L} (hxS : ∀ i, x i ∈ S i.val.succ) (hxS' : ∀ i, x i ∉ S i.val.castSucc)
    (n : s →₀ ℤ) (hn : n ≠ 0) (a : K) :
    W.valuation (n.prod fun i k ↦ x i ^ k) ≠ W.valuation (algebraMap K L a) := by
  intro h
  have hx1 (i : s) : (S i.val.succ).valuation (x i) = 1 :=
    valuation_eq_one_of_mem_of_notMem (hS (Fin.castSucc_le_succ i.val)) (hxS i) (hxS' i)
  -- Let `j` be the last step in the support of `n`; all `x i` with `i` in the support are units
  -- of `S j.succ`, and those with `i ≠ j` are units of `S j.castSucc`.
  let j := n.support.max' (Finsupp.support_nonempty_iff.mpr hn)
  have hj : j ∈ n.support := n.support.max'_mem _
  have hle (i) (hi : i ∈ n.support) : i ≤ j := n.support.le_max' i hi
  have hsucc (i) (hi : i ∈ n.support) : (S j.val.succ).valuation (x i) = 1 :=
    valuation_eq_one_of_le (hS (Fin.succ_le_succ_iff.mpr (hle i hi))) (hx1 i)
  have hcast (i) (hi : i ∈ n.support) (hij : i ≠ j) : (S j.val.castSucc).valuation (x i) = 1 :=
    valuation_eq_one_of_le (hS (Fin.succ_le_castSucc_iff.mpr
      (lt_of_le_of_ne (hle i hi) (Subtype.coe_ne_coe.mpr hij)))) (hx1 i)
  -- The quotient of the monomial `m` by `a` is a unit of `W`, hence of every `S k`.
  set m := n.prod fun i k ↦ x i ^ k
  have hm0 : m ≠ 0 := Finsupp.prod_ne_zero_iff.mpr fun i _ ↦
    zpow_ne_zero _ fun h0 ↦ hxS' i (h0 ▸ zero_mem _)
  have ha0 : algebraMap K L a ≠ 0 := by
    rw [← W.valuation.ne_zero_iff, ← h]
    exact W.valuation.ne_zero_iff.mpr hm0
  have hu (k) : (S k).valuation (m / algebraMap K L a) = 1 :=
    valuation_eq_one_of_le (hWS k) (by rw [map_div₀, h, div_self (by simpa using ha0)])
  -- So `a` is a unit of `S j.succ`, hence of `S j.castSucc`, which has the same pullback to `K`.
  have hasucc : (S j.val.succ).valuation (algebraMap K L a) = 1 := by
    have hmsucc : (S j.val.succ).valuation m = 1 := by
      simp only [m, Finsupp.prod, map_prod, map_zpow₀]
      exact Finset.prod_eq_one fun i hi ↦ by rw [hsucc i hi, one_zpow]
    have := hu j.val.succ
    rwa [map_div₀, hmsucc, one_div, inv_eq_one] at this
  have hacast : (S j.val.castSucc).valuation (algebraMap K L a) = 1 := by
    rw [valuation_eq_one_iff_mem_and_inv_mem _ ha0, ← map_inv₀] at hasucc ⊢
    have h' (b : K) (hb : algebraMap K L b ∈ S j.val.succ) : algebraMap K L b ∈ S j.val.castSucc :=
      mem_comap.mp ((hcomap j j.property).ge (mem_comap.mpr hb))
    exact ⟨h' a hasucc.1, h' a⁻¹ hasucc.2⟩
  -- Hence `x j ^ n j` is a unit of `S j.castSucc`, and so is `x j`, a contradiction.
  have hrest : (S j.val.castSucc).valuation (∏ i ∈ n.support.erase j, x i ^ n i) = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi ↦ by
      rw [map_zpow₀, hcast i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), one_zpow]
  have hxj : (S j.val.castSucc).valuation (x j) ^ n j = 1 := by
    have hmcast := hu j.val.castSucc
    rw [map_div₀, hacast, div_one] at hmcast
    simp only [m, Finsupp.prod] at hmcast
    rwa [← Finset.mul_prod_erase _ _ hj, map_mul, hrest, mul_one, map_zpow₀] at hmcast
  refine Finsupp.mem_support_iff.mp hj ((zpow_eq_one_iff_right₀ zero_le fun h1 ↦ ?_).mp hxj)
  exact hxS' j ((valuation_le_one_iff _ _).mp h1.le)

/-- Along a strict chain `p` of coarsenings of `W`, the steps at which the pullback to `K` does
not grow are at most `trdeg(L / K)` in number: choosing at each such step an element of the
larger coarsening outside the smaller one gives elements whose values are independent modulo the
value group of `K` (`valuation_prod_ne_of_comap_eq`), and these are algebraically independent
over `K` by Abhyankar's lemma. -/
private theorem natCard_le_toENat_trdeg (p : LTSeries (Set.Ici W)) :
    (Nat.card {i : Fin p.length // ¬comapIci (K := K) W (p i.castSucc) < comapIci W (p i.succ)} :
      ℕ∞) ≤ (Algebra.trdeg K L).toENat := by
  let s := {i : Fin p.length | ¬comapIci (K := K) W (p i.castSucc) < comapIci W (p i.succ)}
  have hstep (k : Fin p.length) : (p k.castSucc).val < (p k.succ).val := p.step k
  choose x hxS hxS' using fun i : s ↦ exists_mem_notMem_of_lt (hstep i.val)
  have hx := valuation_prod_ne_of_comap_eq (K := K) W (S := fun k ↦ (p k).val)
    (fun _ _ h ↦ p.monotone h) (fun k ↦ (p k).property) (s := s)
    (fun i hi ↦ congrArg Subtype.val ((comapIci_mono W
      (p.monotone (Fin.castSucc_le_succ i))).eq_of_not_lt (Set.mem_ofPred_eq.mp hi))) hxS hxS'
  have : (W.valuation.comap (algebraMap K L)).HasExtension W.valuation := ⟨Valuation.IsEquiv.refl⟩
  have hle := Valuation.HasExtension.lift_cardinalMk_add_le_trdeg (W.valuation.comap
    (algebraMap K L)) W.valuation hx (y := (Empty.elim : Empty → _)) algebraicIndependent_empty_type
  simpa [Cardinal.mk_eq_zero, Fintype.card_subtype, s] using OrderHomClass.mono Cardinal.toENat hle

/-- **The height bound.** The height of a valuation subring `W` of `L` is at most the height of
its pullback to `K` plus the transcendence degree of `L / K`. In particular a valuation on a field
of finite transcendence degree over `K` has finite height when its restriction to `K` does. -/
theorem ringKrullDim_le_ringKrullDim_comap_add :
    ringKrullDim W ≤ ringKrullDim (W.comap (algebraMap K L)) + (Algebra.trdeg K L).toENat := by
  rw [ringKrullDim_eq_krullDim_overring, ringKrullDim_eq_krullDim_overring]
  exact Order.krullDim_le_krullDim_add_of_monotone _ (comapIci_mono W) (natCard_le_toENat_trdeg W)

end ValuationSubring

namespace LTSeries

open Order ValuationSubring

/-- A strict chain of valuation subrings of `L` whose least member is trivial on
`k` has length at most the transcendence degree of `L` over `k`. -/
theorem length_le_toENat_trdeg_of_comap_eq_top
    {k L : Type*} [Field k] [Field L] [Algebra k L] (p : LTSeries (ValuationSubring L))
    (h : p.head.comap (algebraMap k L) = ⊤) :
    (p.length : ℕ∞) ≤ (Algebra.trdeg k L).toENat := by
  have hlen : (p.length : ℕ∞) ≤ coheight p.head := length_le_coheight_head
  have hdim : (p.length : WithBot ℕ∞) ≤ (coheight p.head : WithBot ℕ∞) := by
    exact_mod_cast hlen
  rw [coheight_eq_krullDim_Ici, ← ringKrullDim_eq_krullDim_overring] at hdim
  have hd := p.head.ringKrullDim_le_ringKrullDim_comap_add (K := k)
  rw [h, ringKrullDim_eq_zero_of_field (⊤ : ValuationSubring k), zero_add] at hd
  exact_mod_cast hdim.trans hd

end LTSeries
