/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.Algebra.GroupWithZero.Annihilator
public import TauCeti.RingTheory.Jacobson.TNilpotent

/-!
# Nil sets under the ascending chain condition on left annihilators

This file proves two results of J. W. Fisher on rings, or more generally monoids with zero, whose
left annihilators `Set.leftAnnihilator X` satisfy the ascending chain condition, stated through the
instance `WellFoundedGT (Set.range Set.leftAnnihilator)`. They are the ring-theoretic half of the
theorem that nil subrings of the endomorphism ring of an Artinian or Noetherian module are
nilpotent; the module-theoretic half is `TauCeti.ModCat.exists_prod_eq_zero_of_isNilpotent`.

* `TauCeti.IsLeftTNilpotent.exists_prod_eq_zero`: a left T-nilpotent subset is nilpotent, that is,
  all products of some fixed number of its members vanish [Fisher 1970, Prop. 1.5]. The left
  annihilators of the sets of `k`-fold products increase with `k`; if some product of the
  length at which they stabilize were nonzero, there would be an infinite sequence in the subset
  with nonzero initial products (not necessarily extending the given product).
* `TauCeti.exists_seq_of_not_isLeftTNilpotent`: Fisher's selection lemma [Fisher 1972, Lemma 1.3].
  If a multiplicatively closed set `I` of nilpotent elements is not left T-nilpotent, there is a
  sequence `x` in `I` whose initial products `x 0 * ⋯ * x (n - 1)` are all nonzero but are killed
  on the right by each of their own factors. Fisher states it for nil subrings; the proof only
  compares left annihilators of products of members of `I` and uses that such products are
  nilpotent, so it applies to multiplicatively closed nil sets.

## References

* J. W. Fisher, *On the nilpotency of nil subrings*, Canad. J. Math. 22 (1970), 1211–1216,
  Proposition 1.5.
* J. W. Fisher, *Nil subrings of endomorphism rings of modules*, Proc. Amer. Math. Soc. 34 (1972),
  75–78, Lemmas 1.2 and 1.3.
-/

public section

namespace TauCeti

universe u

variable {S : Type u} [MonoidWithZero S]

open Set (leftAnnihilator mem_leftAnnihilator mem_leftAnnihilator_singleton
  zero_mem_leftAnnihilator)

/-- The product `x i * x (i + 1) * ⋯ * x (i + len - 1)` of a block of consecutive terms. -/
private def blockProd (x : ℕ → S) (i len : ℕ) : S :=
  ((List.range len).map fun l ↦ x (i + l)).prod

/-- `List.range_add` for initial products, with the second factor written as a `blockProd`. -/
private theorem prod_range_add_eq_mul_blockProd (x : ℕ → S) (i len : ℕ) :
    ((List.range (i + len)).map x).prod = ((List.range i).map x).prod * blockProd x i len := by
  simp [blockProd, List.range_add, List.prod_append, Function.comp_def]

private theorem blockProd_succ (x : ℕ → S) (i len : ℕ) :
    blockProd x i (len + 1) = x i * blockProd x (i + 1) len := by
  simp only [blockProd, List.prod_range_succ', add_zero]
  exact congrArg (x i * ·) (congrArg List.prod (List.map_congr_left fun l _ ↦ by congr 1; omega))

private theorem blockProd_mem {I : Set S} (hI : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ I) {x : ℕ → S}
    (hx : ∀ i, x i ∈ I) (i len : ℕ) : blockProd x i (len + 1) ∈ I :=
  List.prod_induction_nonempty (· ∈ I) (fun a b ha hb ↦ hI a ha b hb) (by simp)
    (List.forall_mem_map.2 fun _ _ ↦ hx _)

/-- Iterating a selector `f` from `1`: if an invariant `Q` holds at `1` and passes from `c` to
`c * f c`, there is a sequence `x` whose initial products all satisfy `Q`, each term being the
value of `f` at the initial product before it. -/
private theorem exists_seq_of_selector {Q : S → Prop} {f : S → S} (h1 : Q 1)
    (hf : ∀ c, Q c → Q (c * f c)) :
    ∃ x : ℕ → S, (∀ n, Q ((List.range n).map x).prod) ∧
      ∀ n, x n = f ((List.range n).map x).prod := by
  let c : ℕ → S := fun n ↦ Nat.rec 1 (fun _ c ↦ c * f c) n
  have hprod (n : ℕ) : ((List.range n).map fun k ↦ f (c k)).prod = c n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.prod_range_succ, ih]
  refine ⟨fun k ↦ f (c k), fun n ↦ ?_, fun n ↦ by rw [hprod]⟩
  rw [hprod]
  induction n with
  | zero => exact h1
  | succ n ih => exact hf _ ih

/-- `c` *has an infinite chain* in `I`: some sequence `z` in `I` has `c * z 0 * ⋯ * z (t - 1) ≠ 0`
for every `t`. -/
private def HasChain (I : Set S) (c : S) : Prop :=
  ∃ z : ℕ → S, (∀ j, z j ∈ I) ∧ ∀ t, c * ((List.range t).map z).prod ≠ 0

private theorem HasChain.exists_mul {I : Set S} {c : S} (h : HasChain I c) :
    ∃ y ∈ I, HasChain I (c * y) := by
  obtain ⟨z, hzI, hz⟩ := h
  refine ⟨z 0, hzI 0, fun j ↦ z (j + 1), fun j ↦ hzI _, fun t ↦ ?_⟩
  simpa [List.prod_range_succ', mul_assoc] using hz (t + 1)

variable [WellFoundedGT (Set.range (leftAnnihilator (S := S)))]

/-- **Left T-nilpotent sets are nilpotent under the ascending chain condition on left
annihilators** [Fisher 1970, Prop. 1.5]: if every sequence in `I` has a vanishing initial product,
then all products of some fixed number of members of `I` vanish. -/
theorem IsLeftTNilpotent.exists_prod_eq_zero {I : Set S} (hI : IsLeftTNilpotent I) :
    ∃ n, ∀ a : Fin n → S, (∀ i, a i ∈ I) → (List.ofFn a).prod = 0 := by
  -- `P k` is the set of products of `k` members of `I`.
  let P : ℕ → Set S := fun k ↦ {p | ∃ a : Fin k → S, (∀ i, a i ∈ I) ∧ (List.ofFn a).prod = p}
  have hmono (k : ℕ) : leftAnnihilator (P k) ⊆ leftAnnihilator (P (k + 1)) := by
    refine fun c hc ↦ mem_leftAnnihilator.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [List.ofFn_succ', List.prod_concat, ← mul_assoc,
      mem_leftAnnihilator.1 hc _ ⟨_, fun i ↦ ha _, rfl⟩, zero_mul]
  -- The left annihilators of the `P k` stabilize at some `m`.
  obtain ⟨m, hm⟩ := exists_maximalFor_of_wellFoundedGT (fun _ : ℕ ↦ True)
    (fun k ↦ Set.rangeFactorization leftAnnihilator (P k)) ⟨0, trivial⟩
  have hstab : leftAnnihilator (P (m + 1)) = leftAnnihilator (P m) :=
    congrArg Subtype.val ((hm.2 trivial (hmono m)).antisymm (hmono m))
  refine ⟨m, fun a ha ↦ by_contra fun hne ↦ ?_⟩
  -- Outside `leftAnnihilator (P m)`, every element can be extended on the right by a member of
  -- `I` without entering it, so iterating from `1` gives a sequence with nonzero initial products.
  have step (c : S) (hc : c ∉ leftAnnihilator (P m)) : ∃ x ∈ I, c * x ∉ leftAnnihilator (P m) := by
    rw [← hstab] at hc
    simp only [mem_leftAnnihilator, not_forall] at hc
    obtain ⟨_, ⟨b, hb, rfl⟩, hcb⟩ := hc
    refine ⟨b 0, hb 0, fun h ↦ hcb ?_⟩
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    exact mem_leftAnnihilator.1 h _ ⟨_, fun i ↦ hb _, rfl⟩
  choose! f hfI hf using step
  obtain ⟨x, hx, hxf⟩ := exists_seq_of_selector (Q := (· ∉ leftAnnihilator (P m)))
    (fun h ↦ hne (by simpa using mem_leftAnnihilator.1 h _ ⟨a, ha, rfl⟩)) hf
  obtain ⟨n, hn⟩ := isLeftTNilpotent_iff.1 hI x fun n ↦ hxf n ▸ hfI _ (hx n)
  exact hx n (hn ▸ zero_mem_leftAnnihilator _)

/-- The inductive construction in Fisher's selection lemma: a sequence `x` in `I` with nonzero
initial products, each term having a maximal left annihilator among the members `y` of `I` for
which the previous initial product times `y` still has an infinite chain. -/
private theorem exists_seq_maximal {I : Set S} (h : ¬ IsLeftTNilpotent I) :
    ∃ x : ℕ → S, (∀ i, x i ∈ I) ∧ (∀ n, HasChain I ((List.range n).map x).prod) ∧
      ∀ i, ∀ y ∈ I, HasChain I (((List.range i).map x).prod * y) →
        leftAnnihilator {x i} ⊆ leftAnnihilator {y} →
          leftAnnihilator {y} = leftAnnihilator {x i} := by
  have sel (c : S) (hc : HasChain I c) : ∃ y ∈ I, HasChain I (c * y) ∧ ∀ y' ∈ I,
      HasChain I (c * y') → leftAnnihilator {y} ⊆ leftAnnihilator {y'} →
        leftAnnihilator {y'} = leftAnnihilator {y} := by
    obtain ⟨y, hy, hmax⟩ := exists_maximalFor_of_wellFoundedGT
      (fun y ↦ y ∈ I ∧ HasChain I (c * y))
      (fun y ↦ Set.rangeFactorization leftAnnihilator {y}) hc.exists_mul
    exact ⟨y, hy.1, hy.2, fun y' hy'I hy' hle ↦
      congrArg Subtype.val ((hmax ⟨hy'I, hy'⟩ hle).antisymm hle)⟩
  choose! g hgI hgC hgmax using sel
  have h1 : HasChain I 1 := by
    simp only [isLeftTNilpotent_iff, not_forall, not_exists] at h
    obtain ⟨z, hzI, hz⟩ := h
    exact ⟨z, hzI, fun t ↦ by simpa using hz t⟩
  obtain ⟨x, hx, hxg⟩ := exists_seq_of_selector h1 hgC
  refine ⟨x, fun i ↦ hxg i ▸ hgI _ (hx i), hx, fun i ↦ ?_⟩
  rw [hxg i]
  exact hgmax _ (hx i)

/-- **Fisher's selection lemma** [Fisher 1972, Lemma 1.3]. Under the ascending chain condition on
left annihilators, if a multiplicatively closed set `I` of nilpotent elements is not left
T-nilpotent, there is a sequence `x` in `I` whose initial products `x 0 * ⋯ * x (n - 1)` are all
nonzero, while each of them is killed on the right by each of its own factors `x i`, `i < n`. -/
theorem exists_seq_of_not_isLeftTNilpotent {I : Set S} (hI : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ I)
    (hnil : ∀ a ∈ I, IsNilpotent a) (h : ¬ IsLeftTNilpotent I) :
    ∃ x : ℕ → S, (∀ i, x i ∈ I) ∧ (∀ n, ((List.range n).map x).prod ≠ 0) ∧
      ∀ i n, i < n → ((List.range n).map x).prod * x i = 0 := by
  obtain ⟨x, hxI, hxC, hmax⟩ := exists_seq_maximal h
  have hne (n : ℕ) : ((List.range n).map x).prod ≠ 0 := by
    obtain ⟨_, -, hz⟩ := hxC n
    simpa using hz 0
  -- The left annihilator of `x i` is that of every block `x i * ⋯ * x (i + len)`.
  have hblock (i len : ℕ) :
      leftAnnihilator {blockProd x i (len + 1)} = leftAnnihilator {x i} := by
    refine hmax i _ (blockProd_mem hI hxI i len) ?_ fun a ha ↦ ?_
    · rw [← prod_range_add_eq_mul_blockProd, ← add_assoc]
      exact hxC _
    · rw [mem_leftAnnihilator_singleton] at ha ⊢
      rw [blockProd_succ, ← mul_assoc, ha, zero_mul]
  refine ⟨x, hxI, hne, fun i n hin ↦ by_contra fun hP ↦ ?_⟩
  obtain ⟨len, rfl⟩ : ∃ len, n = i + (len + 1) := ⟨n - i - 1, by omega⟩
  -- With `w = x i * ⋯ * x (n - 1)`, the element `w * x i` of `I` has the same left annihilator as
  -- `x i`, which is impossible as `w` is nilpotent and `x i ≠ 0`.
  set w := blockProd x i (len + 1) with hw
  have hP' (t : ℕ) : ((List.range (i + (len + 1))).map x).prod * blockProd x i (t + 1) ≠ 0 :=
    fun h0 ↦ hP ((mem_leftAnnihilator_singleton.1 (hblock i t ▸
      mem_leftAnnihilator_singleton.2 h0)))
  have hwx : leftAnnihilator {w * x i} = leftAnnihilator {x i} := by
    refine hmax i _ (hI _ (blockProd_mem hI hxI i len) _ (hxI i)) ?_ fun a ha ↦ ?_
    · refine ⟨fun t ↦ x (i + 1 + t), fun _ ↦ hxI _, fun t h0 ↦ hP' t ?_⟩
      rw [prod_range_add_eq_mul_blockProd, ← hw, blockProd_succ, ← h0]
      simp only [blockProd, mul_assoc]
    · rw [mem_leftAnnihilator_singleton] at ha ⊢
      rw [hw, blockProd_succ, ← mul_assoc, ← mul_assoc, ha, zero_mul, zero_mul]
  obtain ⟨k, hk⟩ := hnil w (blockProd_mem hI hxI i len)
  have hzero (k : ℕ) (hk : w ^ k * x i = 0) : x i = 0 := by
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      refine ih (mem_leftAnnihilator_singleton.1 ?_)
      rw [← hwx, mem_leftAnnihilator_singleton, ← mul_assoc, ← pow_succ]
      exact hk
  refine hne (i + 1) ?_
  rw [List.prod_range_succ, hzero k (by rw [hk, zero_mul]), mul_zero]

end TauCeti
