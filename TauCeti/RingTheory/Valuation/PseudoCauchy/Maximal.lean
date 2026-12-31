/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PseudoCauchy.ImmediateExtension
import TauCeti.RingTheory.Valuation.Ramification.Immediate

/-!
# Maximal and algebraically maximal valued fields

A valued field `(K, v)` is *maximal* (`Valuation.IsMaximal`) when it has no proper immediate
extension, that is, no proper extension with the same value group and the same residue field. It
is *algebraically maximal* (`Valuation.IsAlgebraicallyMaximal`) when it has no proper immediate
algebraic extension. Kaplansky characterised both notions by pseudo-Cauchy families: `K` is
maximal exactly when every pseudo-Cauchy family in `K` has a pseudolimit in `K`, and algebraically
maximal exactly when every pseudo-Cauchy family of algebraic type has one.

One direction is Kaplansky's construction of immediate extensions: a pseudo-Cauchy family without a
pseudolimit in `K` acquires one in the immediate extension `K(X)` or `K[X] / (f)`, which is then a
proper extension. The other direction is van den Dries's Lemma 4.2: in an immediate extension
`L / K`, every `x ∈ L` outside `K` is a pseudolimit of a pseudo-Cauchy family in `K` with no
pseudolimit in `K`. The family runs through elements of `K` at decreasing distances from `x`,
indexed by a well-ordered cofinal set of these distances; since `L / K` is immediate, every
element of `K` can be moved closer to `x`, so these distances have no least value and no element
of `K` is closer to `x` than all of them. As in van den Dries, the characterisations therefore
only ask for pseudolimits of well-ordered pseudo-Cauchy sequences.

Immediacy of an extension `w` of `v` is expressed, as in Kaplansky's theorems, by ramification
index `1` and surjectivity of the residue field map. The definitions quantify over extensions in
the universe of `K` whose valuations take values in the value type of `v`; the characterisations
show that this restriction is harmless, as maximal fields have no proper immediate extension in
any universe and with any value type (`Valuation.IsMaximal.surjective_algebraMap`).

## Main definitions

* `Valuation.IsMaximal`: `(K, v)` has no proper immediate extension.
* `Valuation.IsAlgebraicallyMaximal`: `(K, v)` has no proper immediate algebraic extension.

## Main results

* `Valuation.HasExtension.exists_isPseudoLimit_of_notMem_range`: in an immediate extension of
  `K`, every element outside `K` is a pseudolimit of a well-ordered pseudo-Cauchy family in `K`
  without a pseudolimit in `K` (Lemma 4.2 of van den Dries).
* `Valuation.isMaximal_iff`: `K` is maximal exactly when every well-ordered pseudo-Cauchy family in
  `K` has a pseudolimit in `K` (Corollary 4.12 of van den Dries).
* `Valuation.isAlgebraicallyMaximal_iff`: `K` is algebraically maximal exactly when every
  well-ordered pseudo-Cauchy family of algebraic type in `K` has a pseudolimit in `K` (Lemma 4.15
  and Corollary 4.16 of van den Dries).
* `Valuation.IsMaximal.exists_isPseudoLimit` and
  `Valuation.IsAlgebraicallyMaximal.exists_isPseudoLimit`: conversely, pseudolimits exist for
  pseudo-Cauchy families indexed by any linear order.
* `Valuation.IsEquiv.isMaximal_iff` and `Valuation.IsEquiv.isAlgebraicallyMaximal_iff`: both
  notions depend only on the equivalence class of the valuation.
* `Valuation.IsMaximal.surjective_algebraMap` and
  `Valuation.IsAlgebraicallyMaximal.surjective_algebraMap`: the defining property holds for
  extensions in every universe and with every value type.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Math. 2111, Springer, 2014, §4.1 (Lemma 4.2) and §4.2
  (Corollary 4.12, Lemma 4.15 and Corollary 4.16).
* I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. 9 (1942), 303–321.
-/

public section

open Polynomial IsLocalRing

universe u

namespace Valuation

variable {K : Type u} {L Γ₀ Γ₁ ι : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁] [LinearOrder ι]
  {v : Valuation K Γ₀}

/-! ### Elements of immediate extensions as pseudolimits -/

/-- Every linear order has a well-ordered cofinal subset: the elements that lie above every
element preceding them in a well-ordering of the type. -/
private theorem exists_isCofinal_wellFoundedLT (α : Type*) [LinearOrder α] :
    ∃ s : Set α, IsCofinal s ∧ WellFoundedLT s := by
  refine ⟨{x | ∀ y, WellOrderingRel y x → y < x}, fun x ↦ ?_, ?_⟩
  · -- The first element of `Set.Ici x` in the well-ordering lies above all its predecessors.
    obtain ⟨m, hm, hmin⟩ := WellOrderingRel.isWellOrder.wf.has_min (Set.Ici x) ⟨x, le_rfl⟩
    exact ⟨m, fun y hy ↦ (not_le.1 fun h ↦ hmin y h hy).trans_le hm, hm⟩
  · -- On this set, `<` is contained in the well-ordering.
    refine Subrelation.wf (fun {a b} hab ↦ ?_)
      (InvImage.wf Subtype.val WellOrderingRel.isWellOrder.wf)
    rcases trichotomous_of WellOrderingRel a.val b.val with h | h | h
    · exact h
    · exact absurd (Subtype.ext h) hab.ne
    · exact absurd (a.prop _ h) hab.not_gt

namespace HasExtension

variable (v) {w : Valuation L Γ₁} [v.HasExtension w]

/-- **Lemma 4.2 of van den Dries.** Let `w` extend `v` with ramification index `1` and surjective
residue field map. Then every `x ∈ L` outside `K` is a pseudolimit of a pseudo-Cauchy family `a`
in `K`, indexed by a well-ordered type without a largest element, such that `a` has no
pseudolimit in `K`. -/
theorem exists_isPseudoLimit_of_notMem_range (hram : w.ramificationIdx K = 1)
    (hres : Function.Surjective
      (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)))
    {x : L} (hx : x ∉ Set.range (algebraMap K L)) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (_ : NoMaxOrder ι) (a : ι → K),
      w.IsPseudoLimit (fun i ↦ algebraMap K L (a i)) x ∧ v.IsPseudoCauchy a ∧
        ∀ y, ¬ v.IsPseudoLimit a y := by
  -- Classify the elements of `K` by their distance from `x`, farther ones first.
  let d : K → Γ₁ᵒᵈ := fun c ↦ OrderDual.toDual (w (x - algebraMap K L c))
  let κ := Quotient (Setoid.ker d)
  let : LinearOrder κ := LinearOrder.lift' (Setoid.kerLift d) (Setoid.kerLift_injective d)
  -- The order on `κ` is pulled back from `Γ₁ᵒᵈ` along the injective map `Setoid.kerLift d`.
  have hle {i j : κ} : i ≤ j ↔ Setoid.kerLift d i ≤ Setoid.kerLift d j := .rfl
  have hlt {i j : κ} : i < j ↔ Setoid.kerLift d i < Setoid.kerLift d j := .rfl
  -- The family `b` picks an element of each class.
  let b : κ → K := fun i ↦ i.out
  have hb (i : κ) : Setoid.kerLift d i = d (b i) := by
    conv_lhs => rw [← Quotient.out_eq i]
    exact Setoid.kerLift_mk d _
  have hne (c : K) : x - algebraMap K L c ≠ 0 := sub_ne_zero.2 fun h ↦ hx ⟨c, h.symm⟩
  -- By immediacy, every element of `K` can be moved closer to `x`.
  have : NoMaxOrder κ := ⟨fun i ↦ by
    obtain ⟨c, hc⟩ := exists_map_sub_lt v hram hres (hne (b i))
    refine ⟨⟦b i + c⟧, ?_⟩
    rw [hlt, hb, Setoid.kerLift_mk]
    simpa [d, sub_sub] using hc⟩
  -- Index the family by a well-ordered cofinal set of classes.
  obtain ⟨ι, hι, _⟩ := exists_isCofinal_wellFoundedLT κ
  have : NoMaxOrder ι := hι.noMaxOrder
  let a : ι → K := fun i ↦ b i
  obtain ⟨i₀, hi₀, -⟩ := hι ⟦0⟧
  have hxa : w.IsPseudoLimit (fun i ↦ algebraMap K L (a i)) x :=
    isPseudoLimit_def.2 ⟨⟨i₀, hi₀⟩, fun i j _ hij ↦ by
      simpa [hlt, hb, d] using Subtype.coe_lt_coe.2 hij⟩
  refine ⟨ι, inferInstance, inferInstance, inferInstance, a, hxa,
    isPseudoCauchy_algebraMap_iff.1 hxa.isPseudoCauchy, fun y hy ↦ ?_⟩
  -- A pseudolimit `y ∈ K` would be closer to `x` than every `a i`, including those as far as `y`.
  obtain ⟨i₁, h⟩ := (hxa.isPseudoLimit_iff _).1 (isPseudoLimit_algebraMap_iff.2 hy)
  obtain ⟨j, hj, hj₁⟩ := hι (max i₁.val ⟦y⟧)
  have hi₁ : i₁.val ≤ j := (le_max_left _ _).trans hj₁
  have hy' : (⟦y⟧ : κ) ≤ j := (le_max_right _ _).trans hj₁
  rw [hle, Setoid.kerLift_mk, hb] at hy'
  exact (h ⟨j, hj⟩ hi₁).not_ge (by simpa [d] using hy')

end HasExtension

/-! ### Maximal and algebraically maximal fields -/

/-- A valued field `(K, v)` is *maximal* when it has no proper immediate extension: whenever a
valuation `w` on an extension field `L` of `K` extends `v` with ramification index `1` and
surjective residue field map, `L = K`. Here `L` ranges over the universe of `K` and `w` takes
values in the value type of `v`; `Valuation.IsMaximal.surjective_algebraMap` removes both
restrictions. -/
def IsMaximal (v : Valuation K Γ₀) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] (w : Valuation L Γ₀) [v.HasExtension w],
    w.ramificationIdx K = 1 →
    Function.Surjective
      (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) →
    Function.Surjective (algebraMap K L)

/-- Unfolding lemma for `Valuation.IsMaximal`. -/
theorem isMaximal_def :
    v.IsMaximal ↔ ∀ (L : Type u) [Field L] [Algebra K L] (w : Valuation L Γ₀) [v.HasExtension w],
      w.ramificationIdx K = 1 →
      Function.Surjective
        (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) →
      Function.Surjective (algebraMap K L) :=
  .rfl

/-- A valued field `(K, v)` is *algebraically maximal* when it has no proper immediate algebraic
extension: whenever a valuation `w` on an algebraic extension field `L` of `K` extends `v` with
ramification index `1` and surjective residue field map, `L = K`. Here `L` ranges over the
universe of `K` and `w` takes values in the value type of `v`;
`Valuation.IsAlgebraicallyMaximal.surjective_algebraMap` removes both restrictions. -/
def IsAlgebraicallyMaximal (v : Valuation K Γ₀) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (w : Valuation L Γ₀)
    [v.HasExtension w], w.ramificationIdx K = 1 →
    Function.Surjective
      (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) →
    Function.Surjective (algebraMap K L)

/-- Unfolding lemma for `Valuation.IsAlgebraicallyMaximal`. -/
theorem isAlgebraicallyMaximal_def :
    v.IsAlgebraicallyMaximal ↔ ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
      (w : Valuation L Γ₀) [v.HasExtension w], w.ramificationIdx K = 1 →
      Function.Surjective
        (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) →
      Function.Surjective (algebraMap K L) :=
  .rfl

/-- A maximal valued field is algebraically maximal. -/
theorem IsMaximal.isAlgebraicallyMaximal (hv : v.IsMaximal) : v.IsAlgebraicallyMaximal :=
  fun L _ _ _ w _ ↦ hv L w

/-- **Lemma 4.15 of van den Dries.** In an algebraically maximal field, every pseudo-Cauchy family
of algebraic type has a pseudolimit. -/
theorem IsAlgebraicallyMaximal.exists_isPseudoLimit (hv : v.IsAlgebraicallyMaximal) {a : ι → K}
    (ha : v.IsPseudoCauchy a) (halg : v.IsOfAlgebraicType a) : ∃ x, v.IsPseudoLimit a x := by
  by_cases hmax : ∃ i : ι, IsMax i
  · obtain ⟨i, hi⟩ := hmax
    exact ⟨0, isPseudoLimit_of_isMax hi⟩
  have : NoMaxOrder ι := ⟨fun i ↦ not_isMax_iff.1 fun hi ↦ hmax ⟨i, hi⟩⟩
  -- Adjoin a root of a minimal polynomial `f`: it is a pseudolimit in an immediate extension.
  obtain ⟨f, hf⟩ := halg.exists_isPseudoMinpoly
  have : Fact (Irreducible f) := ⟨hf.irreducible ha⟩
  have : Module.Finite K (AdjoinRoot f) := hf.monic.finite_adjoinRoot
  obtain ⟨w, _, -, hx, hram, hres⟩ := hf.exists_valuation_adjoinRoot ha
  -- The extension is trivial, so the root is an element of `K`.
  obtain ⟨c, hc⟩ := hv (AdjoinRoot f) w hram hres (AdjoinRoot.root f)
  exact ⟨c, isPseudoLimit_algebraMap_iff.1 (hc ▸ hx)⟩

/-- **Corollary 4.12 of van den Dries, first half.** In a maximal field, every pseudo-Cauchy family
has a pseudolimit. -/
theorem IsMaximal.exists_isPseudoLimit (hv : v.IsMaximal) {a : ι → K} (ha : v.IsPseudoCauchy a) :
    ∃ x, v.IsPseudoLimit a x := by
  by_cases halg : v.IsOfAlgebraicType a
  · exact hv.isAlgebraicallyMaximal.exists_isPseudoLimit ha halg
  by_cases hmax : ∃ i : ι, IsMax i
  · obtain ⟨i, hi⟩ := hmax
    exact ⟨0, isPseudoLimit_of_isMax hi⟩
  have : NoMaxOrder ι := ⟨fun i ↦ not_isMax_iff.1 fun hi ↦ hmax ⟨i, hi⟩⟩
  -- A family of transcendental type has the pseudolimit `X` in an immediate extension `K(X)`.
  obtain ⟨w, _, -, hx, hram, hres⟩ := ha.exists_valuation_ratFunc halg
  obtain ⟨c, hc⟩ := hv (RatFunc K) w hram hres RatFunc.X
  exact ⟨c, isPseudoLimit_algebraMap_iff.1 (hc ▸ hx)⟩

/-- If every pseudo-Cauchy family in `K` indexed by a well-ordered type without a largest element
has a pseudolimit in `K`, then every immediate extension of `K` is trivial. -/
private theorem surjective_algebraMap_of_forall_exists_isPseudoLimit
    (h : ∀ (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] [NoMaxOrder ι] (a : ι → K),
      v.IsPseudoCauchy a → ∃ x, v.IsPseudoLimit a x)
    {w : Valuation L Γ₁} [v.HasExtension w] (hram : w.ramificationIdx K = 1)
    (hres : Function.Surjective
      (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring))) :
    Function.Surjective (algebraMap K L) := by
  intro x
  by_contra hx
  obtain ⟨ι, _, _, _, a, -, ha, hna⟩ :=
    HasExtension.exists_isPseudoLimit_of_notMem_range v hram hres (x := x) hx
  obtain ⟨y, hy⟩ := h ι a ha
  exact hna y hy

/-- If every pseudo-Cauchy family of algebraic type in `K` indexed by a well-ordered type without
a largest element has a pseudolimit in `K`, then every immediate algebraic extension of `K` is
trivial. -/
private theorem surjective_algebraMap_of_forall_exists_isPseudoLimit_of_isOfAlgebraicType
    [Algebra.IsAlgebraic K L]
    (h : ∀ (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] [NoMaxOrder ι] (a : ι → K),
      v.IsPseudoCauchy a → v.IsOfAlgebraicType a → ∃ x, v.IsPseudoLimit a x)
    {w : Valuation L Γ₁} [v.HasExtension w] (hram : w.ramificationIdx K = 1)
    (hres : Function.Surjective
      (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring))) :
    Function.Surjective (algebraMap K L) := by
  intro x
  by_contra hx
  obtain ⟨ι, _, _, _, a, hxa, ha, hna⟩ :=
    HasExtension.exists_isPseudoLimit_of_notMem_range v hram hres (x := x) hx
  -- As `x` is algebraic over `K`, the family is of algebraic type.
  obtain ⟨y, hy⟩ :=
    h ι a ha (hxa.isOfAlgebraicType_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x))
  exact hna y hy

/-- **Corollary 4.12 of van den Dries.** A valued field is maximal exactly when every pseudo-Cauchy
sequence in it has a pseudolimit in it. The families on the right are indexed by well-ordered types
in the universe of `K`; `Valuation.IsMaximal.exists_isPseudoLimit` covers all linearly ordered
index types in every universe. -/
theorem isMaximal_iff :
    v.IsMaximal ↔ ∀ (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] (a : ι → K),
      v.IsPseudoCauchy a → ∃ x, v.IsPseudoLimit a x :=
  ⟨fun hv _ _ _ _ ha ↦ hv.exists_isPseudoLimit ha, fun h _ _ _ _ _ hram hres ↦
    surjective_algebraMap_of_forall_exists_isPseudoLimit (fun ι _ _ _ a ha ↦ h ι a ha) hram hres⟩

/-- **Corollary 4.16 of van den Dries.** A valued field is algebraically maximal exactly when every
pseudo-Cauchy sequence of algebraic type in it has a pseudolimit in it. The families on the right
are indexed by well-ordered types in the universe of `K`;
`Valuation.IsAlgebraicallyMaximal.exists_isPseudoLimit` covers all linearly ordered index types in
every universe. -/
theorem isAlgebraicallyMaximal_iff :
    v.IsAlgebraicallyMaximal ↔ ∀ (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] (a : ι → K),
      v.IsPseudoCauchy a → v.IsOfAlgebraicType a → ∃ x, v.IsPseudoLimit a x :=
  ⟨fun hv _ _ _ _ ha halg ↦ hv.exists_isPseudoLimit ha halg, fun h _ _ _ _ _ _ hram hres ↦
    surjective_algebraMap_of_forall_exists_isPseudoLimit_of_isOfAlgebraicType
      (fun ι _ _ _ a ha halg ↦ h ι a ha halg) hram hres⟩

/-- Equivalent valuations have the same maximal fields. -/
theorem IsEquiv.isMaximal_iff {w : Valuation K Γ₁} (h : v.IsEquiv w) :
    v.IsMaximal ↔ w.IsMaximal := by
  simp only [Valuation.isMaximal_iff, h.isPseudoCauchy_iff, h.isPseudoLimit_iff]

/-- Equivalent valuations have the same algebraically maximal fields. -/
theorem IsEquiv.isAlgebraicallyMaximal_iff {w : Valuation K Γ₁} (h : v.IsEquiv w) :
    v.IsAlgebraicallyMaximal ↔ w.IsAlgebraicallyMaximal := by
  simp only [Valuation.isAlgebraicallyMaximal_iff, h.isPseudoCauchy_iff, h.isPseudoLimit_iff,
    h.isOfAlgebraicType_iff]

/-- A maximal valued field has no proper immediate extension, in any universe and for valuations
with any value type: if `w` on `L` extends `v` with ramification index `1` and surjective residue
field map, then `L = K`. -/
theorem IsMaximal.surjective_algebraMap (hv : v.IsMaximal) {w : Valuation L Γ₁}
    [v.HasExtension w] (hram : w.ramificationIdx K = 1)
    (hres : Function.Surjective
      (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring))) :
    Function.Surjective (algebraMap K L) :=
  surjective_algebraMap_of_forall_exists_isPseudoLimit
    (fun _ _ _ _ _ ha ↦ hv.exists_isPseudoLimit ha) hram hres

/-- An algebraically maximal valued field has no proper immediate algebraic extension, in any
universe and for valuations with any value type: if `w` on an algebraic extension `L` extends `v`
with ramification index `1` and surjective residue field map, then `L = K`. -/
theorem IsAlgebraicallyMaximal.surjective_algebraMap [Algebra.IsAlgebraic K L]
    (hv : v.IsAlgebraicallyMaximal) {w : Valuation L Γ₁} [v.HasExtension w]
    (hram : w.ramificationIdx K = 1)
    (hres : Function.Surjective
      (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring))) :
    Function.Surjective (algebraMap K L) :=
  surjective_algebraMap_of_forall_exists_isPseudoLimit_of_isOfAlgebraicType
    (fun _ _ _ _ _ ha halg ↦ hv.exists_isPseudoLimit ha halg) hram hres

end Valuation
