/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.VonNeumann
public import TauCeti.ModelTheory.SetTheory.Class

import Mathlib.ModelTheory.Encoding

/-!
# The Lévy–Montague reflection theorem for cumulative hierarchies

Let `W : Ordinal.{u} → ZFSet.{u}` be monotone for inclusion and continuous at limit ordinals
(`W λ = ⋃ α < λ, W α`), with union `C = ⋃ α, (W α : Set ZFSet.{u})`. The **Lévy–Montague
reflection theorem** states that the ordinals `β` whose inclusion `W β ↪ C` is an elementary
embedding for `FirstOrder.Language.set` form a closed unbounded (`IsClub`) class in `Ordinal.{u}`.
In the bounded form, for a regular uncountable cardinal `κ` and a monotone continuous family
`W : Set.Iio κ.ord → ZFSet.{u}` of sets of cardinality below `κ`, the elementary levels form a
closed unbounded subset of `Set.Iio κ.ord`.

Both forms follow from a general first-order reflection theorem for continuous increasing chains of
substructures `S : ι → L.Substructure M` indexed by a well-order `ι` with `ℵ₀ < Order.cof ι`,
language cardinality below `Order.cof ι`, and each level of cardinality below `Order.cof ι`. For
each bounded formula `φ` with `n + 1` bound variables, the Tarski–Vaught closure levels form a club
in `ι`, and intersecting over all formulas via `IsClub.iInter` yields a club of elementary levels.

## Main declarations

* `FirstOrder.Language.Substructure.isElementary_iff_forall_exists`: Tarski–Vaught equivalence.
* `FirstOrder.Language.Substructure.isClub_setOf_isElementary`,
  `FirstOrder.Language.Substructure.isClub_setOf_isElementary_of_countable`: reflection for
  continuous chains of substructures over well-orders of uncountable cofinality.
* `FirstOrder.Language.card_set`, `FirstOrder.Language.set.instCountableSymbols`: `Language.set`
  has cardinality `1` and countably many symbols.
* `ZFClass.substructureOf`, `ZFClass.substructureOfEquiv`,
  `ZFClass.isElementary_substructureOf_iff`: sets included in a class as substructures.
* `ZFSet.isClub_setOf_elementary`, `ZFSet.exists_reflection_level`,
  `ZFSet.reflection_cumulativeHierarchy`: unbounded Lévy–Montague reflection.
* `ZFSet.isClub_setOf_elementary_univ`, `ZFSet.exists_reflection_level_univ`: reflection into
  `ZFSet.{u}` when the hierarchy covers `Set.univ`.
* `ZFSet.isClub_setOf_elementary_Iio`, `ZFSet.isClub_setOf_elementary_Iio_of_ordinal`,
  `ZFSet.exists_reflection_level_lt`: bounded reflection below a regular uncountable cardinal.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12.
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter IV.
-/

public section

universe u v w uL vL

open FirstOrder FirstOrder.Language Cardinal Order Ordinal Set

/-! ### Abstract first-order reflection for continuous chains of substructures -/

namespace FirstOrder.Language.Substructure

section TarskiVaught

variable {L : Language.{uL, vL}} {M : Type w} [L.Structure M]

/-- The **Tarski–Vaught criterion** as an equivalence: a substructure `S` of `M` is elementary
if and only if every witness in `M` for a bounded formula over parameters in `S` can be replaced
by a witness in `S`. -/
theorem isElementary_iff_forall_exists (S : L.Substructure M) :
    S.IsElementary ↔
      ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → S) (a : M),
        φ.Realize default (Fin.snoc (Subtype.val ∘ x) a) →
          ∃ b : S, φ.Realize default (Fin.snoc (Subtype.val ∘ x) (b : M)) := by
  refine ⟨fun hS n φ x a ha ↦ ?_, S.isElementary_of_exists⟩
  let E : L.ElementarySubstructure M := ⟨S, hS⟩
  have hdef : (⇑E.subtype ∘ default : Empty → M) = default := Subsingleton.elim _ _
  have hexM : φ.ex.Realize (⇑E.subtype ∘ default) (⇑E.subtype ∘ x) := by
    rw [hdef, BoundedFormula.realize_ex]
    exact ⟨a, ha⟩
  have hexS : φ.ex.Realize default x := (E.subtype.map_boundedFormula φ.ex default x).1 hexM
  obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.1 hexS
  refine ⟨b, ?_⟩
  have hM := (E.subtype.map_boundedFormula φ default (Fin.snoc x b)).2 hb
  rwa [hdef, Fin.comp_snoc] at hM

end TarskiVaught

section ChainReflection

variable {L : Language.{uL, vL}} {M : Type w} [L.Structure M]

private theorem isSuccLimit_of_isLUB_of_notMem {ι : Type v} [LinearOrder ι] {t : Set ι} {a : ι}
    (ht₀ : t.Nonempty) (ha : IsLUB t a) (hnot : a ∉ t) : IsSuccLimit a := by
  refine ⟨?_, fun b hba ↦ ?_⟩
  · intro hmin
    obtain ⟨c, hct⟩ := ht₀
    exact hnot ((le_antisymm (ha.left hct) (hmin (ha.left hct))) ▸ hct)
  · have hnotub : b ∉ upperBounds t := fun hub ↦ hba.lt.not_ge (ha.right hub)
    simp only [mem_upperBounds, not_forall, not_le] at hnotub
    obtain ⟨c, hct, hbc⟩ := hnotub
    have hca : c < a := lt_of_le_of_ne (ha.left hct) fun h ↦ hnot (h ▸ hct)
    exact hba.right hbc hca

private theorem iUnion_eq_of_isLUB {ι : Type v} [LinearOrder ι] {S : ι → L.Substructure M}
    (hmono : Monotone S)
    (hcont : ∀ o : ι, IsSuccLimit o → (S o : Set M) = ⋃ a < o, (S a : Set M))
    {t : Set ι} (ht₀ : t.Nonempty) {a : ι} (ha : IsLUB t a) :
    (S a : Set M) = ⋃ b ∈ t, (S b : Set M) := by
  by_cases hat : a ∈ t
  · refine Subset.antisymm (subset_biUnion_of_mem (u := fun b ↦ (S b : Set M)) hat) ?_
    exact iUnion₂_subset fun b hbt ↦ hmono (ha.left hbt)
  · rw [hcont a (isSuccLimit_of_isLUB_of_notMem ht₀ ha hat)]
    refine Subset.antisymm (iUnion₂_subset fun b hba ↦ ?_) (iUnion₂_subset fun b hbt ↦ ?_)
    · have hnotub : b ∉ upperBounds t := fun hub ↦ hba.not_ge (ha.right hub)
      simp only [mem_upperBounds, not_forall, not_le] at hnotub
      obtain ⟨c, hct, hbc⟩ := hnotub
      have hsub : (S b : Set M) ⊆ (S c : Set M) := hmono hbc.le
      exact hsub.trans (subset_biUnion_of_mem (u := fun x ↦ (S x : Set M)) hct)
    · have hba : b < a := lt_of_le_of_ne (ha.left hbt) fun h ↦ hat (h ▸ hbt)
      exact Set.subset_iUnion_of_subset b (Set.subset_iUnion (fun _ : b < a ↦ (S b : Set M)) hba)

private theorem exists_mem_of_fin_mem_iUnion {ι : Type v} [LinearOrder ι]
    {S : ι → L.Substructure M} (hmono : Monotone S) {t : Set ι} (ht₀ : t.Nonempty) {a : ι}
    (hu : (S a : Set M) = ⋃ b ∈ t, (S b : Set M)) {n : ℕ} (x : Fin n → S a) :
    ∃ b ∈ t, ∀ i : Fin n, (x i : M) ∈ S b := by
  have hx : ∀ i : Fin n, ∃ b ∈ t, (x i : M) ∈ S b := fun i ↦ by
    have hmem : (x i : M) ∈ ⋃ b ∈ t, (S b : Set M) := hu ▸ (x i).prop
    simpa [mem_iUnion] using hmem
  choose g hg_mem hg_sub using hx
  obtain ⟨b₀, hb₀⟩ := ht₀
  classical
  let s : Finset ι := insert b₀ (Finset.univ.image g)
  refine ⟨s.max' (Finset.insert_nonempty _ _), ?_, fun i ↦ ?_⟩
  · have hmax : s.max' (Finset.insert_nonempty _ _) ∈ s := Finset.max'_mem _ _
    rcases Finset.mem_insert.1 hmax with h | h
    · rw [h]; exact hb₀
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      rw [← hi]; exact hg_mem i
  · have hmem : g i ∈ s :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ i))
    exact hmono (Finset.le_max' s (g i) hmem) (hg_sub i)

/-- The set of levels in a chain `S` satisfying the Tarski–Vaught witness property for `φ`. -/
private def tvClosed {ι : Type v} (S : ι → L.Substructure M) (n : ℕ)
    (φ : L.BoundedFormula Empty (n + 1)) : Set ι :=
  {β : ι | ∀ (x : Fin n → S β) (a : M),
    φ.Realize default (Fin.snoc (Subtype.val ∘ x) a) →
      ∃ b : S β, φ.Realize default (Fin.snoc (Subtype.val ∘ x) (b : M))}

private theorem dirSupClosed_tvClosed {ι : Type v} [LinearOrder ι] (S : ι → L.Substructure M)
    (hmono : Monotone S)
    (hcont : ∀ o : ι, IsSuccLimit o → (S o : Set M) = ⋃ a < o, (S a : Set M))
    (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) :
    DirSupClosed (tvClosed S n φ) := by
  intro t ht ht₀ _ β hβ x a ha
  have hu := iUnion_eq_of_isLUB hmono hcont ht₀ hβ
  obtain ⟨γ, hγt, hγx⟩ := exists_mem_of_fin_mem_iUnion hmono ht₀ hu x
  let x' : Fin n → S γ := fun i ↦ ⟨(x i : M), hγx i⟩
  have hcomp : (Subtype.val ∘ x' : Fin n → M) = Subtype.val ∘ x := rfl
  obtain ⟨b, hb⟩ := ht hγt x' a (hcomp.symm ▸ ha)
  exact ⟨⟨(b : M), hmono (hβ.left hγt) b.prop⟩, hcomp ▸ hb⟩

private theorem card_fin_fun_lt {c d : Cardinal} (hc : ℵ₀ < c) (hd : d < c) (n : ℕ) :
    d ^ n < c := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using one_lt_aleph0.trans hc
  · rcases lt_or_ge d ℵ₀ with hfin | hinf
    · rw [← Cardinal.power_natCast]
      exact (power_lt_aleph0 hfin natCast_lt_aleph0).trans hc
    · rwa [power_nat_eq hinf (Nat.one_le_iff_ne_zero.2 hn)]

private theorem exists_step_tvClosed {ι : Type v} [LinearOrder ι]
    (S : ι → L.Substructure M) (hmono : Monotone S)
    (hcov : ⋃ a : ι, (S a : Set M) = Set.univ)
    (hι : ℵ₀ < Order.cof ι)
    (hcard : ∀ a : ι, Cardinal.lift.{v} #(S a) < Cardinal.lift.{w} (Order.cof ι))
    (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (α : ι) :
    ∃ γ : ι, ∀ (x : Fin n → S α) (a : M),
      φ.Realize default (Fin.snoc (Subtype.val ∘ x) a) →
        ∃ b : S γ, φ.Realize default (Fin.snoc (Subtype.val ∘ x) (b : M)) := by
  classical
  have hwitness : ∀ x : Fin n → S α,
      (∃ a : M, φ.Realize default (Fin.snoc (Subtype.val ∘ x) a)) →
        ∃ γ : ι, ∃ b : S γ, φ.Realize default (Fin.snoc (Subtype.val ∘ x) (b : M)) := by
    rintro x ⟨a, ha⟩
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ a)
    exact ⟨γ, ⟨a, hγ⟩, ha⟩
  let g : (Fin n → S α) → ι := fun x ↦
    if h : ∃ a : M, φ.Realize default (Fin.snoc (Subtype.val ∘ x) a) then
      Classical.choose (hwitness x h)
    else α
  have hmk : #(Set.range g) < Order.cof ι := by
    rw [← Cardinal.lift_lt.{v, w}]
    refine mk_range_le_lift.trans_lt ?_
    have hpow : Cardinal.lift.{v} #(Fin n → S α) = (Cardinal.lift.{v} #(S α)) ^ n := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fin]
      simp [← Cardinal.power_natCast]
    rw [hpow]
    exact card_fin_fun_lt (by simpa using hι) (hcard α) n
  have hnotcof : ¬ IsCofinal (Set.range g) := fun hcof ↦ hmk.not_ge (Order.cof_le hcof)
  have : Nonempty ι := ⟨α⟩
  have : NoMaxOrder ι :=
    (noTopOrder_iff_noMaxOrder ι).1 (Order.one_lt_cof_iff.1 (one_lt_aleph0.trans hι))
  obtain ⟨δ, hδ⟩ := not_isCofinal_iff_bddAbove.1 hnotcof
  refine ⟨δ, fun x a ha ↦ ?_⟩
  have hex : ∃ a : M, φ.Realize default (Fin.snoc (Subtype.val ∘ x) a) := ⟨a, ha⟩
  obtain ⟨b, hb⟩ := Classical.choose_spec (hwitness x hex)
  have hgx : Classical.choose (hwitness x hex) ≤ δ := by
    have hge : g x = Classical.choose (hwitness x hex) := dite_eq_left hex
    exact hge ▸ hδ ⟨x, rfl⟩
  exact ⟨⟨(b : M), hmono hgx b.prop⟩, hb⟩

private theorem isCofinal_tvClosed {ι : Type v} [LinearOrder ι] [WellFoundedLT ι]
    (S : ι → L.Substructure M) (hmono : Monotone S)
    (hcont : ∀ o : ι, IsSuccLimit o → (S o : Set M) = ⋃ a < o, (S a : Set M))
    (hcov : ⋃ a : ι, (S a : Set M) = Set.univ)
    (hι : ℵ₀ < Order.cof ι)
    (hcard : ∀ a : ι, Cardinal.lift.{v} #(S a) < Cardinal.lift.{w} (Order.cof ι))
    (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) :
    IsCofinal (tvClosed S n φ) := by
  choose step hstep_tv using exists_step_tvClosed S hmono hcov hι hcard n φ
  intro α₀
  have : Nonempty ι := ⟨α₀⟩
  let _ := WellFoundedLT.toOrderBot ι
  let _ := WellFoundedLT.conditionallyCompleteLinearOrderBot ι
  let f : ℕ → ι := fun k ↦ step^[k] α₀
  have hf_bdd : BddAbove (Set.range f) := by
    refine BddAbove.of_not_isCofinal fun hcof ↦ (Order.cof_le hcof).not_gt ?_
    have hlt : Cardinal.lift.{0, v} #(Set.range f) < Cardinal.lift.{0, v} (Order.cof ι) :=
      mk_range_le_lift.trans_lt (by simpa using hι)
    exact Cardinal.lift_lt.1 hlt
  let β : ι := sSup (Set.range f)
  have hβ_lub : IsLUB (Set.range f) β := isLUB_csSup (Set.range_nonempty f) hf_bdd
  refine ⟨β, ?_, hβ_lub.left ⟨0, rfl⟩⟩
  intro x a ha
  have hu := iUnion_eq_of_isLUB hmono hcont (Set.range_nonempty f) hβ_lub
  obtain ⟨γ, ⟨k, rfl⟩, hkx⟩ := exists_mem_of_fin_mem_iUnion hmono (Set.range_nonempty f) hu x
  let x' : Fin n → S (f k) := fun i ↦ ⟨(x i : M), hkx i⟩
  obtain ⟨b, hb⟩ := hstep_tv (f k) x' a ha
  have hstep_eq : step (f k) = f (k + 1) := (Function.iterate_succ_apply' step k α₀).symm
  have hle : step (f k) ≤ β := hstep_eq ▸ hβ_lub.left ⟨k + 1, rfl⟩
  exact ⟨⟨(b : M), hmono hle b.prop⟩, hb⟩

private theorem card_sigma_boundedFormula_succ_lt {ι : Type v} [LinearOrder ι]
    (hι : ℵ₀ < Order.cof ι)
    (hL : Cardinal.lift.{v} L.card < Cardinal.lift.{max uL vL} (Order.cof ι)) :
    Cardinal.lift.{v} #(Σ n : ℕ, L.BoundedFormula Empty (n + 1)) <
      Cardinal.lift.{max uL vL} (Order.cof ι) := by
  have hinj : Function.Injective
      (fun p : Σ n : ℕ, L.BoundedFormula Empty (n + 1) ↦
        (⟨p.fst + 1, p.snd⟩ : Σ n : ℕ, L.BoundedFormula Empty n)) := by
    rintro ⟨n₁, φ₁⟩ ⟨n₂, φ₂⟩ h
    cases h
    rfl
  have hle1 : #(Σ n : ℕ, L.BoundedFormula Empty (n + 1)) ≤
      #(Σ n : ℕ, L.BoundedFormula Empty n) := Cardinal.mk_le_of_injective hinj
  have hle2 : #(Σ n : ℕ, L.BoundedFormula Empty n) ≤ max ℵ₀ L.card := by
    simpa using (BoundedFormula.card_le (L := L) (α := Empty))
  refine (Cardinal.lift_le.2 (hle1.trans hle2)).trans_lt ?_
  rw [Cardinal.lift_max, Cardinal.lift_aleph0, max_lt_iff]
  refine ⟨?_, hL⟩
  simpa using Cardinal.lift_lt.{v, max uL vL}.2 hι

/-- **Reflection theorem for continuous chains of first-order substructures.**
Let `S : ι → L.Substructure M` be a monotone, continuous chain of substructures covering `M`,
indexed by a well-order `ι` of uncountable cofinality, with language size and every level size
strictly below `Order.cof ι`. Then the indices `β` at which `S β` is an elementary substructure
of `M` form a closed unbounded (`IsClub`) subset of `ι`. -/
theorem isClub_setOf_isElementary {ι : Type v} [LinearOrder ι] [WellFoundedLT ι]
    (S : ι → L.Substructure M) (hmono : Monotone S)
    (hcont : ∀ o : ι, IsSuccLimit o → (S o : Set M) = ⋃ a < o, (S a : Set M))
    (hcov : ⋃ a : ι, (S a : Set M) = Set.univ)
    (hι : ℵ₀ < Order.cof ι)
    (hL : Cardinal.lift.{v} L.card < Cardinal.lift.{max uL vL} (Order.cof ι))
    (hcard : ∀ a : ι, Cardinal.lift.{v} #(S a) < Cardinal.lift.{w} (Order.cof ι)) :
    IsClub {β : ι | (S β).IsElementary} := by
  have heq : {β : ι | (S β).IsElementary} =
      ⋂ p : Σ n : ℕ, L.BoundedFormula Empty (n + 1), tvClosed S p.fst p.snd := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Sigma.forall, isElementary_iff_forall_exists]
    rfl
  rw [heq]
  refine IsClub.iInter (ne_of_gt hι) (card_sigma_boundedFormula_succ_lt hι hL) fun p ↦ ?_
  exact ⟨dirSupClosed_tvClosed S hmono hcont p.fst p.snd,
    isCofinal_tvClosed S hmono hcont hcov hι hcard p.fst p.snd⟩

/-- Specialization of `isClub_setOf_isElementary` to a language with countably many symbols. -/
theorem isClub_setOf_isElementary_of_countable {ι : Type v} [LinearOrder ι] [WellFoundedLT ι]
    [Countable L.Symbols] (S : ι → L.Substructure M) (hmono : Monotone S)
    (hcont : ∀ o : ι, IsSuccLimit o → (S o : Set M) = ⋃ a < o, (S a : Set M))
    (hcov : ⋃ a : ι, (S a : Set M) = Set.univ)
    (hι : ℵ₀ < Order.cof ι)
    (hcard : ∀ a : ι, Cardinal.lift.{v} #(S a) < Cardinal.lift.{w} (Order.cof ι)) :
    IsClub {β : ι | (S β).IsElementary} := by
  refine isClub_setOf_isElementary S hmono hcont hcov hι ?_ hcard
  have hLc : L.card ≤ ℵ₀ := Cardinal.mk_le_aleph0
  calc
    Cardinal.lift.{v} L.card ≤ Cardinal.lift.{v} ℵ₀ := Cardinal.lift_le.2 hLc
    _ = Cardinal.lift.{max uL vL} ℵ₀ := by simp
    _ < Cardinal.lift.{max uL vL} (Order.cof ι) := Cardinal.lift_lt.2 hι

end ChainReflection

end FirstOrder.Language.Substructure

/-! ### The language of set theory and sets as substructures of a class -/

namespace FirstOrder.Language

/-- The language of set theory has a single symbol: the binary membership relation. -/
def set.symbolsEquivUnit : Language.set.Symbols ≃ Unit where
  toFun _ := ()
  invFun _ := Sum.inr ⟨2, Language.setRel.mem⟩
  left_inv := by rintro (⟨_, f⟩ | ⟨_, ⟨⟩⟩); exacts [Empty.elim f, rfl]
  right_inv _ := rfl

/-- The cardinality of the language of set theory is `1`. -/
@[simp]
theorem card_set : Language.set.card = 1 := by
  simpa [Language.card] using Cardinal.mk_congr set.symbolsEquivUnit

/-- The language of set theory has countably many symbols. -/
instance set.instCountableSymbols : Countable Language.set.Symbols :=
  Function.Injective.countable set.symbolsEquivUnit.injective

end FirstOrder.Language

namespace ZFClass

variable (C : ZFClass.{u})

/-- The members of a set `x` lying in a class `C`, viewed as a substructure of `C` for
`Language.set`. -/
@[expose] def substructureOf (x : ZFSet.{u}) : Language.set.Substructure C where
  carrier := {y : C | (y : ZFSet.{u}) ∈ x}
  fun_mem f := isEmptyElim f

@[simp]
theorem mem_substructureOf_iff (x : ZFSet.{u}) (y : C) :
    y ∈ substructureOf C x ↔ (y : ZFSet.{u}) ∈ x :=
  Iff.rfl

/-- When `(x : Set ZFSet.{u}) ⊆ C`, the substructure `substructureOf C x` is isomorphic to `x`
with its inherited membership structure. -/
@[expose] def substructureOfEquiv {x : ZFSet.{u}} (hx : (x : Set ZFSet.{u}) ⊆ C) :
    substructureOf C x ≃[Language.set] x where
  toFun y := ⟨(y.val : ZFSet.{u}), y.prop⟩
  invFun y := ⟨⟨(y : ZFSet.{u}), hx y.prop⟩, y.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel' := by rintro _ ⟨⟩ _; rfl

@[simp]
theorem coe_substructureOfEquiv_apply {x : ZFSet.{u}} (hx : (x : Set ZFSet.{u}) ⊆ C)
    (y : substructureOf C x) :
    ((substructureOfEquiv C hx y : x) : ZFSet.{u}) = (y.val : ZFSet.{u}) := rfl

@[simp]
theorem coe_substructureOfEquiv_symm_apply {x : ZFSet.{u}} (hx : (x : Set ZFSet.{u}) ⊆ C)
    (y : x) :
    (((substructureOfEquiv C hx).symm y : substructureOf C x).val : ZFSet.{u}) = y := rfl

/-- When `(x : Set ZFSet.{u}) ⊆ C`, the cardinality of `substructureOf C x` equals the lift of
`x.card`. -/
theorem card_substructureOf {x : ZFSet.{u}} (hx : (x : Set ZFSet.{u}) ⊆ C) :
    #(substructureOf C x) = Cardinal.lift.{u + 1, u} x.card := by
  rw [Cardinal.mk_congr (substructureOfEquiv C hx).toEquiv, ZFSet.cardinalMk_coe_sort]

/-- A set `x ⊆ C` is an elementary substructure of `C` if and only if the inclusion of `x` into
`C` is an elementary embedding. -/
theorem isElementary_substructureOf_iff {x : ZFSet.{u}} (hx : (x : Set ZFSet.{u}) ⊆ C) :
    (substructureOf C x).IsElementary ↔
      ∃ f : x ↪ₑ[Language.set] C, ∀ y : x, (f y : ZFSet.{u}) = y := by
  refine ⟨fun hE ↦ ?_, fun ⟨f, hf⟩ n φ y ↦ ?_⟩
  · let E : Language.set.ElementarySubstructure C := ⟨substructureOf C x, hE⟩
    exact ⟨E.subtype.comp (substructureOfEquiv C hx).symm.toElementaryEmbedding, fun _ ↦ rfl⟩
  · let e := substructureOfEquiv C hx
    have hcomp : ((Subtype.val : substructureOf C x → C) ∘ y) = ⇑f ∘ (⇑e ∘ y) :=
      funext fun i ↦ Subtype.ext (hf (e (y i))).symm
    rw [hcomp, f.map_formula, ← StrongHomClass.realize_formula e]

end ZFClass

/-! ### Reflection for unbounded cumulative hierarchies of sets -/

namespace ZFSet

private theorem isSuccLimit_Iio_iff {c : Ordinal.{u}} (a : Set.Iio c) :
    IsSuccLimit a ↔ IsSuccLimit a.val := by
  refine ⟨fun ⟨hmin, hpre⟩ ↦ ⟨fun hmin' ↦ hmin fun b hba ↦ hmin' hba, fun b hba ↦ ?_⟩,
    fun ⟨hmin, hpre⟩ ↦ ⟨fun hmin' ↦ hmin fun b hba ↦ ?_, fun b hba ↦ ?_⟩⟩
  · exact hpre ⟨b, hba.lt.trans a.prop⟩ ⟨hba.lt, fun d hbd hda ↦ hba.right hbd hda⟩
  · exact hmin' (b := ⟨b, lt_of_le_of_lt hba a.prop⟩) hba
  · exact hpre b.val ⟨hba.lt, fun d hbd hda ↦ hba.right (c := ⟨d, hda.trans a.prop⟩) hbd hda⟩

private theorem isClub_setOf_elementary_chain {ι : Type (u + 1)} [LinearOrder ι] [WellFoundedLT ι]
    (W : ι → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : ι, IsSuccLimit o → (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (hι : ℵ₀ < Order.cof ι)
    (hcard : ∀ a : ι, Cardinal.lift.{u + 1, u} (W a).card < Order.cof ι) :
    IsClub {β : ι |
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ a, (W a : Set ZFSet.{u}) : Set ZFSet.{u}),
        ∀ x, (f x : ZFSet.{u}) = x} := by
  let C : ZFClass.{u} := ⋃ a, (W a : Set ZFSet.{u})
  let hsub : ∀ a : ι, (W a : Set ZFSet.{u}) ⊆ C :=
    fun a ↦ Set.subset_iUnion (fun i ↦ (W i : Set ZFSet.{u})) a
  let S : ι → Language.set.Substructure C := fun a ↦ ZFClass.substructureOf C (W a)
  have hS_mono : Monotone S := fun a b hab y hy ↦ hmono hab hy
  have hS_cont : ∀ o : ι, IsSuccLimit o → (S o : Set C) = ⋃ a < o, (S a : Set C) := by
    intro o ho
    ext y
    simp only [SetLike.mem_coe, ZFClass.mem_substructureOf_iff, Set.mem_iUnion, S]
    have hmem : (y : ZFSet.{u}) ∈ (W o : Set ZFSet.{u}) ↔
        (y : ZFSet.{u}) ∈ ⋃ a < o, (W a : Set ZFSet.{u}) := by rw [hcont o ho]
    simpa using hmem
  have hS_cov : ⋃ a : ι, (S a : Set C) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 y.prop
    exact Set.mem_iUnion.2 ⟨a, ha⟩
  have hS_card : ∀ a : ι, Cardinal.lift.{u + 1} #(S a) < Cardinal.lift.{u + 1} (Order.cof ι) := by
    intro a
    rw [ZFClass.card_substructureOf C (hsub a), Cardinal.lift_id, Cardinal.lift_id]
    exact hcard a
  have hclub := Substructure.isClub_setOf_isElementary_of_countable
    S hS_mono hS_cont hS_cov hι hS_card
  convert hclub using 1
  ext β
  exact (ZFClass.isElementary_substructureOf_iff C (hsub β)).symm

/-- **Lévy–Montague reflection theorem for a continuous increasing hierarchy of sets.**
Let `W : Ordinal.{u} → ZFSet.{u}` be monotone and continuous at limit ordinals, with union
`C = ⋃ α, (W α : Set ZFSet.{u})`. Then the ordinals `β` such that the inclusion of `W β` into `C`
is an elementary embedding form a closed unbounded (`IsClub`) class in `Ordinal.{u}`. -/
theorem isClub_setOf_elementary (W : Ordinal.{u} → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : Ordinal.{u}, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u})) :
    IsClub {β : Ordinal.{u} | ∃ f : (W β) ↪ₑ[Language.set] (⋃ a, (W a : Set ZFSet.{u}) : Set _),
      ∀ x, (f x : ZFSet.{u}) = x} :=
  isClub_setOf_elementary_chain W hmono hcont (by rw [Order.cof_ordinal]; simp)
    fun a ↦ by rw [Order.cof_ordinal]; exact Cardinal.lift_lt_univ (W a).card

/-- For any monotone continuous hierarchy `W : Ordinal.{u} → ZFSet.{u}` and any starting ordinal
`α`, there exists a reflection level `β ≥ α` whose inclusion into `⋃ a, W a` is elementary. -/
theorem exists_reflection_level (W : Ordinal.{u} → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : Ordinal.{u}, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (α : Ordinal.{u}) :
    ∃ β ≥ α, ∃ f : (W β) ↪ₑ[Language.set] (⋃ a, (W a : Set ZFSet.{u}) : Set _),
      ∀ x, (f x : ZFSet.{u}) = x := by
  obtain ⟨β, hβ, hαβ⟩ := (isClub_setOf_elementary W hmono hcont).isCofinal α
  exact ⟨β, hαβ, hβ⟩

/-- **Formula reflection for a cumulative hierarchy.** Given a monotone continuous hierarchy
`W : Ordinal.{u} → ZFSet.{u}` and an ordinal `α`, there exists `β ≥ α` reflecting every
first-order formula between `W β` and `⋃ a, (W a : Set ZFSet.{u})`. -/
theorem reflection_cumulativeHierarchy (W : Ordinal.{u} → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : Ordinal.{u}, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (α : Ordinal.{u}) :
    ∃ β ≥ α, ∀ (n : ℕ) (φ : Language.set.Formula (Fin n)) (x : Fin n → W β),
      φ.Realize (fun i ↦ (⟨(x i : ZFSet.{u}), Set.mem_iUnion.2 ⟨β, (x i).prop⟩⟩ :
          (⋃ a, (W a : Set ZFSet.{u}) : Set _))) ↔ φ.Realize x := by
  obtain ⟨β, hαβ, f, hf⟩ := exists_reflection_level W hmono hcont α
  refine ⟨β, hαβ, fun n φ x ↦ ?_⟩
  have hcomp : (fun i ↦ (⟨(x i : ZFSet.{u}), Set.mem_iUnion.2 ⟨β, (x i).prop⟩⟩ :
      (⋃ a, (W a : Set ZFSet.{u}) : Set _))) = ⇑f ∘ x := by
    funext i
    exact Subtype.ext (hf (x i)).symm
  rw [hcomp]
  exact f.map_formula φ x

/-- When a monotone continuous hierarchy `W : Ordinal.{u} → ZFSet.{u}` exhausts the universe of
sets, the levels `β` for which `W β` is an elementary substructure of `ZFSet.{u}` form a closed
unbounded class in `Ordinal.{u}`. -/
theorem isClub_setOf_elementary_univ (W : Ordinal.{u} → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : Ordinal.{u}, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (hcov : ⋃ a, (W a : Set ZFSet.{u}) = Set.univ) :
    IsClub {β : Ordinal.{u} | ∃ f : (W β) ↪ₑ[Language.set] ZFSet.{u}, ∀ x, f x = x} := by
  let e : (⋃ a, (W a : Set ZFSet.{u}) : Set ZFSet.{u}) ≃[Language.set] ZFSet.{u} :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, hcov.symm ▸ Set.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel' := by rintro _ ⟨⟩ _; rfl }
  convert isClub_setOf_elementary W hmono hcont using 1
  ext β
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨e.symm.toElementaryEmbedding.comp f, fun x ↦ hf x⟩,
    fun ⟨f, hf⟩ ↦ ⟨e.toElementaryEmbedding.comp f, fun x ↦ hf x⟩⟩

/-- For any monotone continuous hierarchy covering `Set.univ` and any ordinal `α`, there is a level
`β ≥ α` whose inclusion into `ZFSet.{u}` is an elementary embedding. -/
theorem exists_reflection_level_univ (W : Ordinal.{u} → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : Ordinal.{u}, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (hcov : ⋃ a, (W a : Set ZFSet.{u}) = Set.univ) (α : Ordinal.{u}) :
    ∃ β ≥ α, ∃ f : (W β) ↪ₑ[Language.set] ZFSet.{u}, ∀ x, f x = x := by
  obtain ⟨β, hβ, hαβ⟩ := (isClub_setOf_elementary_univ W hmono hcont hcov).isCofinal α
  exact ⟨β, hαβ, hβ⟩

/-! ### Bounded reflection below a regular uncountable cardinal -/

/-- **Bounded reflection theorem.** For a regular uncountable cardinal `κ` and a monotone
continuous family `W : Set.Iio κ.ord → ZFSet.{u}` of sets of cardinality below `κ`, the levels
`β < κ.ord` whose inclusion into `⋃ a : Set.Iio κ.ord, W a` is elementary form a closed
unbounded subset of `Set.Iio κ.ord`. -/
theorem isClub_setOf_elementary_Iio {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (W : Set.Iio κ.ord → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : Set.Iio κ.ord, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (hcard : ∀ a : Set.Iio κ.ord, (W a).card < κ) :
    IsClub {β : Set.Iio κ.ord |
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ a : Set.Iio κ.ord, (W a : Set ZFSet.{u}) : Set _),
        ∀ x, (f x : ZFSet.{u}) = x} := by
  have hcof : Order.cof (Set.Iio κ.ord) = Cardinal.lift.{u + 1} κ := by
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, hκ.cof_ord]
  refine isClub_setOf_elementary_chain W hmono hcont ?_ ?_
  · rw [hcof, ← Cardinal.lift_aleph0.{u + 1, u}]
    exact Cardinal.lift_lt.2 hκ'
  · intro a
    rw [hcof]
    exact Cardinal.lift_lt.2 (hcard a)

/-- Bounded reflection for a hierarchy `W : Ordinal.{u} → ZFSet.{u}` restricted to ordinals below
`κ.ord` for a regular uncountable cardinal `κ`. -/
theorem isClub_setOf_elementary_Iio_of_ordinal {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκ' : ℵ₀ < κ) (W : Ordinal.{u} → ZFSet.{u}) (hmono : MonotoneOn W (Set.Iio κ.ord))
    (hcont : ∀ o < κ.ord, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (hcard : ∀ a < κ.ord, (W a).card < κ) :
    IsClub {β : Set.Iio κ.ord |
      ∃ f : (W β.val) ↪ₑ[Language.set] (⋃ a < κ.ord, (W a : Set ZFSet.{u}) : Set _),
        ∀ x, (f x : ZFSet.{u}) = x} := by
  let W' : Set.Iio κ.ord → ZFSet.{u} := fun a ↦ W a.val
  have hmono' : Monotone W' := fun a b hab ↦ hmono a.prop b.prop hab
  have hcont' : ∀ o : Set.Iio κ.ord, IsSuccLimit o →
      (W' o : Set ZFSet.{u}) = ⋃ a < o, (W' a : Set ZFSet.{u}) := by
    intro o ho
    rw [show W' o = W o.val from rfl, hcont o.val o.prop ((isSuccLimit_Iio_iff o).1 ho)]
    ext x
    simp only [Set.mem_iUnion, W', Subtype.exists, Set.mem_Iio]
    exact ⟨fun ⟨a, hao, hxa⟩ ↦ ⟨a, hao.trans o.prop, hao, hxa⟩,
      fun ⟨a, _, hao, hxa⟩ ↦ ⟨a, hao, hxa⟩⟩
  have hclub := isClub_setOf_elementary_Iio hκ hκ' W' hmono' hcont' (fun a ↦ hcard a.val a.prop)
  have hu : (⋃ a : Set.Iio κ.ord, (W' a : Set ZFSet.{u})) = ⋃ a < κ.ord, (W a : Set ZFSet.{u}) := by
    ext x
    simp [W']
  rw [← hu]
  exact hclub

/-- For a regular uncountable cardinal `κ` and a monotone continuous family below `κ.ord` of sets
of cardinality below `κ`, every `α < κ.ord` lies below an elementary level `β < κ.ord`. -/
theorem exists_reflection_level_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (W : Ordinal.{u} → ZFSet.{u}) (hmono : MonotoneOn W (Set.Iio κ.ord))
    (hcont : ∀ o < κ.ord, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (hcard : ∀ a < κ.ord, (W a).card < κ) {α : Ordinal.{u}} (hα : α < κ.ord) :
    ∃ β, α ≤ β ∧ β < κ.ord ∧
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ a < κ.ord, (W a : Set ZFSet.{u}) : Set _),
        ∀ x, (f x : ZFSet.{u}) = x := by
  obtain ⟨⟨β, hβκ⟩, hβ, hαβ⟩ :=
    (isClub_setOf_elementary_Iio_of_ordinal hκ hκ' W hmono hcont hcard).isCofinal ⟨α, hα⟩
  exact ⟨β, hαβ, hβκ, hβ⟩

/-! ### Checks and sharpness examples -/

section Checks

private def existsSelfEqSentence : Language.set.Sentence :=
  ∃' (&0 =' &0)

private theorem realize_existsSelfEqSentence {M : Type*} [Language.set.Structure M] :
    M ⊨ existsSelfEqSentence ↔ Nonempty M := by
  simp [existsSelfEqSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]

private def existsMemMaxSentence : Language.set.Sentence :=
  ∃' ∀' ∼(Language.mem.boundedFormula₂ &0 &1)

private theorem realize_existsMemMaxSentence {M : Type*} [Language.set.Structure M] :
    M ⊨ existsMemMaxSentence ↔ ∃ x : M, ∀ y : M, ¬ Structure.RelMap Language.mem ![x, y] := by
  simp [existsMemMaxSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_rel₂,
    Fin.snoc]

private def existsSupersetAllSentence : Language.set.Sentence :=
  ∃' ∀' ∀' (Language.mem.boundedFormula₂ &2 &1 ⟹ Language.mem.boundedFormula₂ &2 &0)

private theorem realize_existsSupersetAllSentence {M : Type*} [Language.set.Structure M] :
    M ⊨ existsSupersetAllSentence ↔
      ∃ x : M, ∀ y z : M,
        Structure.RelMap Language.mem ![z, y] → Structure.RelMap Language.mem ![z, x] := by
  simp [existsSupersetAllSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂,
    Fin.snoc]

private theorem toZFSet_continuous (o : Ordinal.{u}) (ho : IsSuccLimit o) :
    (o.toZFSet : Set ZFSet.{u}) = ⋃ a < o, (a.toZFSet : Set ZFSet.{u}) := by
  ext x
  simp only [SetLike.mem_coe, Ordinal.mem_toZFSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨a, hao, hax⟩ ↦ ⟨a + 1, ho.add_one_lt hao, a, lt_add_of_pos_right a zero_lt_one, hax⟩,
    fun ⟨b, hbo, a, hab, hax⟩ ↦ ⟨a, hab.trans hbo, hax⟩⟩

private theorem exists_mem_iUnion_toZFSet {x : ZFSet.{u}}
    (hx : x ∈ ⋃ a : Ordinal.{u}, (a.toZFSet : Set ZFSet.{u})) :
    ∃ y ∈ ⋃ a : Ordinal.{u}, (a.toZFSet : Set ZFSet.{u}), x ∈ y := by
  obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hx
  obtain ⟨δ, -, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hγ
  refine ⟨(δ + 1).toZFSet, Set.mem_iUnion.2 ⟨δ + 1 + 1,
    Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_of_pos_right (δ + 1) zero_lt_one)⟩,
    Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_of_pos_right δ zero_lt_one)⟩

private theorem not_elementary_toZFSet_add_one (α : Ordinal.{u})
    {C : ZFClass.{u}} (hC : ∀ x ∈ C, ∃ y ∈ C, x ∈ y)
    (f : (α + 1).toZFSet ↪ₑ[Language.set] C) : False := by
  have h1 : (α + 1).toZFSet ⊨ existsMemMaxSentence := by
    rw [realize_existsMemMaxSentence]
    refine ⟨⟨α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_of_pos_right α zero_lt_one)⟩,
      fun y hy ↦ ?_⟩
    obtain ⟨β, hβ, hy_eq⟩ := Ordinal.mem_toZFSet_iff.1 y.prop
    have hmem : α.toZFSet ∈ (y : ZFSet.{u}) := hy
    rw [← hy_eq, Ordinal.toZFSet_mem_toZFSet_iff] at hmem
    exact (lt_add_one_iff.1 hβ).not_gt hmem
  have h2 : C ⊨ existsMemMaxSentence := (f.map_sentence existsMemMaxSentence).1 h1
  rw [realize_existsMemMaxSentence] at h2
  obtain ⟨x, hx⟩ := h2
  obtain ⟨y, hyC, hxy⟩ := hC x.val x.prop
  exact hx ⟨y, hyC⟩ (by simpa using hxy)

private theorem not_elementary_of_isEmpty {M N : Type*} [Language.set.Structure M]
    [Language.set.Structure N] (hM : IsEmpty M) (hN : Nonempty N)
    (f : M ↪ₑ[Language.set] N) : False := by
  have h0 := (f.map_sentence existsSelfEqSentence).2 (realize_existsSelfEqSentence.2 hN)
  obtain ⟨x⟩ := realize_existsSelfEqSentence.1 h0
  exact hM.false x

/-- For `W α = α.toZFSet`, whose union is the class of all ordinals, `0` is not an elementary
level and no successor ordinal `α + 1` is an elementary level. -/
example :
    let W : Ordinal.{u} → ZFSet.{u} := Ordinal.toZFSet
    let E := {β : Ordinal.{u} |
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ a, (W a : Set ZFSet.{u}) : Set _),
        ∀ x, (f x : ZFSet.{u}) = x}
    IsClub E ∧ (0 : Ordinal.{u}) ∉ E ∧ ∀ α : Ordinal.{u}, α + 1 ∉ E := by
  intro W E
  refine ⟨isClub_setOf_elementary W Ordinal.toZFSet_monotone toZFSet_continuous, ?_,
    fun α ⟨f, _⟩ ↦ not_elementary_toZFSet_add_one α (fun _ ↦ exists_mem_iUnion_toZFSet) f⟩
  rintro ⟨f, _⟩
  exact not_elementary_of_isEmpty ⟨fun x ↦ notMem_empty x.val (by simpa [W] using x.prop)⟩
    ⟨⟨(0 : Ordinal.{u}).toZFSet, Set.mem_iUnion.2 ⟨1, by simp [W]⟩⟩⟩ f

/-- Sharpness of continuity `hcont`: for the discontinuous monotone family `W α = V_ (α + 1)`
covering `Set.univ`, every `V_ (β + 1)` satisfies `∃ x, ∀ y z, z ∈ y → z ∈ x` (witnessed by
`V_ β`) while `ZFSet` does not, so the set of elementary levels is empty and not `IsClub`. -/
example :
    let W : Ordinal.{u} → ZFSet.{u} := fun α ↦ V_ (α + 1)
    let E := {β : Ordinal.{u} |
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ a, (W a : Set ZFSet.{u}) : Set _),
        ∀ x, (f x : ZFSet.{u}) = x}
    Monotone W ∧ (⋃ a, (W a : Set ZFSet.{u})) = Set.univ ∧ E = ∅ ∧ ¬ IsClub E := by
  intro W E
  have hmono : Monotone W := fun _ _ hab ↦ vonNeumann_subset_of_le (add_le_add hab le_rfl)
  have hcov : (⋃ a, (W a : Set ZFSet.{u})) = Set.univ := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.2 ⟨rank x, mem_vonNeumann.2 (lt_add_of_pos_right (rank x) zero_lt_one)⟩
  have hempty : E = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun β ⟨f, _⟩ ↦ ?_
    have hV : (V_ (β + 1)) ⊨ existsSupersetAllSentence := by
      rw [realize_existsSupersetAllSentence]
      refine ⟨⟨V_ β, vonNeumann_mem_of_lt (lt_add_of_pos_right β zero_lt_one)⟩, fun y z hzy ↦ ?_⟩
      have hy : (y : ZFSet.{u}) ∈ powerset (V_ β) := by rw [← vonNeumann_add_one]; exact y.prop
      exact mem_powerset.1 hy hzy
    obtain ⟨⟨x, hxW⟩, hx⟩ :=
      realize_existsSupersetAllSentence.1 ((f.map_sentence existsSupersetAllSentence).1 hV)
    exact mem_irrefl x (hx ⟨{x}, by rw [hcov]; exact Set.mem_univ _⟩ ⟨x, hxW⟩ (mem_singleton.2 rfl))
  exact ⟨hmono, hcov, hempty, by simp [hempty, isClub_empty_iff]⟩

/-- Sharpness of uncountability `ℵ₀ < κ` in bounded reflection: for `κ = ℵ₀`,
`W ⟨α, _⟩ = α.toZFSet` is monotone, vacuously continuous, and has `(W a).card < ℵ₀`, yet no
`β < ω` is elementary in `⋃ a < ω, W a`. -/
example :
    let W : Set.Iio (ℵ₀ : Cardinal.{u}).ord → ZFSet.{u} := fun a ↦ a.val.toZFSet
    let E := {β : Set.Iio (ℵ₀ : Cardinal.{u}).ord |
      ∃ f : (W β) ↪ₑ[Language.set]
          (⋃ a : Set.Iio (ℵ₀ : Cardinal.{u}).ord, (W a : Set ZFSet.{u}) : Set _),
        ∀ x, (f x : ZFSet.{u}) = x}
    Monotone W ∧ (∀ a, (W a).card < ℵ₀) ∧ E = ∅ ∧ ¬ IsClub E := by
  intro W E
  have hmono : Monotone W := fun _ _ hab ↦ Ordinal.toZFSet_monotone hab
  have hcard : ∀ a : Set.Iio (ℵ₀ : Cardinal.{u}).ord, (W a).card < ℵ₀ := fun a ↦ by
    simpa [W, Ordinal.card_toZFSet] using Cardinal.lt_ord.1 a.prop
  have hempty : E = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ⟨β, hβ⟩ ⟨f, _⟩ ↦ ?_
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (Cardinal.ord_aleph0 ▸ hβ)
    cases n with
    | zero =>
      have h1 : (1 : Ordinal.{u}) < (ℵ₀ : Cardinal.{u}).ord := by simp [Cardinal.ord_aleph0]
      exact not_elementary_of_isEmpty ⟨fun x ↦ notMem_empty x.val (by simpa [W] using x.prop)⟩
        ⟨⟨(0 : Ordinal.{u}).toZFSet, Set.mem_iUnion.2 ⟨⟨1, h1⟩, by simp [W]⟩⟩⟩ f
    | succ k =>
      refine not_elementary_toZFSet_add_one (k : Ordinal.{u}) (fun x hx ↦ ?_) f
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
      obtain ⟨γ, hγa, rfl⟩ := Ordinal.mem_toZFSet_iff.1 ha
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (hγa.trans (Cardinal.ord_aleph0 ▸ a.prop))
      have hm2 : ((m + 2 : ℕ) : Ordinal.{u}) < (ℵ₀ : Cardinal.{u}).ord := by
        rw [Cardinal.ord_aleph0]; exact natCast_lt_omega0 (m + 2)
      refine ⟨((m + 1 : ℕ) : Ordinal.{u}).toZFSet, Set.mem_iUnion.2
        ⟨⟨((m + 2 : ℕ) : Ordinal.{u}), hm2⟩,
          Ordinal.toZFSet_mem_toZFSet_iff.2 (Nat.cast_lt.2 (Nat.lt_succ_self (m + 1)))⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.2 (Nat.cast_lt.2 (Nat.lt_succ_self m))⟩
  have : Nonempty (Set.Iio (ℵ₀ : Cardinal.{u}).ord) := ⟨⟨0, Cardinal.isRegular_aleph0.ord_pos⟩⟩
  exact ⟨hmono, hcard, hempty, by rw [hempty, isClub_empty_iff]; exact not_isEmpty_of_nonempty _⟩

/-- Helper family for sharpness of `(W a).card < κ` at `κ = ℵ₁`. -/
private noncomputable def omegaOnePairFamily (a : Set.Iio (ℵ₁ : Cardinal.{u}).ord) : ZFSet.{u} :=
  let o₁ : Ordinal.{u} := (ℵ₁ : Cardinal.{u}).ord
  insert o₁.toZFSet
    (o₁.toZFSet ∪ ZFSet.range fun γ : Set.Iio a.val ↦ ({γ.val.toZFSet, o₁.toZFSet} : ZFSet.{u}))

private theorem omegaOnePairFamily_mono : Monotone (omegaOnePairFamily.{u}) := by
  intro a b hab x hx
  simp only [omegaOnePairFamily, mem_insert_iff, mem_union, mem_range] at hx ⊢
  rcases hx with rfl | hx | ⟨⟨γ, hγ⟩, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr ⟨⟨γ, Set.mem_Iio.2 ((Set.mem_Iio.1 hγ).trans_le hab)⟩, rfl⟩)

private theorem omegaOnePairFamily_cont (o : Set.Iio (ℵ₁ : Cardinal.{u}).ord) (ho : IsSuccLimit o) :
    (omegaOnePairFamily o : Set ZFSet.{u}) = ⋃ a < o, (omegaOnePairFamily a : Set ZFSet.{u}) := by
  have ho' : IsSuccLimit o.val := (isSuccLimit_Iio_iff o).1 ho
  ext x
  simp only [SetLike.mem_coe, Set.mem_iUnion, omegaOnePairFamily, mem_insert_iff, mem_union,
    mem_range]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hx | ⟨⟨γ, hγo⟩, rfl⟩)
    · exact ⟨⟨0, ho'.pos.trans o.prop⟩, ho'.pos, Or.inl rfl⟩
    · exact ⟨⟨0, ho'.pos.trans o.prop⟩, ho'.pos, Or.inr (Or.inl hx)⟩
    · exact ⟨⟨γ + 1, (ho'.add_one_lt hγo).trans o.prop⟩, ho'.add_one_lt hγo,
        Or.inr (Or.inr ⟨⟨γ, Set.mem_Iio.2 (lt_add_of_pos_right γ zero_lt_one)⟩, rfl⟩)⟩
  · rintro ⟨a, hao, rfl | hx | ⟨⟨γ, hγa⟩, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨⟨γ, Set.mem_Iio.2 ((Set.mem_Iio.1 hγa).trans hao)⟩, rfl⟩)

private theorem not_elementary_omegaOnePairFamily (β : Set.Iio (ℵ₁ : Cardinal.{u}).ord)
    (f : (omegaOnePairFamily β) ↪ₑ[Language.set]
      (⋃ a : Set.Iio (ℵ₁ : Cardinal.{u}).ord, (omegaOnePairFamily a : Set ZFSet.{u}) : Set _))
    (hf : ∀ x, (f x : ZFSet.{u}) = x) : False := by
  let o₁ : Ordinal.{u} := (ℵ₁ : Cardinal.{u}).ord
  let ψ : Language.set.Formula (Fin 2) :=
    ∃' (Language.mem.boundedFormula₂ (Term.var (Sum.inl 0)) &0 ⊓
      Language.mem.boundedFormula₂ (Term.var (Sum.inl 1)) &0)
  have hβW : β.val.toZFSet ∈ omegaOnePairFamily β :=
    mem_insert_iff.2 (Or.inr (mem_union.2 (Or.inl (Ordinal.toZFSet_mem_toZFSet_iff.2 β.prop))))
  let v : Fin 2 → omegaOnePairFamily β :=
    ![⟨β.val.toZFSet, hβW⟩, ⟨o₁.toZFSet, mem_insert_iff.2 (Or.inl rfl)⟩]
  have hβsucc : β.val + 1 < o₁ :=
    (Cardinal.isSuccLimit_ord Cardinal.isRegular_aleph_one.aleph0_le).add_one_lt β.prop
  have hpairC : ({β.val.toZFSet, o₁.toZFSet} : ZFSet.{u}) ∈
      ⋃ a : Set.Iio o₁, (omegaOnePairFamily a : Set ZFSet.{u}) :=
    Set.mem_iUnion.2 ⟨⟨β.val + 1, hβsucc⟩, mem_insert_iff.2 (Or.inr (mem_union.2 (Or.inr
      (mem_range.2 ⟨⟨β.val, Set.mem_Iio.2 (lt_add_of_pos_right β.val zero_lt_one)⟩, rfl⟩))))⟩
  have hC_sat : ψ.Realize (⇑f ∘ v) := by
    simp only [ψ, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, ZFClass.relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one, hf]
    exact ⟨⟨{β.val.toZFSet, o₁.toZFSet}, hpairC⟩, mem_pair.2 (Or.inl rfl), mem_pair.2 (Or.inr rfl)⟩
  have hW_sat : ψ.Realize v := (f.map_formula ψ v).1 hC_sat
  simp only [ψ, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl, relMap_mem_coe,
    Matrix.cons_val_zero, Matrix.cons_val_one, v] at hW_sat
  obtain ⟨⟨y, hyW⟩, hβy, hωy⟩ := hW_sat
  simp only [omegaOnePairFamily, mem_insert_iff, mem_union, mem_range] at hyW
  rcases hyW with rfl | hy | ⟨⟨γ, hγβ⟩, rfl⟩
  · exact mem_irrefl _ hωy
  · obtain ⟨δ, hδω, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
    exact hδω.not_gt (Ordinal.toZFSet_mem_toZFSet_iff.1 hωy)
  · rcases mem_pair.1 hβy with heq | heq
    · exact (Set.mem_Iio.1 hγβ).ne' (Ordinal.toZFSet_injective heq)
    · exact β.prop.ne (Ordinal.toZFSet_injective heq)

/-- Sharpness of `(W a).card < κ` in bounded reflection: for `κ = ℵ₁`, `omegaOnePairFamily` is
monotone and continuous on `Set.Iio ℵ₁.ord`, yet no level has an inclusion elementary embedding
into the union, so the set of elementary levels is empty and not `IsClub`. -/
example :
    let E := {β : Set.Iio (ℵ₁ : Cardinal.{u}).ord |
      ∃ f : (omegaOnePairFamily β) ↪ₑ[Language.set]
          (⋃ a : Set.Iio (ℵ₁ : Cardinal.{u}).ord, (omegaOnePairFamily a : Set ZFSet.{u}) : Set _),
        ∀ x, (f x : ZFSet.{u}) = x}
    Monotone (omegaOnePairFamily.{u}) ∧
      (∀ o, IsSuccLimit o →
        (omegaOnePairFamily o : Set ZFSet.{u}) = ⋃ a < o, (omegaOnePairFamily a : Set ZFSet.{u})) ∧
      E = ∅ ∧ ¬ IsClub E := by
  intro E
  have hempty : E = ∅ := Set.eq_empty_iff_forall_notMem.2 fun β ⟨f, hf⟩ ↦
    not_elementary_omegaOnePairFamily β f hf
  have : Nonempty (Set.Iio (ℵ₁ : Cardinal.{u}).ord) := ⟨⟨0, Cardinal.isRegular_aleph_one.ord_pos⟩⟩
  exact ⟨omegaOnePairFamily_mono, omegaOnePairFamily_cont, hempty,
    by rw [hempty, isClub_empty_iff]; exact not_isEmpty_of_nonempty _⟩

/-- Helper non-monotone continuous family for sharpness of `Monotone W`. -/
private noncomputable def nonMonoFamily (β₀ α : Ordinal.{u}) : ZFSet.{u} :=
  open Classical in
  if α = 0 then (β₀ + 1).toZFSet else if α < ω then β₀.toZFSet else (max (β₀ + 1) α).toZFSet

private theorem iUnion_nonMonoFamily (β₀ : Ordinal.{u}) :
    (⋃ a, (nonMonoFamily β₀ a : Set ZFSet.{u})) =
      ⋃ a : Ordinal.{u}, (a.toZFSet : Set ZFSet.{u}) := by
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, nonMonoFamily]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · split_ifs at ha
    · exact ⟨β₀ + 1, ha⟩
    · exact ⟨β₀, ha⟩
    · exact ⟨max (β₀ + 1) a, ha⟩
  · refine ⟨max ω a, ?_⟩
    have hne : max ω a ≠ 0 := ne_of_gt (omega0_pos.trans_le (le_max_left ω a))
    have hnlt : ¬ max ω a < ω := not_lt_of_ge (le_max_left ω a)
    simp only [hne, hnlt, ↓reduceIte]
    exact Ordinal.toZFSet_monotone ((le_max_right ω a).trans (le_max_right _ _)) ha

private theorem nonMonoFamily_cont {β₀ : Ordinal.{u}} (hωβ₀ : ω ≤ β₀) (o : Ordinal.{u})
    (ho : IsSuccLimit o) :
    (nonMonoFamily β₀ o : Set ZFSet.{u}) = ⋃ a < o, (nonMonoFamily β₀ a : Set ZFSet.{u}) := by
  have hone : o ≠ 0 := ne_of_gt ho.pos
  have honlt : ¬ o < ω := not_lt_of_ge (Ordinal.omega0_le_of_isSuccLimit ho)
  ext x
  simp only [SetLike.mem_coe, Set.mem_iUnion, nonMonoFamily, hone, honlt, ↓reduceIte]
  refine ⟨fun hx ↦ ?_, fun ⟨a, hao, hxa⟩ ↦ ?_⟩
  · rcases le_or_gt o (β₀ + 1) with hoβ | hβo
    · rw [max_eq_left hoβ] at hx; exact ⟨0, ho.pos, by simp only [↓reduceIte]; exact hx⟩
    · rw [max_eq_right hβo.le] at hx
      obtain ⟨a, hao, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
      refine ⟨max ω (a + 1),
        max_lt (lt_of_le_of_lt (hωβ₀.trans (lt_add_of_pos_right β₀ zero_lt_one).le) hβo)
          (ho.add_one_lt hao), ?_⟩
      have hne : max ω (a + 1) ≠ 0 := ne_of_gt (omega0_pos.trans_le (le_max_left _ _))
      have hnlt : ¬ max ω (a + 1) < ω := not_lt_of_ge (le_max_left _ _)
      simp only [hne, hnlt, ↓reduceIte]
      exact Ordinal.toZFSet_mem_toZFSet_iff.2
        ((lt_add_of_pos_right a zero_lt_one).trans_le ((le_max_right _ _).trans (le_max_right _ _)))
  · split_ifs at hxa
    · exact Ordinal.toZFSet_monotone (le_max_left _ _) hxa
    · exact Ordinal.toZFSet_monotone
        ((lt_add_of_pos_right β₀ zero_lt_one).le.trans (le_max_left _ _)) hxa
    · exact Ordinal.toZFSet_monotone (max_le_max_left _ hao.le) hxa

private theorem exists_inclusion_elem_congr {A A' : ZFSet.{u}} {C C' : ZFClass.{u}}
    (hA : A = A') (hC : C = C') (f : A ↪ₑ[Language.set] C) (hf : ∀ x : A, (f x : ZFSet.{u}) = x) :
    ∃ g : A' ↪ₑ[Language.set] C', ∀ x : A', (g x : ZFSet.{u}) = x := by
  subst hA; subst hC; exact ⟨f, hf⟩

/-- Sharpness of monotonicity `hmono`: there exists a continuous family
`W : Ordinal.{u} → ZFSet.{u}` whose elementary levels fail `DirSupClosed` at `ω`, and hence fail
`IsClub`. -/
example :
    ∃ W : Ordinal.{u} → ZFSet.{u},
      (∀ o : Ordinal.{u}, IsSuccLimit o →
        (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u})) ∧
      ¬ IsClub {β : Ordinal.{u} |
        ∃ f : (W β) ↪ₑ[Language.set] (⋃ a, (W a : Set ZFSet.{u}) : Set _),
          ∀ x, (f x : ZFSet.{u}) = x} := by
  obtain ⟨β₀, hωβ₀, f₀, hf₀⟩ :=
    exists_reflection_level Ordinal.toZFSet Ordinal.toZFSet_monotone toZFSet_continuous ω
  refine ⟨nonMonoFamily β₀, nonMonoFamily_cont hωβ₀, fun hclub ↦ ?_⟩
  let t : Set Ordinal.{u} := Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : Ordinal.{u})
  have ht_sub : t ⊆ {β : Ordinal.{u} |
      ∃ f : (nonMonoFamily β₀ β) ↪ₑ[Language.set]
          (⋃ a, (nonMonoFamily β₀ a : Set ZFSet.{u}) : Set _),
        ∀ x, (f x : ZFSet.{u}) = x} := by
    rintro _ ⟨n, rfl⟩
    have hne : ((n + 1 : ℕ) : Ordinal.{u}) ≠ 0 := by simp
    have hlt : ((n + 1 : ℕ) : Ordinal.{u}) < ω := natCast_lt_omega0 (n + 1)
    have hW_eq : β₀.toZFSet = nonMonoFamily β₀ ((n + 1 : ℕ) : Ordinal.{u}) := by
      simp only [nonMonoFamily, hne, hlt, ↓reduceIte]
    exact exists_inclusion_elem_congr hW_eq (iUnion_nonMonoFamily β₀).symm f₀ hf₀
  have ht_lub : IsLUB t ω :=
    ⟨by rintro _ ⟨n, rfl⟩; exact (natCast_lt_omega0 (n + 1)).le, fun b hb ↦
      le_of_forall_lt fun a ha ↦ by
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
        exact lt_of_lt_of_le (Nat.cast_lt.2 (Nat.lt_succ_self n)) (hb ⟨n, rfl⟩)⟩
  obtain ⟨fω, -⟩ := hclub.isLUB_mem ht_sub (Set.range_nonempty _) ht_lub
  have hWω : nonMonoFamily β₀ ω = (β₀ + 1).toZFSet := by
    have hle : ω ≤ β₀ + 1 := hωβ₀.trans (lt_add_of_pos_right β₀ zero_lt_one).le
    simp only [nonMonoFamily, ne_of_gt omega0_pos, lt_irrefl, ↓reduceIte, max_eq_left hle]
  have hC : ∀ x ∈ (⋃ a, (nonMonoFamily β₀ a : Set ZFSet.{u})),
      ∃ y ∈ (⋃ a, (nonMonoFamily β₀ a : Set ZFSet.{u})), x ∈ y := fun x hx ↦ by
    rw [iUnion_nonMonoFamily] at hx ⊢
    exact exists_mem_iUnion_toZFSet hx
  exact not_elementary_toZFSet_add_one β₀ hC (hWω ▸ fω)

end Checks

end ZFSet
