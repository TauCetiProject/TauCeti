/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.VonNeumann
public import TauCeti.ModelTheory.SetTheory.Class
public import TauCeti.ModelTheory.Substructures.Reflection
import TauCeti.ModelTheory.SetTheory.Class.Axioms
import TauCeti.SetTheory.ZFC.VonNeumann

/-!
# The reflection theorem for cumulative hierarchies of sets

For a monotone, continuous sequence `W` of sets indexed by the ordinals, with union
`C = ⋃ α, (W α : ZFClass)`, the ordinals `β` at which `W β` embeds elementarily into `C` via
inclusion form a club class (`ZFSet.isClub_setOf_elementary`). The bounded form holds below any
regular uncountable cardinal `κ` when every `W α` has cardinality below `κ`
(`ZFSet.isClub_setOf_elementary_Iio`).

Applied to the cumulative hierarchy `V_ β`, this shows that the levels `V_ β` elementarily
embedded in the universe form a club class (`ZFSet.isClub_setOf_vonNeumann_elementary`), that
every such `β` is a limit ordinal above `ω`
(`ZFSet.omega0_lt_of_vonNeumann_elementarilyEquivalent`,
`ZFSet.isSuccLimit_of_vonNeumann_elementarilyEquivalent`), and that for an inaccessible cardinal
`κ`, the levels `V_ β` elementarily embedded in `V_ κ.ord` form a club subset of `Set.Iio κ.ord`
(`ZFSet.isClub_setOf_vonNeumann_elementary_Iio`).

## Main declarations

* `ZFSet.isClub_setOf_elementary`: reflection for a monotone continuous hierarchy indexed by
  `Ordinal`.
* `ZFSet.isClub_setOf_elementary_Iio`: bounded reflection below a regular uncountable cardinal `κ`.
* `ZFSet.isClub_setOf_vonNeumann_elementary`: the levels `V_ β` elementary in `ZFSet` form a
  club class.
* `ZFSet.omega0_lt_of_vonNeumann_elementarilyEquivalent`,
  `ZFSet.isSuccLimit_of_vonNeumann_elementarilyEquivalent`: every level `V_ β` elementarily
  equivalent to `ZFSet` has `β` a limit ordinal above `ω`.
* `ZFSet.isClub_setOf_vonNeumann_elementary_Iio`: for inaccessible `κ`, the levels `V_ β`
  elementary in `V_ κ.ord` form a club subset of `Set.Iio κ.ord`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12
  (Theorem 12.14, the reflection theorem, and its application to `V_α`).
-/

public section

universe u

open Cardinal Order Ordinal FirstOrder Language

namespace ZFSet

/-! ### Hierarchies as chains of substructures -/

/-- The members of `W a` viewed as a substructure of the union `⋃ i, (W i : ZFClass)`. -/
private def substructureOfUnion {ι : Type*} (W : ι → ZFSet.{u}) (a : ι) :
    Language.set.Substructure (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u}) where
  carrier := {y | (y : ZFSet.{u}) ∈ W a}
  fun_mem f := isEmptyElim f

private theorem mem_substructureOfUnion {ι : Type*} {W : ι → ZFSet.{u}} {a : ι}
    {y : (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u})} :
    y ∈ substructureOfUnion W a ↔ (y : ZFSet.{u}) ∈ W a :=
  Iff.rfl

/-- `W a` is isomorphic to the corresponding substructure of `⋃ i, (W i : ZFClass)`. -/
private def equivSubstructureOfUnion {ι : Type*} (W : ι → ZFSet.{u}) (a : ι) :
    (W a) ≃[Language.set] substructureOfUnion W a where
  toFun x := ⟨⟨x.val, Set.mem_iUnion.2 ⟨a, x.prop⟩⟩, x.prop⟩
  invFun y := ⟨y.val.val, y.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel' := by
    rintro _ ⟨⟩ v
    have hmap := (substructureOfUnion W a).subtype.map_rel Language.mem
      (fun i ↦ ⟨⟨(v i).val, Set.mem_iUnion.2 ⟨a, (v i).prop⟩⟩, (v i).prop⟩)
    exact hmap.symm.trans (by rw [ZFClass.relMap_mem, ZFSet.relMap_mem_coe]; rfl)

private theorem isElementary_substructureOfUnion_iff {ι : Type*} (W : ι → ZFSet.{u}) (β : ι) :
    (substructureOfUnion W β).IsElementary ↔
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u}),
        ∀ x, (f x : ZFSet.{u}) = x := by
  let e := equivSubstructureOfUnion W β
  constructor
  · intro h
    let E : Language.set.ElementarySubstructure (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u}) :=
      ⟨substructureOfUnion W β, h⟩
    exact ⟨E.subtype.comp e.toElementaryEmbedding, fun _ ↦ rfl⟩
  · rintro ⟨f, hf⟩ n φ x
    have hcomp : ((↑) : substructureOfUnion W β → _) ∘ x = f ∘ (e.symm ∘ x) := by
      funext i
      exact Subtype.ext (hf (e.symm (x i))).symm
    rw [hcomp, f.map_formula, ← e.symm.toElementaryEmbedding.map_formula]
    rfl

private theorem card_set_le_aleph0 : Language.set.card ≤ ℵ₀ := by
  have : Countable Language.set.Symbols := by
    unfold Language.Symbols
    have : Countable (Σ n, Language.set.Functions n) := by
      have : IsEmpty (Σ n, Language.set.Functions n) := ⟨fun ⟨_, e⟩ ↦ isEmptyElim e⟩
      infer_instance
    have : Countable (Σ n, Language.set.Relations n) :=
      Function.Injective.countable (f := fun r : Σ n, Language.set.Relations n ↦ r.1)
        fun ⟨_, r₁⟩ ⟨_, r₂⟩ h ↦ by
          subst h
          exact congrArg (Sigma.mk _) (Subsingleton.elim r₁ r₂)
    infer_instance
  exact Cardinal.mk_le_aleph0

private theorem isClub_setOf_elementary_aux {ι : Type (u + 1)} [LinearOrder ι] [WellFoundedLT ι]
    (W : ι → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : ι, IsSuccLimit o → (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (hω : ℵ₀ < Order.cof ι)
    (hW : ∀ a : ι, Cardinal.lift.{u + 1} (W a).card < Order.cof ι) :
    IsClub {β : ι |
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u}),
        ∀ x, (f x : ZFSet.{u}) = x} := by
  have hsubmono : Monotone (substructureOfUnion W) :=
    fun _ _ h _ hy ↦ hmono h hy
  have hsubcont : ∀ o : ι, IsSuccLimit o →
      (substructureOfUnion W o : Set (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u})) =
        ⋃ (a : ι) (_ : a < o),
          (substructureOfUnion W a : Set (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u})) := by
    intro o ho
    ext y
    have h := Set.ext_iff.1 (hcont o ho) y.val
    simp only [SetLike.mem_coe, Set.mem_iUnion₂] at h
    exact h.trans (by simp only [Set.mem_iUnion]; rfl)
  have hunion : ∀ y : (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u}),
      ∃ i : ι, y ∈ substructureOfUnion W i := fun y ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 y.prop
    exact ⟨i, mem_substructureOfUnion.2 hi⟩
  have hL : Cardinal.lift.{u + 1} (max ℵ₀ Language.set.card) <
      Cardinal.lift.{0} (Order.cof ι) := by
    rw [max_eq_left card_set_le_aleph0, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    exact hω
  have hW' : ∀ a : ι, Cardinal.lift.{u + 1} #(substructureOfUnion W a) <
      Cardinal.lift.{u + 1} (Order.cof ι) := by
    intro a
    have hmk : #(substructureOfUnion W a) = Cardinal.lift.{u + 1} (W a).card := by
      rw [← Cardinal.mk_congr (equivSubstructureOfUnion W a).toEquiv, ZFSet.cardinalMk_coe_sort]
    rw [hmk, Cardinal.lift_id, Cardinal.lift_id]
    exact hW a
  have hclub := Substructure.isClub_setOf_isElementary hsubmono hsubcont hunion hL hW'
  simpa only [isElementary_substructureOfUnion_iff] using hclub

/-! ### Reflection for cumulative hierarchies -/

/-- **The reflection theorem.** Let `W : Ordinal → ZFSet` be a monotone, continuous hierarchy of
sets, with union `C = ⋃ a, (W a : ZFClass)`. Then the ordinals `β` for which the inclusion of `W β`
into `C` is an elementary embedding form a club class. -/
theorem isClub_setOf_elementary (W : Ordinal.{u} → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : Ordinal.{u}, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u})) :
    IsClub {β : Ordinal.{u} |
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ a, (W a : Set ZFSet.{u}) : ZFClass.{u}),
        ∀ x, (f x : ZFSet.{u}) = x} := by
  refine isClub_setOf_elementary_aux W hmono hcont ?_ fun a ↦ ?_
  · rw [Order.cof_ordinal]
    exact Cardinal.aleph0_lt_univ
  · rw [Order.cof_ordinal]
    exact Cardinal.lift_lt_univ (W a).card

/-- **Bounded reflection.** Let `κ` be a regular uncountable cardinal and let `W` be a monotone,
continuous family of sets of cardinality below `κ` indexed by `Set.Iio κ.ord`, with union
`C = ⋃ a, (W a : ZFClass)`. Then the ordinals `β < κ.ord` for which the inclusion of `W β` into `C`
is an elementary embedding form a club subset of `Set.Iio κ.ord`. -/
theorem isClub_setOf_elementary_Iio {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (W : Set.Iio κ.ord → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : Set.Iio κ.ord, IsSuccLimit o.val →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (hcard : ∀ a : Set.Iio κ.ord, (W a).card < κ) :
    IsClub {β : Set.Iio κ.ord |
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ a, (W a : Set ZFSet.{u}) : ZFClass.{u}),
        ∀ x, (f x : ZFSet.{u}) = x} := by
  have hcof : Order.cof (Set.Iio κ.ord) = Cardinal.lift.{u + 1} κ := by
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, hκ.cof_ord]
  have hcont' : ∀ o : Set.Iio κ.ord, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}) := by
    intro o ho
    refine hcont o ⟨fun hmin ↦ ho.not_isMin fun x hx ↦ hmin hx, fun b hb ↦ ?_⟩
    exact ho.isSuccPrelimit ⟨b, hb.lt.trans o.prop⟩ ⟨hb.lt, fun c hbc hco ↦ hb.2 hbc hco⟩
  refine isClub_setOf_elementary_aux W hmono hcont' ?_ fun a ↦ ?_
  · rw [hcof]
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_lt.2 hκ'
  · rw [hcof]
    exact Cardinal.lift_lt.2 (hcard a)

/-! ### Elementary levels of the cumulative hierarchy `V_ α` -/

/-- **Reflection for the cumulative hierarchy `V_ α`.** The ordinals `β` such that the inclusion
of `V_ β` into the universe `ZFSet` is an elementary embedding form a club class. -/
theorem isClub_setOf_vonNeumann_elementary :
    IsClub {β : Ordinal.{u} |
      ∃ f : (V_ β) ↪ₑ[Language.set] ZFSet.{u}, ∀ x, f x = x} := by
  have hcont : ∀ o : Ordinal.{u}, IsSuccLimit o →
      (V_ o : Set ZFSet.{u}) = ⋃ a < o, (V_ a : Set ZFSet.{u}) := by
    intro o ho
    ext x
    simp only [SetLike.mem_coe, mem_vonNeumann, Set.mem_iUnion₂]
    exact ⟨fun hx ↦ ⟨x.rank + 1, ho.succ_lt hx, lt_add_one _⟩, fun ⟨_, ha, hx⟩ ↦ hx.trans ha⟩
  let e : (⋃ a, (V_ a : Set ZFSet.{u}) : ZFClass.{u}) ≃[Language.set] ZFSet.{u} :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, iUnion_vonNeumann.symm ▸ Set.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel' := by
        rintro _ ⟨⟩ v
        simp [ZFClass.relMap_mem, ZFSet.relMap_mem] }
  have hclub := isClub_setOf_elementary vonNeumann vonNeumann_strictMono.monotone hcont
  have heq : {β : Ordinal.{u} |
      ∃ f : (V_ β) ↪ₑ[Language.set] ZFSet.{u}, ∀ x, f x = x} =
      {β : Ordinal.{u} |
        ∃ f : (V_ β) ↪ₑ[Language.set] (⋃ a, (V_ a : Set ZFSet.{u}) : ZFClass.{u}),
          ∀ x, (f x : ZFSet.{u}) = x} := by
    ext β
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨e.symm.toElementaryEmbedding.comp f, fun x ↦ hf x⟩
    · rintro ⟨f, hf⟩
      exact ⟨e.toElementaryEmbedding.comp f, fun x ↦ hf x⟩
  rwa [heq]

private theorem vonNeumann_model_zf_of_elementarilyEquivalent {β : Ordinal.{u}}
    (h : (V_ β) ≅[Language.set] ZFSet.{u}) :
    ((V_ β : ZFSet.{u}) : ZFClass.{u}) ⊨ Theory.zf := by
  have : (V_ β) ⊨ Theory.zfc := h.symm.theory_model
  have hzfc : ((V_ β : ZFSet.{u}) : ZFClass.{u}) ⊨ Theory.zfc :=
    (Theory.model_iff Theory.zfc).2 fun φ hφ ↦
      (realize_sentence_coe_iff (V_ β) φ).2 (Theory.realize_sentence_of_mem Theory.zfc hφ)
  exact (Theory.zfc_model_iff.1 hzfc).2

/-- If a level `V_ β` is elementarily equivalent to the universe `ZFSet`, then `ω < β`. -/
theorem omega0_lt_of_vonNeumann_elementarilyEquivalent {β : Ordinal.{u}}
    (h : (V_ β) ≅[Language.set] ZFSet.{u}) : ω < β := by
  obtain ⟨-, -, -, -, -, hinf, -, hsep, -⟩ :=
    Theory.zf_model_iff.1 (vonNeumann_model_zf_of_elementarilyEquivalent h)
  exact omega_mem_vonNeumann_iff.1
    ((ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann β)).omega_mem_of_infinity hsep hinf)

/-- If a level `V_ β` is elementarily equivalent to the universe `ZFSet`, then `β` is a limit
ordinal. -/
theorem isSuccLimit_of_vonNeumann_elementarilyEquivalent {β : Ordinal.{u}}
    (h : (V_ β) ≅[Language.set] ZFSet.{u}) : IsSuccLimit β := by
  have hω := omega0_lt_of_vonNeumann_elementarilyEquivalent h
  obtain ⟨-, -, hpair, -, -, -, -, hsep, -⟩ :=
    Theory.zf_model_iff.1 (vonNeumann_model_zf_of_elementarilyEquivalent h)
  refine ⟨not_isMin_iff.2 ⟨0, Ordinal.omega0_pos.trans hω⟩, ?_⟩
  refine isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 fun x hx ↦ ?_
  have hmem :=
    (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann β)).insert_singleton_mem_of_pairing
      hsep hpair hx hx
  exact SetLike.mem_coe.1 (by simpa only [pair_eq_singleton] using hmem)

/-- For an inaccessible cardinal `κ`, the ordinals `β < κ.ord` such that the inclusion of `V_ β`
into `V_ κ.ord` is an elementary embedding form a club subset of `Set.Iio κ.ord`. -/
theorem isClub_setOf_vonNeumann_elementary_Iio {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    IsClub {β : Set.Iio κ.ord |
      ∃ f : (V_ β.val) ↪ₑ[Language.set] (V_ κ.ord), ∀ x, (f x : ZFSet.{u}) = x} := by
  have hlim := Cardinal.isSuccLimit_ord hκ.isRegular.aleph0_le
  have hcont : ∀ o : Set.Iio κ.ord, IsSuccLimit o.val →
      (V_ o.val : Set ZFSet.{u}) = ⋃ a < o, (V_ a.val : Set ZFSet.{u}) := by
    intro o ho
    ext x
    simp only [SetLike.mem_coe, mem_vonNeumann, Set.mem_iUnion₂]
    exact ⟨fun hx ↦ ⟨⟨x.rank + 1, (ho.succ_lt hx).trans o.prop⟩, ho.succ_lt hx, lt_add_one _⟩,
      fun ⟨_, ha, hx⟩ ↦ hx.trans ha⟩
  have hcard : ∀ a : Set.Iio κ.ord, (V_ a.val).card < κ := fun a ↦
    card_lt_of_mem_vonNeumann_ord hκ.isRegular hκ.isStrongLimit
      (vonNeumann_mem_vonNeumann_iff.2 a.prop)
  have hU : (⋃ a : Set.Iio κ.ord, (V_ a.val : Set ZFSet.{u})) = (V_ κ.ord : Set ZFSet.{u}) := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, mem_vonNeumann]
    exact ⟨fun ⟨a, hx⟩ ↦ hx.trans a.prop,
      fun hx ↦ ⟨⟨x.rank + 1, hlim.succ_lt hx⟩, lt_add_one _⟩⟩
  let e : (⋃ a : Set.Iio κ.ord, (V_ a.val : Set ZFSet.{u}) : ZFClass.{u}) ≃[Language.set]
      (V_ κ.ord) :=
    { toFun := fun y ↦ ⟨y.val, SetLike.mem_coe.1 (hU ▸ y.prop)⟩
      invFun := fun x ↦ ⟨x.val, hU.symm ▸ SetLike.mem_coe.2 x.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel' := by
        rintro _ ⟨⟩ v
        simp [ZFClass.relMap_mem, ZFSet.relMap_mem_coe] }
  have hclub := isClub_setOf_elementary_Iio hκ.isRegular hκ.aleph0_lt
    (fun a : Set.Iio κ.ord ↦ V_ a.val) (fun _ _ h ↦ vonNeumann_strictMono.monotone h) hcont hcard
  have heq : {β : Set.Iio κ.ord |
      ∃ f : (V_ β.val) ↪ₑ[Language.set] (V_ κ.ord), ∀ x, (f x : ZFSet.{u}) = x} =
      {β : Set.Iio κ.ord |
        ∃ f : (V_ β.val) ↪ₑ[Language.set]
          (⋃ a : Set.Iio κ.ord, (V_ a.val : Set ZFSet.{u}) : ZFClass.{u}),
          ∀ x, (f x : ZFSet.{u}) = x} := by
    ext β
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨e.symm.toElementaryEmbedding.comp f, fun x ↦ hf x⟩
    · rintro ⟨f, hf⟩
      exact ⟨e.toElementaryEmbedding.comp f, fun x ↦ hf x⟩
  rwa [heq]

end ZFSet
