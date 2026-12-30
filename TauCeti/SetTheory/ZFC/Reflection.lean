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
import Mathlib.Order.Interval.Set.InitialSeg
import TauCeti.ModelTheory.SetTheory.Rank
import TauCeti.SetTheory.ZFC.VonNeumann

/-!
# The reflection theorem for cumulative hierarchies of sets

For a monotone, continuous sequence `W` of sets indexed by a well-ordered type `ι` whose
cofinality is uncountable and strictly exceeds the cardinality of every `W a`, with union
`C = ⋃ i, (W i : ZFClass)`, the indices `β` at which `W β` embeds elementarily into `C` via
inclusion form a club subset of `ι` (`ZFSet.isClub_setOf_elementary_of_lt_cof`). This specializes
to hierarchies indexed by the ordinals (`ZFSet.isClub_setOf_elementary`) and to bounded
hierarchies below any regular uncountable cardinal `κ` when every `W a` has cardinality below `κ`
(`ZFSet.isClub_setOf_elementary_Iio`).

Applied to the cumulative hierarchy `V_ β`, this shows that the levels `V_ β` elementarily
embedded in the universe form a club class (`ZFSet.isClub_setOf_vonNeumann_elementary`), that
every level `V_ β` modeling ZF—and in particular every level elementarily equivalent to `ZFSet`—has
`β` a limit ordinal above `ω` (`ZFSet.omega0_lt_of_vonNeumann_model_zf`,
`ZFSet.isSuccLimit_of_vonNeumann_model_zf`,
`ZFSet.omega0_lt_of_vonNeumann_elementarilyEquivalent`,
`ZFSet.isSuccLimit_of_vonNeumann_elementarilyEquivalent`), and that for an inaccessible cardinal
`κ`, the levels `V_ β` elementarily embedded in `V_ κ.ord` form a club subset of `Set.Iio κ.ord`
(`ZFSet.isClub_setOf_vonNeumann_elementary_Iio`).

## Main declarations

* `ZFSet.isClub_setOf_elementary_of_lt_cof`: reflection for a monotone continuous hierarchy indexed
  by a well-order of uncountable cofinality exceeding each level's cardinality.
* `ZFSet.isClub_setOf_elementary`: reflection for a monotone continuous hierarchy indexed by
  `Ordinal`.
* `ZFSet.isClub_setOf_elementary_Iio`: bounded reflection below a regular uncountable cardinal `κ`.
* `ZFSet.isClub_setOf_vonNeumann_elementary`: the levels `V_ β` elementary in `ZFSet` form a
  club class.
* `ZFSet.omega0_lt_of_vonNeumann_model_zf`, `ZFSet.isSuccLimit_of_vonNeumann_model_zf`: every
  level `V_ β` modeling ZF has `β` a limit ordinal above `ω`.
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

universe u v

open Cardinal Order Ordinal FirstOrder Language

namespace ZFSet

/-! ### Hierarchies as chains of substructures -/

/-- The members of `W a` viewed as a substructure of the union `⋃ i, (W i : ZFClass)`. -/
private def substructureOfUnion {ι : Type v} (W : ι → ZFSet.{u}) (a : ι) :
    Language.set.Substructure (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u}) :=
  (ZFClass.toSubstructure (W a : Set ZFSet.{u})).comap
    (ZFClass.subtypeEmbedding (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u})).toHom

private theorem mem_substructureOfUnion {ι : Type v} {W : ι → ZFSet.{u}} {a : ι}
    {y : (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u})} :
    y ∈ substructureOfUnion W a ↔ (y : ZFSet.{u}) ∈ W a := by
  simp [substructureOfUnion]

/-- `W a` is isomorphic to the corresponding substructure of `⋃ i, (W i : ZFClass)`. -/
private def equivSubstructureOfUnion {ι : Type v} (W : ι → ZFSet.{u}) (a : ι) :
    (W a) ≃[Language.set] substructureOfUnion W a where
  toEquiv :=
    (Equiv.subtypeSubtypeEquivSubtype fun {x} (hx : x ∈ W a) ↦
      Set.mem_iUnion.2 ⟨a, hx⟩).symm.trans
      (Equiv.subtypeEquivRight fun _ ↦ mem_substructureOfUnion.symm)
  map_rel' := by
    rintro _ ⟨⟩ w
    have hmap := (substructureOfUnion W a).subtype.map_rel Language.mem fun i ↦
      ⟨⟨(w i).val, Set.mem_iUnion.2 ⟨a, (w i).prop⟩⟩, mem_substructureOfUnion.2 (w i).prop⟩
    exact hmap.symm.trans (by rw [ZFClass.relMap_mem, ZFSet.relMap_mem_coe]; rfl)

private theorem isElementary_substructureOfUnion_iff {ι : Type v} (W : ι → ZFSet.{u}) (β : ι) :
    (substructureOfUnion W β).IsElementary ↔
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u}),
        ∀ x, (f x : ZFSet.{u}) = x := by
  let e := equivSubstructureOfUnion W β
  have he : ∀ x, ((e x : (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u})) : ZFSet.{u}) = x :=
    fun _ ↦ rfl
  constructor
  · intro h
    let E : Language.set.ElementarySubstructure (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u}) :=
      ⟨substructureOfUnion W β, h⟩
    exact ⟨E.subtype.comp e.toElementaryEmbedding, he⟩
  · rintro ⟨f, hf⟩ n φ x
    have hcomp : ((↑) : substructureOfUnion W β → _) ∘ x = f ∘ (e.symm ∘ x) := by
      funext i
      have h := he (e.symm (x i))
      rw [e.apply_symm_apply] at h
      exact Subtype.ext (h.trans (hf (e.symm (x i))).symm)
    rw [hcomp, f.map_formula, ← e.symm.toElementaryEmbedding.map_formula]
    rfl

/-! ### Reflection for cumulative hierarchies -/

/-- **Reflection for a cumulative hierarchy indexed by a well-order.** Let `W : ι → ZFSet` be a
monotone, continuous family of sets indexed by a well-ordered type `ι` whose cofinality is
uncountable and strictly exceeds the cardinality of every `W a`, with union
`C = ⋃ i, (W i : ZFClass)`. Then the indices `β` for which the inclusion of `W β` into `C` is an
elementary embedding form a club subset of `ι`. -/
theorem isClub_setOf_elementary_of_lt_cof {ι : Type v} [LinearOrder ι] [WellFoundedLT ι]
    (W : ι → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : ι, IsSuccLimit o → (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u}))
    (hω : ℵ₀ < Order.cof ι)
    (hW : ∀ a : ι, Cardinal.lift.{v} (W a).card < Cardinal.lift.{u} (Order.cof ι)) :
    IsClub {β : ι |
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u}),
        ∀ x, (f x : ZFSet.{u}) = x} := by
  have hsubmono : Monotone (substructureOfUnion W) :=
    fun _ _ h _ hy ↦ mem_substructureOfUnion.2 (hmono h (mem_substructureOfUnion.1 hy))
  have hsubcont : ∀ o : ι, IsSuccLimit o →
      (substructureOfUnion W o : Set (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u})) =
        ⋃ (a : ι) (_ : a < o),
          (substructureOfUnion W a : Set (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u})) := by
    intro o ho
    have hcoe : ∀ a, (substructureOfUnion W a : Set (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u})) =
        Subtype.val ⁻¹' (W a : Set ZFSet.{u}) := fun _ ↦ Set.ext fun _ ↦ mem_substructureOfUnion
    rw [hcoe o, hcont o ho, Set.preimage_iUnion₂]
    simp_rw [← hcoe]
  have hunion : ∀ y : (⋃ i, (W i : Set ZFSet.{u}) : ZFClass.{u}),
      ∃ i : ι, y ∈ substructureOfUnion W i := fun y ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 y.prop
    exact ⟨i, mem_substructureOfUnion.2 hi⟩
  have hL : Cardinal.lift.{v} (max ℵ₀ Language.set.card) <
      Cardinal.lift.{0} (Order.cof ι) := by
    rw [max_eq_left Language.card_set_le_aleph0, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    exact hω
  have hW' : ∀ a : ι, Cardinal.lift.{v} #(substructureOfUnion W a) <
      Cardinal.lift.{u + 1} (Order.cof ι) := by
    intro a
    have hmk : #(substructureOfUnion W a) = Cardinal.lift.{u + 1} (W a).card := by
      rw [← Cardinal.mk_congr (equivSubstructureOfUnion W a).toEquiv, ZFSet.cardinalMk_coe_sort]
    have hlt := Cardinal.lift_lt.{max u v, u + 1}.2 (hW a)
    simpa only [hmk, Cardinal.lift_lift] using hlt
  have hclub := Substructure.isClub_setOf_isElementary hsubmono hsubcont hunion hL hW'
  simpa only [isElementary_substructureOfUnion_iff] using hclub

/-- **The reflection theorem.** Let `W : Ordinal → ZFSet` be a monotone, continuous hierarchy of
sets, with union `C = ⋃ a, (W a : ZFClass)`. Then the ordinals `β` for which the inclusion of `W β`
into `C` is an elementary embedding form a club class. -/
theorem isClub_setOf_elementary (W : Ordinal.{u} → ZFSet.{u}) (hmono : Monotone W)
    (hcont : ∀ o : Ordinal.{u}, IsSuccLimit o →
      (W o : Set ZFSet.{u}) = ⋃ a < o, (W a : Set ZFSet.{u})) :
    IsClub {β : Ordinal.{u} |
      ∃ f : (W β) ↪ₑ[Language.set] (⋃ a, (W a : Set ZFSet.{u}) : ZFClass.{u}),
        ∀ x, (f x : ZFSet.{u}) = x} := by
  refine isClub_setOf_elementary_of_lt_cof W hmono hcont ?_ fun a ↦ ?_
  · rw [Order.cof_ordinal]
    exact Cardinal.aleph0_lt_univ
  · rw [Order.cof_ordinal]
    exact (Cardinal.lift_lt_univ (W a).card).trans_eq (Cardinal.lift_id'.{u, u + 1} _).symm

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
  refine isClub_setOf_elementary_of_lt_cof W hmono (fun o ho ↦ hcont o (ho.subtypeVal (.Iio _)))
    ?_ fun a ↦ ?_
  · rw [hcof]
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_lt.2 hκ'
  · rw [hcof]
    simpa only [Cardinal.lift_lift] using Cardinal.lift_lt.{u, u + 1}.2 (hcard a)

/-! ### Elementary levels of the cumulative hierarchy `V_ α` -/

/-- At a successor-prelimit ordinal `o`, the carrier of `V_ o` is the union of the carriers of
`V_ a` for `a < o`. -/
private theorem coe_vonNeumann_of_isSuccPrelimit {o : Ordinal.{u}} (ho : IsSuccPrelimit o) :
    (V_ o : Set ZFSet.{u}) = ⋃ a < o, (V_ a : Set ZFSet.{u}) := by
  simp only [vonNeumann_of_isSuccPrelimit ho, ZFSet.coe_iUnion, Set.iUnion_coe_set, Set.mem_Iio]

/-- Existence of an underlying-set-preserving elementary embedding transports across an isomorphism
of structures that preserves underlying sets. -/
private theorem exists_elementaryEmbedding_iff_of_equiv {A B C : Type*}
    [Language.set.Structure A] [Language.set.Structure B] [Language.set.Structure C]
    {vA : A → ZFSet.{u}} {vB : B → ZFSet.{u}} {vC : C → ZFSet.{u}}
    (e : B ≃[Language.set] C) (he : ∀ b, vC (e b) = vB b) :
    (∃ f : A ↪ₑ[Language.set] B, ∀ x, vB (f x) = vA x) ↔
      ∃ f : A ↪ₑ[Language.set] C, ∀ x, vC (f x) = vA x := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨e.toElementaryEmbedding.comp f, fun x ↦ (he (f x)).trans (hf x)⟩
  · rintro ⟨f, hf⟩
    refine ⟨e.symm.toElementaryEmbedding.comp f, fun x ↦ ?_⟩
    have h := he (e.symm (f x))
    rw [e.apply_symm_apply] at h
    exact h.symm.trans (hf x)

/-- **Reflection for the cumulative hierarchy `V_ α`.** The ordinals `β` such that the inclusion
of `V_ β` into the universe `ZFSet` is an elementary embedding form a club class. -/
theorem isClub_setOf_vonNeumann_elementary :
    IsClub {β : Ordinal.{u} |
      ∃ f : (V_ β) ↪ₑ[Language.set] ZFSet.{u}, ∀ x, f x = x} := by
  have hclub := isClub_setOf_elementary vonNeumann vonNeumann_strictMono.monotone
    fun _ ho ↦ coe_vonNeumann_of_isSuccPrelimit ho.isSuccPrelimit
  have hset : {β : Ordinal.{u} |
      ∃ f : (V_ β) ↪ₑ[Language.set] (⋃ a, (V_ a : Set ZFSet.{u}) : ZFClass.{u}),
        ∀ x, (f x : ZFSet.{u}) = x} =
      {β : Ordinal.{u} |
        ∃ f : (V_ β) ↪ₑ[Language.set] ZFSet.{u}, ∀ x, f x = x} := by
    ext β
    have hU : (⋃ a, (V_ a : Set ZFSet.{u}) : ZFClass.{u}) = Set.univ := iUnion_vonNeumann
    rw [hU]
    exact exists_elementaryEmbedding_iff_of_equiv
      (vA := Subtype.val) (vB := Subtype.val) (vC := id)
      (Substructure.topEquiv : (Set.univ : ZFClass.{u}) ≃[Language.set] ZFSet.{u})
      (fun _ ↦ rfl)
  rwa [hset] at hclub

/-- If a level `V_ β` is a model of ZF, then `ω < β`. -/
theorem omega0_lt_of_vonNeumann_model_zf {β : Ordinal.{u}} [(V_ β) ⊨ Theory.zf] : ω < β :=
  omega_mem_vonNeumann_iff.1 (isTransitive_vonNeumann β).omega_mem

/-- If a level `V_ β` is a model of ZF, then `β` is a limit ordinal. -/
theorem isSuccLimit_of_vonNeumann_model_zf {β : Ordinal.{u}} [(V_ β) ⊨ Theory.zf] :
    IsSuccLimit β :=
  ⟨not_isMin_iff.2 ⟨0, Ordinal.omega0_pos.trans omega0_lt_of_vonNeumann_model_zf⟩,
    isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 fun _ hx ↦
      (isTransitive_vonNeumann β).singleton_mem hx⟩

/-- If a level `V_ β` is elementarily equivalent to the universe `ZFSet`, then `ω < β`. -/
theorem omega0_lt_of_vonNeumann_elementarilyEquivalent {β : Ordinal.{u}}
    (h : (V_ β) ≅[Language.set] ZFSet.{u}) : ω < β := by
  have : (V_ β) ⊨ Theory.zf := h.symm.theory_model
  exact omega0_lt_of_vonNeumann_model_zf

/-- If a level `V_ β` is elementarily equivalent to the universe `ZFSet`, then `β` is a limit
ordinal. -/
theorem isSuccLimit_of_vonNeumann_elementarilyEquivalent {β : Ordinal.{u}}
    (h : (V_ β) ≅[Language.set] ZFSet.{u}) : IsSuccLimit β := by
  have : (V_ β) ⊨ Theory.zf := h.symm.theory_model
  exact isSuccLimit_of_vonNeumann_model_zf

/-- For an inaccessible cardinal `κ`, the ordinals `β < κ.ord` such that the inclusion of `V_ β`
into `V_ κ.ord` is an elementary embedding form a club subset of `Set.Iio κ.ord`. -/
theorem isClub_setOf_vonNeumann_elementary_Iio {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    IsClub {β : Set.Iio κ.ord |
      ∃ f : (V_ β.val) ↪ₑ[Language.set] (V_ κ.ord), ∀ x, (f x : ZFSet.{u}) = x} := by
  have hlim := Cardinal.isSuccLimit_ord hκ.isRegular.aleph0_le
  have hcont : ∀ o : Set.Iio κ.ord, IsSuccLimit o.val →
      (V_ o.val : Set ZFSet.{u}) = ⋃ a < o, (V_ a.val : Set ZFSet.{u}) := by
    intro o ho
    calc (V_ o.val : Set ZFSet.{u})
        = ⋃ a ∈ Set.Iio (Set.principalSegIio κ.ord o), (V_ a : Set ZFSet.{u}) :=
            coe_vonNeumann_of_isSuccPrelimit ho.isSuccPrelimit
      _ = ⋃ a ∈ (Set.principalSegIio κ.ord) '' Set.Iio o, (V_ a : Set ZFSet.{u}) := by
            rw [(Set.principalSegIio κ.ord).image_Iio]
      _ = ⋃ a < o, (V_ a.val : Set ZFSet.{u}) := Set.biUnion_image
  have hcard : ∀ a : Set.Iio κ.ord, (V_ a.val).card < κ := fun a ↦
    card_lt_of_mem_vonNeumann_ord hκ.isRegular hκ.isStrongLimit
      (vonNeumann_mem_vonNeumann_iff.2 a.prop)
  have hU : (⋃ a : Set.Iio κ.ord, (V_ a.val : Set ZFSet.{u})) = (V_ κ.ord : Set ZFSet.{u}) := by
    rw [vonNeumann_of_isSuccPrelimit hlim.isSuccPrelimit, ZFSet.coe_iUnion]
  have hclub := isClub_setOf_elementary_Iio hκ.isRegular hκ.aleph0_lt
    (fun a : Set.Iio κ.ord ↦ V_ a.val) (fun _ _ h ↦ vonNeumann_strictMono.monotone h) hcont hcard
  have hset : {β : Set.Iio κ.ord |
      ∃ f : (V_ β.val) ↪ₑ[Language.set]
        (⋃ a : Set.Iio κ.ord, (V_ a.val : Set ZFSet.{u}) : ZFClass.{u}),
        ∀ x, (f x : ZFSet.{u}) = x} =
      {β : Set.Iio κ.ord |
        ∃ f : (V_ β.val) ↪ₑ[Language.set] (V_ κ.ord), ∀ x, (f x : ZFSet.{u}) = x} := by
    ext β
    rw [hU]
    exact exists_elementaryEmbedding_iff_of_equiv
      (coeClassEquiv (V_ κ.ord)).symm (coe_coeClassEquiv_symm_apply (V_ κ.ord))
  rwa [hset] at hclub

end ZFSet
