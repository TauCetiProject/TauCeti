/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Degree
public import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori

/-!
# Pro-`p` Iwahori double-coset degrees for uniformizer coweights

Let `K` be a field with valuation subring `A` and uniformizer `ϖ : Kˣ` (`A.valuation ϖ < 1` and
`∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation ϖ`). Then `{x | A.valuation x ≤ v ϖ}`
meets `A` in `IsLocalRing.maximalIdeal A`, so its relative index in `A` is
`q = Nat.card (IsLocalRing.ResidueField A)`. For any downward-closed `P : m → Prop` on a finite
linear order `m`, the minuscule coweight `t i = if P i then ϖ else 1` has pro-`p` Iwahori
double-coset index `q ^ (card {i // P i} * card {i // ¬P i})`; specializing `P` to `(· = ⊥)` gives
`q ^ (card m - 1)` for `Pi.mulSingle ⊥ ϖ`, and the corresponding double-coset operator formulas on
`I₁`-invariants of smooth representations.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), §2.
* Adapted from `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.heckeCoset_mulSingle_zero_eq`, generalized to any valuation subring admitting a uniformizer,
  any finite linear order `m`, any commutative ring `R`, and arbitrary downward-closed predicates.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- The additive subgroup `{x : K | A.valuation x ≤ 1}` contains `A`, so its relative index in `A`
is `1`. -/
theorem relIndex_leAddSubgroup_one :
    (A.valuation.leAddSubgroup 1).relIndex A.toSubring.toAddSubgroup = 1 :=
  AddSubgroup.relIndex_eq_one.mpr fun _ hx ↦ A.valuation_le_one ⟨_, hx⟩

/-- For a uniformizer `ϖ : K` of a valuation subring `A`, the relative index of
`{x | A.valuation x ≤ A.valuation ϖ}` in `A` equals `Nat.card (IsLocalRing.ResidueField A)`. -/
theorem relIndex_leAddSubgroup_eq_card_residueField {ϖ : K} (hϖ_lt : A.valuation ϖ < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation ϖ) :
    (A.valuation.leAddSubgroup (A.valuation ϖ)).relIndex A.toSubring.toAddSubgroup =
      Nat.card (IsLocalRing.ResidueField A) := by
  have hsub :
      (A.valuation.leAddSubgroup (A.valuation ϖ)).addSubgroupOf A.toSubring.toAddSubgroup =
        (IsLocalRing.maximalIdeal A).toAddSubgroup := by
    ext a
    simp only [AddSubgroup.mem_addSubgroupOf, Valuation.mem_leAddSubgroup_iff,
      Submodule.mem_toAddSubgroup, A.valuation_lt_one_iff]
    exact ⟨fun h ↦ h.trans_lt hϖ_lt, hϖ_max a⟩
  rw [AddSubgroup.relIndex, AddSubgroup.index, hsub]
  rfl

section IwahoriIndex

variable {m : Type*} [Fintype m] [LinearOrder m] {ϖ : Kˣ} (hϖ_lt : A.valuation (ϖ : K) < 1)
  (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K))
include hϖ_lt hϖ_max

/-- For a uniformizer `ϖ : Kˣ` of `A` and a downward-closed predicate `P : m → Prop`, the pro-`p`
Iwahori double-coset index of `i ↦ if P i then ϖ else 1` is
`q ^ (card {i // P i} * card {i // ¬P i})`, where `q = Nat.card (IsLocalRing.ResidueField A)`. -/
theorem relIndex_toConjAct_diagGL_ite_smul_map_iwahoriOne (P : m → Prop) [DecidablePred P]
    (hP : ∀ ⦃a b : m⦄, a ≤ b → P b → P a) :
    (ConjAct.toConjAct (diagGL fun i : m ↦ if P i then ϖ else 1) •
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).relIndex
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) =
      Nat.card (IsLocalRing.ResidueField A) ^
        (Fintype.card {i : m // P i} * Fintype.card {i : m // ¬P i}) := by
  have hmono : Monotone fun i : m ↦ A.valuation ((if P i then ϖ else 1 : Kˣ) : K) := by
    intro a b hab
    by_cases ha : P a <;> by_cases hb : P b
    · simp [ha, hb]
    · simp [ha, hb, hϖ_lt.le]
    · exact absurd (hP hab hb) ha
    · simp [ha, hb]
  rw [relIndex_toConjAct_diagGL_smul_map_iwahoriOne A hmono]
  have hfac (p : {p : m × m // p.fst < p.snd}) :
      (A.valuation.leAddSubgroup (A.valuation
        ((((if P p.val.fst then ϖ else 1 : Kˣ) : K) /
          ((if P p.val.snd then ϖ else 1 : Kˣ) : K))))).relIndex A.toSubring.toAddSubgroup =
        if P p.val.fst ∧ ¬P p.val.snd then Nat.card (IsLocalRing.ResidueField A) else 1 := by
    by_cases h1 : P p.val.fst <;> by_cases h2 : P p.val.snd
    · simp [h1, h2, relIndex_leAddSubgroup_one]
    · simp [h1, h2, relIndex_leAddSubgroup_eq_card_residueField A hϖ_lt hϖ_max]
    · exact absurd (hP p.property.le h2) h1
    · simp [h1, h2, relIndex_leAddSubgroup_one]
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  rw [← Fintype.card_prod, ← Finset.card_univ]
  exact Finset.card_bij
    (fun p hp ↦ (⟨p.val.fst, (Finset.mem_filter.mp hp).right.left⟩,
      ⟨p.val.snd, (Finset.mem_filter.mp hp).right.right⟩))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Prod.ext (congrArg (Subtype.val ∘ Prod.fst) h)
      (congrArg (Subtype.val ∘ Prod.snd) h)))
    (fun q _ ↦ ⟨⟨(q.fst.val, q.snd.val),
        lt_of_not_ge fun h ↦ q.snd.property (hP h q.fst.property)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.fst.property, q.snd.property⟩, rfl⟩)

/-- For a uniformizer `ϖ : Kˣ` of `A` and `[OrderBot m]`, the pro-`p` Iwahori double-coset index
of `diagGL (Pi.mulSingle ⊥ ϖ)` is `q ^ (Fintype.card m - 1)`. -/
theorem relIndex_toConjAct_diagGL_mulSingle_bot_smul_map_iwahoriOne [OrderBot m] :
    (ConjAct.toConjAct (diagGL (Pi.mulSingle (⊥ : m) ϖ)) •
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).relIndex
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) =
      Nat.card (IsLocalRing.ResidueField A) ^ (Fintype.card m - 1) := by
  have heq : Pi.mulSingle (⊥ : m) ϖ = fun i : m ↦ if i = ⊥ then ϖ else 1 := by
    ext i
    by_cases hi : i = ⊥ <;> simp [hi, Pi.mulSingle_eq_of_ne]
  rw [heq, relIndex_toConjAct_diagGL_ite_smul_map_iwahoriOne A hϖ_lt hϖ_max (· = ⊥)
    (fun _ _ hab hb ↦ le_bot_iff.mp (hb ▸ hab))]
  simp [Fintype.card_subtype_compl]

end IwahoriIndex

end TauCeti

namespace Representation

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] {m : Type*} [Fintype m] [LinearOrder m]
  (ρ : Representation R (GL m K) V) [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  (hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))))
  {ϖ : Kˣ} (hϖ_lt : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
  (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
    (Valued.v (R := K)).valuationSubring.valuation x ≤
      (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
  {v : V} (hv : v ∈ invariants (ρ.comp
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype))
include hϖ_lt hϖ_max hv

/-- On `I₁`-invariants, the double-coset operator of `t i = if P i then ϖ else 1` (`P`
downward-closed, `ϖ` a uniformizer of `𝒪`) equals `q ^ (card {i // P i} * card {i // ¬P i}) • U_t`.
-/
theorem doubleCosetOperator_diagGL_ite_apply (P : m → Prop) [DecidablePred P]
    (hP : ∀ ⦃a b : m⦄, a ≤ b → P b → P a) :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
        (TauCeti.diagGL fun i : m ↦ if P i then ϖ else 1) v =
      (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) ^
        (Fintype.card {i : m // P i} * Fintype.card {i : m // ¬P i})) •
        ρ.uOperator _ hI (TauCeti.diagGL fun i : m ↦ if P i then ϖ else 1) v := by
  rw [ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator _ hI
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv,
    TauCeti.relIndex_toConjAct_diagGL_ite_smul_map_iwahoriOne _ hϖ_lt hϖ_max P hP]

/-- On `I₁`-invariants (`[OrderBot m]`), the double-coset operator of `diagGL (Pi.mulSingle ⊥ ϖ)`
(`ϖ` a uniformizer of `𝒪`) equals `q ^ (Fintype.card m - 1) • U_{diagGL (Pi.mulSingle ⊥ ϖ)}`. -/
theorem doubleCosetOperator_diagGL_mulSingle_bot_apply [OrderBot m] :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
        (TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ)) v =
      (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) ^
        (Fintype.card m - 1)) •
        ρ.uOperator _ hI (TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ)) v := by
  rw [ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator _ hI
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv,
    TauCeti.relIndex_toConjAct_diagGL_mulSingle_bot_smul_map_iwahoriOne _ hϖ_lt hϖ_max]

end Representation
