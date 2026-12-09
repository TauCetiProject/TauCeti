/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.Valuation.Coarsen
public import TauCeti.RingTheory.Valuation.Composite.ValueGroup
import TauCeti.Order.KrullDimension
import TauCeti.Order.ModularLattice.Basic

/-!
# The height of a valuation subring

The height of a valuation subring `A` of a field `K` is its Krull dimension `ringKrullDim A`. This
file describes it through the coarsenings of `A`, the valuation subrings of `K` containing `A`,
and through the convex subgroups of the value group `Γ_A` (the group of units of
`A.ValueGroup`).

The coarsenings of `A` correspond, reversing order, to the prime ideals of `A`
(`ValuationSubring.primeSpectrumOrderEquiv`, in Mathlib), and they correspond, preserving order,
to the convex subgroups of `Γ_A`: a coarsening `S` goes to the kernel of `Γ_A → Γ_S`, and a convex
subgroup `H` to the valuation subring `A.ofConvexSubgroup H` of the valuation obtained by
collapsing `H` (`Valuation.coarsenByUnits`). The coarsenings form a chain, so the height of `A`
is finite exactly when `A` has finitely many prime ideals, and then the height is their number
minus one, which is also the number of proper convex subgroups of `Γ_A`.

The coarsenings of `A` contained in a coarsening `B` are the composites of `B` with the valuation
subrings of its residue field containing the image of `A`
(`ValuationSubring.comapResidueOrderIso`). Splitting the chain of coarsenings at `B` therefore
gives the additivity of heights `ht A = ht B + ht Ā`, where `Ā` is the image of `A` in the residue
field of `B`. In particular, if `A` has finite height `d`, then for every `i ≤ d` it has exactly
one coarsening `A_i` of height `i`, and the valuation that `A` induces on the residue field of
`A_i` has height `d - i`. These are the coarsening chain and the induced valuations used to argue
by induction on the height.

## Main definitions and results

* `ValuationSubring.ofConvexSubgroup`: the coarsening of `A` along a convex subgroup of `Γ_A`;
  `ValuationSubring.coe_mem_ofConvexSubgroup_iff`: a nonzero element lies in it exactly when it
  lies in `A` or its value lies in the convex subgroup.
* `ValuationSubring.overringOrderIsoConvexSubgroup`: the coarsenings of `A` correspond to the
  convex subgroups of `Γ_A`.
* `ValuationSubring.ringKrullDim_eq_krullDim_convexSubgroup`: the height of `A` is the Krull
  dimension of the lattice of convex subgroups of `Γ_A`.
* `ValuationSubring.ringKrullDim_eq_natCast_iff_natCard_primeSpectrum`,
  `ValuationSubring.ringKrullDim_eq_natCast_iff_natCard_convexSubgroup`: `A` has height `d`
  exactly when it has `d + 1` prime ideals, exactly when `Γ_A` has `d + 1` convex subgroups.
* `ValuationSubring.ringKrullDim_eq_one_iff`: `A` has height one exactly when `Γ_A` is
  nontrivial and `MulArchimedean`.
* `ValuationSubring.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_mapResidue`: the height of `A`
  is the height of a coarsening `B` plus the height of the image of `A` in the residue field of
  `B`.
* `ValuationSubring.existsUnique_le_ringKrullDim_eq`: a valuation subring of height `d` has
  exactly one coarsening of each height `i ≤ d`.
* `ValuationSubring.ringKrullDim_mapResidue_eq`: the image in its residue field has height `d - i`.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), §§2.6.1–2.6.2.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer (2005), §2.3, for the correspondence
  between the coarsenings of a valuation and the convex subgroups of its value group.
-/

public section

open Order TauCeti

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K)

section ConvexSubgroup

variable {A}

/-- Every unit of the value group of `A` is the value of a unit of `K`. -/
private theorem exists_units_mk0_valuation_eq (γ : A.ValueGroupˣ) :
    ∃ x : Kˣ, Units.mk0 (A.valuation x) ((Valuation.ne_zero_iff _).mpr x.ne_zero) = γ := by
  obtain ⟨x, hx⟩ := A.valuation_surjective γ
  have hx0 : x ≠ 0 := (Valuation.ne_zero_iff _).mp (hx ▸ γ.ne_zero)
  exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩

/-- The value of a unit `x` of `K` lies in the kernel of `Γ_A → Γ_S` exactly when `x` is a unit of
the coarsening `S`. -/
theorem units_mk0_valuation_mem_convexKerMapOfLE_iff {S : ValuationSubring K} (h : A ≤ S)
    (x : Kˣ) :
    Units.mk0 (A.valuation x) ((Valuation.ne_zero_iff _).mpr x.ne_zero) ∈
      convexKerMapOfLE A S h ↔ x ∈ S.unitGroup := by
  rw [mem_convexKerMapOfLE, Units.val_mk0, mapOfLE_valuation_apply, mem_unitGroup_iff]

/-- The kernels of `Γ_A → Γ_S` and `Γ_A → Γ_T` are ordered like the coarsenings `S` and `T`. -/
theorem convexKerMapOfLE_le_convexKerMapOfLE_iff {S T : ValuationSubring K} (hS : A ≤ S)
    (hT : A ≤ T) : convexKerMapOfLE A S hS ≤ convexKerMapOfLE A T hT ↔ S ≤ T := by
  rw [← unitGroup_le_unitGroup]
  refine ⟨fun h x hx ↦ ?_, fun h γ hγ ↦ ?_⟩
  · exact (units_mk0_valuation_mem_convexKerMapOfLE_iff hT x).mp
      (h ((units_mk0_valuation_mem_convexKerMapOfLE_iff hS x).mpr hx))
  · obtain ⟨x, rfl⟩ := exists_units_mk0_valuation_eq γ
    exact (units_mk0_valuation_mem_convexKerMapOfLE_iff hT x).mpr
      (h ((units_mk0_valuation_mem_convexKerMapOfLE_iff hS x).mp hγ))

variable (A) in
/-- The coarsening of a valuation subring `A` along a convex subgroup `H` of its value group: the
valuation subring of the valuation `A.valuation.coarsenByUnits H` obtained by collapsing `H`. Its
units are the elements whose value lies in `H` (`ValuationSubring.mem_unitGroup_ofConvexSubgroup`),
and every coarsening of `A` arises this way from exactly one `H`
(`ValuationSubring.overringOrderIsoConvexSubgroup`). -/
noncomputable def ofConvexSubgroup (H : ConvexSubgroup A.ValueGroupˣ) : ValuationSubring K :=
  (A.valuation.coarsenByUnits H).valuationSubring

theorem le_ofConvexSubgroup (H : ConvexSubgroup A.ValueGroupˣ) : A ≤ A.ofConvexSubgroup H :=
  fun x hx ↦ by
    rw [ofConvexSubgroup, Valuation.mem_valuationSubring_iff, Valuation.coarsenByUnits_apply,
      ← map_one (coarsenMapOfValueGroup H)]
    exact coarsenMapOfValueGroup_monotone H ((valuation_le_one_iff A x).mpr hx)

/-- A unit of `K` is a unit of the coarsening `A.ofConvexSubgroup H` exactly when its value lies
in `H`. -/
theorem mem_unitGroup_ofConvexSubgroup (H : ConvexSubgroup A.ValueGroupˣ) (x : Kˣ) :
    x ∈ (A.ofConvexSubgroup H).unitGroup ↔
      Units.mk0 (A.valuation x) ((Valuation.ne_zero_iff _).mpr x.ne_zero) ∈ H := by
  rw [ofConvexSubgroup, Valuation.mem_unitGroup_iff, Valuation.coarsenByUnits_apply,
    ← coarsenMapOfValueGroup_coe_eq_one_iff, Units.val_mk0]

/-- A nonzero element of `K` lies in a coarsening `S` of `A` exactly when it lies in `A` or is a
unit of `S`. -/
theorem coe_mem_iff_of_le {S : ValuationSubring K} (h : A ≤ S) (x : Kˣ) :
    (x : K) ∈ S ↔ (x : K) ∈ A ∨ x ∈ S.unitGroup := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine (A.mem_or_inv_mem x).imp_right fun hinv ↦ ?_
    rw [mem_unitGroup_iff]
    refine le_antisymm ((valuation_le_one_iff S _).mpr hx) ?_
    have := (valuation_le_one_iff S _).mpr (h hinv)
    rwa [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr x.ne_zero))]
      at this
  · rintro (hx | hx)
    · exact h hx
    · exact (valuation_le_one_iff S _).mp ((mem_unitGroup_iff S x).mp hx).le

/-- A nonzero element of `K` lies in the coarsening `A.ofConvexSubgroup H` exactly when it lies in
`A` or its value lies in `H`. -/
theorem coe_mem_ofConvexSubgroup_iff (H : ConvexSubgroup A.ValueGroupˣ) (x : Kˣ) :
    (x : K) ∈ A.ofConvexSubgroup H ↔
      (x : K) ∈ A ∨ Units.mk0 (A.valuation x) ((Valuation.ne_zero_iff _).mpr x.ne_zero) ∈ H := by
  rw [coe_mem_iff_of_le (le_ofConvexSubgroup H), mem_unitGroup_ofConvexSubgroup]

/-- Collapsing the trivial convex subgroup does not coarsen `A`. -/
@[simp]
theorem ofConvexSubgroup_bot : A.ofConvexSubgroup ⊥ = A :=
  eq_iff_unitGroup.mpr <| Subgroup.ext fun x ↦ by
    rw [mem_unitGroup_ofConvexSubgroup, ConvexSubgroup.mem_bot, mem_unitGroup_iff, Units.ext_iff,
      Units.val_mk0, Units.val_one]

/-- Collapsing the whole value group coarsens `A` to the trivial valuation subring. -/
@[simp]
theorem ofConvexSubgroup_top : A.ofConvexSubgroup ⊤ = ⊤ :=
  top_unique fun x _ ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · exact zero_mem _
    · exact (coe_mem_ofConvexSubgroup_iff ⊤ (Units.mk0 x hx)).mpr
        (.inr ConvexSubgroup.mem_top)

variable (A) in
/-- **The coarsenings of a valuation subring correspond to the convex subgroups of its value
group.** A coarsening `S` of `A` goes to the kernel of `Γ_A → Γ_S`, and a convex subgroup `H` of
`Γ_A` to the coarsening `A.ofConvexSubgroup H`. Composed with Mathlib's
`ValuationSubring.primeSpectrumOrderEquiv`, the prime ideals of `A` correspond, reversing order, to
the convex subgroups of `Γ_A`. -/
noncomputable def overringOrderIsoConvexSubgroup :
    {S // A ≤ S} ≃o ConvexSubgroup A.ValueGroupˣ where
  toFun S := convexKerMapOfLE A S S.property
  invFun H := ⟨A.ofConvexSubgroup H, le_ofConvexSubgroup H⟩
  left_inv S := Subtype.ext <| eq_iff_unitGroup.mpr <| Subgroup.ext fun x ↦ by
    rw [mem_unitGroup_ofConvexSubgroup, ← units_mk0_valuation_mem_convexKerMapOfLE_iff S.property]
  right_inv H := ConvexSubgroup.ext fun γ ↦ by
    obtain ⟨x, rfl⟩ := exists_units_mk0_valuation_eq γ
    rw [units_mk0_valuation_mem_convexKerMapOfLE_iff, mem_unitGroup_ofConvexSubgroup]
  map_rel_iff' {S T} := convexKerMapOfLE_le_convexKerMapOfLE_iff S.property T.property

@[simp]
theorem overringOrderIsoConvexSubgroup_apply (S : {S // A ≤ S}) :
    A.overringOrderIsoConvexSubgroup S = convexKerMapOfLE A S S.property :=
  (rfl)

@[simp]
theorem coe_overringOrderIsoConvexSubgroup_symm_apply (H : ConvexSubgroup A.ValueGroupˣ) :
    ((A.overringOrderIsoConvexSubgroup.symm H : {S // A ≤ S}) : ValuationSubring K) =
      A.ofConvexSubgroup H :=
  (rfl)

end ConvexSubgroup

section Height

/-- The height of a valuation subring is the Krull dimension of its chain of coarsenings. -/
theorem ringKrullDim_eq_krullDim_overring : ringKrullDim A = krullDim {S // A ≤ S} := by
  rw [ringKrullDim, ← krullDim_orderDual, krullDim_eq_of_orderIso (primeSpectrumOrderEquiv A)]

/-- **The height of a valuation subring is the Krull dimension of the lattice of convex subgroups
of its value group.** -/
theorem ringKrullDim_eq_krullDim_convexSubgroup :
    ringKrullDim A = krullDim (ConvexSubgroup A.ValueGroupˣ) := by
  rw [ringKrullDim_eq_krullDim_overring,
    krullDim_eq_of_orderIso A.overringOrderIsoConvexSubgroup]

/-- A valuation subring has height `d` exactly when it has `d + 1` prime ideals. -/
theorem ringKrullDim_eq_natCast_iff_natCard_primeSpectrum {d : ℕ} :
    ringKrullDim A = d ↔ Nat.card (PrimeSpectrum A) = d + 1 := by
  rw [ringKrullDim_eq_krullDim_overring, krullDim_eq_natCast_iff_natCard_eq,
    Nat.card_congr (primeSpectrumEquiv A)]

/-- **Height as a number of convex subgroups.** A valuation subring has height `d` exactly when
its value group has `d + 1` convex subgroups, that is, `d` proper ones. -/
theorem ringKrullDim_eq_natCast_iff_natCard_convexSubgroup {d : ℕ} :
    ringKrullDim A = d ↔ Nat.card (ConvexSubgroup A.ValueGroupˣ) = d + 1 := by
  rw [ringKrullDim_eq_krullDim_overring, krullDim_eq_natCast_iff_natCard_eq,
    Nat.card_congr A.overringOrderIsoConvexSubgroup.toEquiv]

/-- **Height one.** A valuation subring has height one exactly when its value group is nontrivial
and `MulArchimedean`. By Hölder's theorem (`Valuation.nonempty_rankOne_iff_mulArchimedean`) these
are the valuation rings of the nontrivial valuations whose value group embeds into `ℝ`. -/
theorem ringKrullDim_eq_one_iff :
    ringKrullDim A = 1 ↔ Nontrivial A.ValueGroupˣ ∧ MulArchimedean A.ValueGroupˣ := by
  let _ : BoundedOrder (ConvexSubgroup A.ValueGroupˣ) := {}
  rw [ringKrullDim_eq_krullDim_convexSubgroup, krullDim_eq_one_iff_of_boundedOrder,
    ConvexSubgroup.mulArchimedean_iff_forall_eq_bot_or_eq_top]
  refine ⟨fun h ↦ ⟨?_, h.eq_bot_or_eq_top⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · obtain ⟨γ, -, hγ⟩ := exists_mem_notMem_of_lt (bot_lt_top (α := ConvexSubgroup A.ValueGroupˣ))
    exact ⟨γ, 1, fun h ↦ hγ (ConvexSubgroup.mem_bot.mpr h)⟩
  · have : Nontrivial (ConvexSubgroup A.ValueGroupˣ) := by
      obtain ⟨γ, hγ⟩ := exists_ne (1 : A.ValueGroupˣ)
      exact ⟨⊥, ⊤, fun h ↦ hγ (ConvexSubgroup.mem_bot.mp (h ▸ ConvexSubgroup.mem_top))⟩
    exact { eq_bot_or_eq_top := h }

end Height

section Chain

variable {A}

/-- The coarsenings of `A` above a coarsening `S` are the coarsenings of `S`. -/
private def overringIciOrderIso (S : {S // A ≤ S}) : Set.Ici S ≃o {T // S.val ≤ T} where
  toFun T := ⟨T.val.val, T.property⟩
  invFun T := ⟨⟨T.val, S.property.trans T.property⟩, T.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The coarsenings of `A` contained in a coarsening `B` are the composites of `B` with the
coarsenings of the image of `A` in `κ(B)`. -/
private noncomputable def overringIicOrderIso {B : ValuationSubring K} (h : A ≤ B) :
    {W // B.mapResidue h ≤ W} ≃o Set.Iic (⟨B, h⟩ : {S // A ≤ S}) where
  toFun W := ⟨⟨B.comapResidue W.val, by
    simpa using comapResidue_le_comapResidue_iff.mpr W.property⟩, comapResidue_le⟩
  invFun T := ⟨B.mapResidue T.property,
    comapResidue_le_comapResidue_iff.mp (by simpa using T.val.property)⟩
  left_inv W := Subtype.ext (mapResidue_comapResidue W.val)
  right_inv T := Subtype.ext (Subtype.ext (comapResidue_mapResidue T.property))
  map_rel_iff' := comapResidue_le_comapResidue_iff

/-- The height of a coarsening `S` of `A` is its coheight in the chain of coarsenings of `A`. -/
private theorem ringKrullDim_eq_coheight (S : {S // A ≤ S}) : ringKrullDim S.val = coheight S := by
  rw [ringKrullDim_eq_krullDim_overring, coheight_eq_krullDim_Ici,
    krullDim_eq_of_orderIso (overringIciOrderIso S)]

/-- **Heights add up along a coarsening.** If `B` is a coarsening of `A`, the height of `A` is the
height of `B` plus the height of the image of `A` in the residue field `κ(B)`, the valuation subring
of `κ(B)` whose composite with `B` is `A`. -/
theorem ringKrullDim_eq_ringKrullDim_add_ringKrullDim_mapResidue {B : ValuationSubring K}
    (h : A ≤ B) : ringKrullDim A = ringKrullDim B + ringKrullDim (B.mapResidue h) := by
  let _ : BoundedOrder {S // A ≤ S} :=
    { top := ⟨⊤, A.le_top⟩, le_top S := S.val.le_top, bot := ⟨A, le_rfl⟩, bot_le S := S.property }
  rw [ringKrullDim_eq_krullDim_overring A, krullDim_eq_krullDim_Iic_add_krullDim_Ici ⟨B, h⟩,
    add_comm, krullDim_eq_of_orderIso (overringIciOrderIso ⟨B, h⟩),
    ← krullDim_eq_of_orderIso (overringIicOrderIso h), ← ringKrullDim_eq_krullDim_overring,
    ← ringKrullDim_eq_krullDim_overring]

/-- **The coarsening chain.** A valuation subring of finite height `d` has, for every `i ≤ d`,
exactly one coarsening of height `i`. -/
theorem existsUnique_le_ringKrullDim_eq {d i : ℕ} (hA : ringKrullDim A = d) (hi : i ≤ d) :
    ∃! B : ValuationSubring K, A ≤ B ∧ ringKrullDim B = i := by
  have hle (S : {S // A ≤ S}) : coheight S ≤ d := by
    have := coheight_le_krullDim S
    rw [← ringKrullDim_eq_krullDim_overring, hA] at this
    exact_mod_cast this
  have hinj : Function.Injective (coheight (α := {S // A ≤ S})) :=
    StrictAnti.injective fun S T hST ↦ coheight_strictAnti hST ((hle T).trans_lt (by simp))
  have hcard := (ringKrullDim_eq_krullDim_overring A ▸ hA :)
  rw [krullDim_eq_natCast_iff_natCard_eq] at hcard
  have : Finite {S // A ≤ S} := Nat.finite_of_card_ne_zero (by omega)
  -- the coheights are `d + 1` distinct numbers in `[0, d]`, so each of them occurs
  let φ (S : {S // A ≤ S}) : Fin (d + 1) :=
    ⟨(coheight S).toNat, Nat.lt_succ_of_le (ENat.toNat_le_of_le_natCast (hle S))⟩
  have hφ : Function.Bijective φ := by
    refine Function.Injective.bijective_of_nat_card_le (fun S T hST ↦ hinj ?_) (by simp [hcard])
    rw [← ENat.natCast_toNat ((hle S).trans_lt (by simp)).ne,
      ← ENat.natCast_toNat ((hle T).trans_lt (by simp)).ne]
    exact congrArg _ (Fin.val_eq_of_eq hST)
  have hcoe (S : {S // A ≤ S}) : ringKrullDim S.val = (φ S : ℕ) := by
    rw [ringKrullDim_eq_coheight, ← ENat.natCast_toNat ((hle S).trans_lt (by simp)).ne]
    -- `φ S` is `(coheight S).toNat` by definition
    rfl
  obtain ⟨S, hS⟩ := hφ.2 ⟨i, Nat.lt_succ_of_le hi⟩
  refine ⟨S.val, ⟨S.property, by rw [hcoe, hS]⟩, fun B ⟨hB, hBi⟩ ↦ ?_⟩
  have : φ ⟨B, hB⟩ = φ S := Fin.ext (by
    rw [hS]
    exact_mod_cast (hcoe ⟨B, hB⟩).symm.trans hBi)
  exact congrArg Subtype.val (hφ.1 this)

/-- **The induced valuation on the residue field of a coarsening.** If `A` has height `d` and its
coarsening `B` has height `i`, then the image of `A` in the residue field `κ(B)` has height
`d - i`. -/
theorem ringKrullDim_mapResidue_eq {B : ValuationSubring K} (h : A ≤ B) {d i : ℕ}
    (hA : ringKrullDim A = d) (hB : ringKrullDim B = i) :
    ringKrullDim (B.mapResidue h) = (d - i : ℕ) := by
  have hsum := ringKrullDim_eq_ringKrullDim_add_ringKrullDim_mapResidue h
  rw [hA, hB] at hsum
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot (by simp) (ringKrullDim_nonneg_of_nontrivial (R := B.mapResidue h)))
  rw [← hr] at hsum ⊢
  have hr' : r ≠ ⊤ := by
    rintro rfl
    exact ENat.top_ne_natCast d (WithBot.coe_injective (by simpa using hsum.symm))
  rw [← ENat.natCast_toNat hr'] at hsum ⊢
  have : d = i + r.toNat := by exact_mod_cast hsum
  rw [this, Nat.add_sub_cancel_left]
  norm_cast

end Chain

end ValuationSubring
