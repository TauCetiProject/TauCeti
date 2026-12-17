/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Group.ConvexSubgroup.Basic
public import TauCeti.RingTheory.Valuation.Composite.Basic
public import TauCeti.RingTheory.Valuation.ValuationSubring.ResidueFieldMap

import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.GroupWithZero.Range.Comp
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The value group of a composite valuation subring

Let `A` be a valuation subring of a field `K`, `U` a valuation subring of its residue field `κ(A)`
and `C = A.comapResidue U` their composite. Writing `Γ_B` for the group of units of
`B.ValueGroup`, the value groups form a short exact sequence
`1 → Γ_U → Γ_C → Γ_A → 1` of ordered groups whose kernel is a convex subgroup of `Γ_C`. The
second map is Mathlib's `ValuationSubring.mapOfLE`, which exists for every coarsening `C ≤ A`;
its kernel is convex because `mapOfLE` is monotone. The first map comes from the valuation that
`C` induces on `κ(A)`: the residue of a unit `a` of `A` has the value of `a` in `Γ_C`. This
valuation has valuation subring `U`, so it is equivalent to the valuation of `U`, and the
resulting map `Γ_U → Γ_C` is an order embedding onto the kernel.

## Main definitions and results

* `ValuationSubring.unitsMapOfLE`: `mapOfLE` on the groups of units, as an ordered group
  homomorphism; `ValuationSubring.unitsMapOfLE_surjective`: it is surjective.
* `ValuationSubring.convexKerMapOfLE`: its kernel, as a convex subgroup, containing the value of a
  nonzero `x` exactly when `x, x⁻¹ ∈ S` (`ValuationSubring.mk0_valuation_mem_convexKerMapOfLE_iff`);
  `ValuationSubring.convexKerMapOfLE_eq_bot_iff`, `ValuationSubring.convexKerMapOfLE_eq_top_iff`:
  it is trivial exactly when `R = S`, and everything exactly when `S = ⊤`;
  `ValuationSubring.convexKerMapOfLE_le_convexKerMapOfLE_iff`: these kernels are ordered like the
  coarsenings;
  `ValuationSubring.toSubgroup_convexKerMapOfLE`: as a subgroup it is the kernel of
  `ValuationSubring.unitsMapOfLE`.
* `ValuationSubring.valueGroup_comap_valuation_eq_map_unitsMapOfLE`: for a ring homomorphism
  `f : T →+* K`, the value group of `S` restricted along `f` is the image under `Γ_R → Γ_S` of the
  value group of `R` restricted along `f`.
* `ValuationSubring.comapResidueValuation`: the valuation on `κ(A)` induced by the composite,
  with valuation subring `U` (`ValuationSubring.comapResidueValuation_le_one_iff`).
* `ValuationSubring.valueGroupToComapResidue`: the induced map of value groups with zero, strictly
  monotone (`ValuationSubring.strictMono_valueGroupToComapResidue`).
* `ValuationSubring.mem_convexKerMapOfLE_comapResidue_iff`: an element of `Γ_C` lies in the kernel
  of `Γ_C → Γ_A` exactly when it comes from `Γ_U`.
* `ValuationSubring.unitsValueGroupEquivConvexKer`: `Γ_U` is isomorphic, as an ordered group, to
  that kernel.
* `ValuationSubring.valueGroup_comap_residueFieldMapComap`: for a homomorphism of fields
  `f : k →+* K`, the value group of `U` restricted along `κ(A.comap f) → κ(A)` is the pullback
  along `Γ_U → Γ_C` of the value group of `C` restricted along `f`.
* `ValuationSubring.bijOn_valueGroupToComapResidue_Ico`: the embedding identifies the intervals
  below one starting at the values of a unit of `A` and its residue.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), §2.6.1.
* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, pp. 25–27.
-/

public section

open IsLocalRing TauCeti

namespace ValuationSubring

variable {K : Type*} [Field K]

section MapOfLE

variable (R S : ValuationSubring K) (h : R ≤ S)

/-- The map `ValuationSubring.mapOfLE` of value groups along a coarsening `R ≤ S`, restricted to
the groups of units, as an ordered group homomorphism. -/
noncomputable def unitsMapOfLE : R.ValueGroupˣ →*o S.ValueGroupˣ where
  __ := Units.map (R.mapOfLE S h : R.ValueGroup →* S.ValueGroup)
  monotone' _ _ hγ := Units.val_le_val.mp (R.monotone_mapOfLE S h (Units.val_le_val.mpr hγ))

@[simp]
theorem coe_unitsMapOfLE_apply (γ : R.ValueGroupˣ) :
    (unitsMapOfLE R S h γ : S.ValueGroup) = R.mapOfLE S h γ :=
  (rfl)

/-- Every element of `Γ_S` is the image of an element of `Γ_R` along a coarsening `R ≤ S`. -/
theorem unitsMapOfLE_surjective : Function.Surjective (unitsMapOfLE R S h) := by
  intro γ
  obtain ⟨x, hx0, rfl⟩ := exists_mk0_valuation_eq γ
  exact ⟨Units.mk0 (R.valuation x) (by simpa using hx0), Units.ext (by simp)⟩

/-- The kernel of the map `Γ_R → Γ_S` of groups of units of value groups along a coarsening
`R ≤ S`, as a convex subgroup of `Γ_R`. -/
noncomputable def convexKerMapOfLE : ConvexSubgroup R.ValueGroupˣ :=
  ConvexSubgroup.comap (unitsMapOfLE R S h) ⊥

variable {R S h} in
@[simp]
theorem mem_convexKerMapOfLE {γ : R.ValueGroupˣ} :
    γ ∈ convexKerMapOfLE R S h ↔ R.mapOfLE S h γ = 1 := by
  simp [convexKerMapOfLE, ConvexSubgroup.mem_bot, Units.ext_iff]

variable {R S} in
/-- The value of a unit `x` of `K` lies in the kernel of `Γ_R → Γ_S` exactly when `x` is a unit of
the coarsening `S`. -/
theorem units_mk0_valuation_mem_convexKerMapOfLE_iff (x : Kˣ) :
    Units.mk0 (R.valuation x) ((Valuation.ne_zero_iff _).mpr x.ne_zero) ∈
      convexKerMapOfLE R S h ↔ x ∈ S.unitGroup := by
  rw [mem_convexKerMapOfLE, Units.val_mk0, mapOfLE_valuation_apply, mem_unitGroup_iff]

/-- The kernel of `Γ_R → Γ_S` along a coarsening `R ≤ S`, viewed as a subgroup, is the kernel of
the group homomorphism `ValuationSubring.unitsMapOfLE`. -/
theorem toSubgroup_convexKerMapOfLE :
    (convexKerMapOfLE R S h).toSubgroup =
      (unitsMapOfLE R S h : R.ValueGroupˣ →* S.ValueGroupˣ).ker := by
  ext γ
  simp [ConvexSubgroup.mem_toSubgroup, Units.ext_iff]

/-- Along a coarsening `R ≤ S`, the map `Γ_R → Γ_S` sends the value group of `R` restricted along a
ring homomorphism `f : T →+* K` onto the value group of `S` restricted along `f`. -/
theorem valueGroup_comap_valuation_eq_map_unitsMapOfLE {T : Type*} [Ring T] (f : T →+* K) :
    (S.valuation.comap f).valueGroup =
      (R.valuation.comap f).valueGroup.map
        (unitsMapOfLE R S h : R.ValueGroupˣ →* S.ValueGroupˣ) := by
  have hcomp : ((S.valuation.comap f : Valuation T S.ValueGroup) : T →*₀ S.ValueGroup) =
      (R.mapOfLE S h).comp (R.valuation.comap f) :=
    MonoidWithZeroHom.ext fun t ↦ by simp [mapOfLE_valuation_apply]
  rw [hcomp, MonoidWithZeroHom.valueGroup_comp]
  exact congrArg (Subgroup.map · _) (MonoidHom.ext fun γ ↦ Units.ext (by simp))

variable {R S h}

/-- A nonzero `x` has its valuation `|x|` in the kernel of `Γ_R → Γ_S` exactly when `x` and `x⁻¹`
both lie in `S`. -/
theorem mk0_valuation_mem_convexKerMapOfLE_iff {x : K} (hx : x ≠ 0) :
    Units.mk0 (R.valuation x) (by simpa using hx) ∈ convexKerMapOfLE R S h ↔
      x ∈ S ∧ x⁻¹ ∈ S := by
  rw [mem_convexKerMapOfLE, Units.val_mk0, mapOfLE_valuation_apply,
    S.valuation_eq_one_iff_mem_and_inv_mem hx]

/-- The kernel of `Γ_R → Γ_S` is trivial exactly when the coarsening `R ≤ S` is an equality. -/
theorem convexKerMapOfLE_eq_bot_iff : convexKerMapOfLE R S h = ⊥ ↔ R = S := by
  refine ⟨fun hker ↦ le_antisymm h fun x hxS ↦ ?_, ?_⟩
  · by_contra hxR
    have hx : x ≠ 0 := by rintro rfl; exact hxR R.zero_mem
    have hγ : Units.mk0 (R.valuation x) (by simpa using hx) ∈ convexKerMapOfLE R S h :=
      (mk0_valuation_mem_convexKerMapOfLE_iff hx).mpr
        ⟨hxS, h ((R.mem_or_inv_mem x).resolve_left hxR)⟩
    simp [hker, ConvexSubgroup.mem_bot, Units.ext_iff,
      R.valuation_eq_one_iff_mem_and_inv_mem hx, hxR] at hγ
  · rintro rfl
    ext γ
    obtain ⟨x, hx0, rfl⟩ := exists_mk0_valuation_eq γ
    simp [mk0_valuation_mem_convexKerMapOfLE_iff hx0, ConvexSubgroup.mem_bot, Units.ext_iff,
      R.valuation_eq_one_iff_mem_and_inv_mem hx0]

/-- The kernel of `Γ_R → Γ_S` is all of `Γ_R` exactly when `S` is the trivial valuation subring
`⊤`, that is, when `Γ_S` is trivial. -/
theorem convexKerMapOfLE_eq_top_iff : convexKerMapOfLE R S h = ⊤ ↔ S = ⊤ := by
  refine ⟨fun hker ↦ top_unique fun x _ ↦ ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · exact S.zero_mem
    have hγ : Units.mk0 (R.valuation x) (by simpa using hx) ∈ convexKerMapOfLE R S h :=
      hker ▸ ConvexSubgroup.mem_top
    exact ((mk0_valuation_mem_convexKerMapOfLE_iff hx).mp hγ).1
  · rintro rfl
    ext γ
    obtain ⟨x, hx0, rfl⟩ := exists_mk0_valuation_eq γ
    simp [mk0_valuation_mem_convexKerMapOfLE_iff hx0]

/-- The kernels of `Γ_R → Γ_S` and `Γ_R → Γ_T` are ordered like the coarsenings `S` and `T`. -/
theorem convexKerMapOfLE_le_convexKerMapOfLE_iff {T : ValuationSubring K} (hS : R ≤ S)
    (hT : R ≤ T) : convexKerMapOfLE R S hS ≤ convexKerMapOfLE R T hT ↔ S ≤ T := by
  rw [← unitGroup_le_unitGroup]
  refine ⟨fun h x hx ↦ ?_, fun h γ hγ ↦ ?_⟩
  · exact (units_mk0_valuation_mem_convexKerMapOfLE_iff hT x).mp
      (h ((units_mk0_valuation_mem_convexKerMapOfLE_iff hS x).mpr hx))
  · obtain ⟨x, hx0, rfl⟩ := exists_mk0_valuation_eq γ
    exact (units_mk0_valuation_mem_convexKerMapOfLE_iff hT (Units.mk0 x hx0)).mpr
      (h ((units_mk0_valuation_mem_convexKerMapOfLE_iff hS (Units.mk0 x hx0)).mp hγ))

end MapOfLE

variable {A : ValuationSubring K} (U : ValuationSubring (ResidueField A))

/-- Two elements of `A` with the same nonzero residue have quotient in the composite. -/
private theorem div_mem_comapResidue {a b : A} (hb : residue A b ≠ 0)
    (h : residue A a = residue A b) : (a : K) / b ∈ A.comapResidue U := by
  have hbu : IsUnit b := (residue_ne_zero_iff_isUnit b).mp hb
  have hb' : (b : K)⁻¹ ∈ A := A.mem_of_valuation_le_one _ (by
    rw [map_inv₀, (valuation_eq_one_iff A b).mp hbu, inv_one])
  have hab : (a : K) / b ∈ A := div_eq_mul_inv (a : K) b ▸ A.mul_mem _ _ a.property hb'
  refine A.mem_of_le_of_residue_eq comapResidue_le hab (one_mem _) ?_
  have hmul : (⟨(a : K) / b, hab⟩ : A) = a * ⟨(b : K)⁻¹, hb'⟩ :=
    Subtype.ext (div_eq_mul_inv (a : K) b)
  rw [hmul, map_mul, residue_inv A b.property hb', h, mul_inv_cancel₀ hb]
  exact (map_one (residue A)).symm

/-- Two elements of `A` with the same nonzero residue have the same value in the composite. -/
private theorem valuation_eq_of_residue_eq {a b : A} (hb : residue A b ≠ 0)
    (h : residue A a = residue A b) :
    (A.comapResidue U).valuation a = (A.comapResidue U).valuation b := by
  have h₁ := (A.comapResidue U).valuation_le_one ⟨_, div_mem_comapResidue U hb h⟩
  have h₂ := (A.comapResidue U).valuation_le_one ⟨_, div_mem_comapResidue U (h ▸ hb) h.symm⟩
  simp only [map_div₀] at h₁ h₂
  have hva : (A.comapResidue U).valuation a ≠ 0 := by simpa using ne_zero_of_map (h ▸ hb)
  have hvb : (A.comapResidue U).valuation b ≠ 0 := by simpa using ne_zero_of_map hb
  exact le_antisymm ((div_le_one₀ (pos_iff_ne_zero.mpr hvb)).mp h₁)
    ((div_le_one₀ (pos_iff_ne_zero.mpr hva)).mp h₂)

open Classical in
/-- The function underlying `ValuationSubring.comapResidueValuation`: a nonzero `y` gets the value
in the composite of a chosen lift of `y` to `A`. -/
private noncomputable def comapResidueValuationFun (y : ResidueField A) :
    (A.comapResidue U).ValueGroup :=
  if y = 0 then 0 else (A.comapResidue U).valuation (residue_surjective y).choose

private theorem comapResidueValuationFun_zero : comapResidueValuationFun U 0 = 0 := by
  simp [comapResidueValuationFun]

/-- The value of a nonzero residue does not depend on the chosen lift. -/
private theorem comapResidueValuationFun_residue {a : A} (ha : residue A a ≠ 0) :
    comapResidueValuationFun U (residue A a) = (A.comapResidue U).valuation a := by
  simp only [comapResidueValuationFun, ha, ↓reduceIte]
  exact valuation_eq_of_residue_eq U ha (residue_surjective _).choose_spec

/-- The valuation on the residue field `κ(A)` induced by the composite `A.comapResidue U`, with
values in its value group: the residue of a unit `a` of `A` has the value of `a` in the composite.
Its valuation subring is `U` (`ValuationSubring.comapResidueValuation_le_one_iff`). -/
noncomputable def comapResidueValuation :
    Valuation (ResidueField A) (A.comapResidue U).ValueGroup where
  toFun := comapResidueValuationFun U
  map_zero' := comapResidueValuationFun_zero U
  map_one' := by
    rw [← map_one (residue A), comapResidueValuationFun_residue U (by simp)]
    simp
  map_mul' y z := by
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := residue_surjective z
    by_cases ha : residue A a = 0
    · simp [ha, comapResidueValuationFun_zero]
    by_cases hb : residue A b = 0
    · simp [hb, comapResidueValuationFun_zero]
    rw [← map_mul, comapResidueValuationFun_residue U (by rw [map_mul]; exact mul_ne_zero ha hb),
      comapResidueValuationFun_residue U ha, comapResidueValuationFun_residue U hb]
    simp
  map_add_le_max' y z := by
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := residue_surjective z
    by_cases hab : residue A (a + b) = 0
    · simp [← map_add, hab, comapResidueValuationFun_zero]
    by_cases ha : residue A a = 0
    · simp [ha, comapResidueValuationFun_zero]
    by_cases hb : residue A b = 0
    · simp [hb, comapResidueValuationFun_zero]
    rw [← map_add, comapResidueValuationFun_residue U hab, comapResidueValuationFun_residue U ha,
      comapResidueValuationFun_residue U hb]
    simp

/-- The residue of an element `a` of `A` with nonzero residue has the value of `a` in the
composite. -/
theorem comapResidueValuation_residue {a : A} (ha : residue A a ≠ 0) :
    comapResidueValuation U (residue A a) = (A.comapResidue U).valuation a :=
  comapResidueValuationFun_residue U ha

/-- The valuation subring of the valuation induced on `κ(A)` by the composite `A.comapResidue U`
is `U`. -/
@[simp]
theorem comapResidueValuation_le_one_iff {y : ResidueField A} :
    comapResidueValuation U y ≤ 1 ↔ y ∈ U := by
  obtain ⟨a, rfl⟩ := residue_surjective y
  by_cases ha : residue A a = 0
  · simp [ha]
  rw [comapResidueValuation_residue U ha, valuation_le_one_iff, coe_mem_comapResidue_iff]

theorem isEquiv_comapResidueValuation : (comapResidueValuation U).IsEquiv U.valuation :=
  Valuation.isEquiv_of_val_le_one fun _ ↦ by
    rw [comapResidueValuation_le_one_iff, valuation_le_one_iff]

private theorem comapResidueValuation_surjInv (y : ResidueField A) :
    comapResidueValuation U (Function.surjInv U.valuation_surjective (U.valuation y)) =
      comapResidueValuation U y :=
  (Valuation.IsEquiv.eq_iff (isEquiv_comapResidueValuation U)).mpr
    (Function.surjInv_eq U.valuation_surjective _)

/-- The map `U.ValueGroup →*₀ (A.comapResidue U).ValueGroup` of value groups with zero from `U` to
the composite `C = A.comapResidue U`, which induces `Γ_U → Γ_C` on units: it sends the value of `y`
under `U` to its value under `ValuationSubring.comapResidueValuation`. -/
noncomputable def valueGroupToComapResidue : U.ValueGroup →*₀ (A.comapResidue U).ValueGroup where
  toFun γ := comapResidueValuation U (Function.surjInv U.valuation_surjective γ)
  map_zero' := by
    rw [← map_zero U.valuation, comapResidueValuation_surjInv U _, map_zero]
  map_one' := by
    rw [← map_one U.valuation, comapResidueValuation_surjInv U _, map_one]
  map_mul' γ δ := by
    obtain ⟨y, rfl⟩ := U.valuation_surjective γ
    obtain ⟨z, rfl⟩ := U.valuation_surjective δ
    simp only [comapResidueValuation_surjInv U _, ← map_mul]

@[simp]
theorem valueGroupToComapResidue_valuation (y : ResidueField A) :
    valueGroupToComapResidue U (U.valuation y) = comapResidueValuation U y :=
  comapResidueValuation_surjInv U _

/-- The map of value groups from `U` to the composite is strictly monotone, hence an order
embedding. -/
theorem strictMono_valueGroupToComapResidue : StrictMono (valueGroupToComapResidue U) := by
  intro γ δ hγδ
  obtain ⟨y, rfl⟩ := U.valuation_surjective γ
  obtain ⟨z, rfl⟩ := U.valuation_surjective δ
  simpa only [valueGroupToComapResidue_valuation,
    Valuation.IsEquiv.lt_iff_lt (isEquiv_comapResidueValuation U)] using hγδ

/-- An element of `Γ_C`, for the composite `C = A.comapResidue U`, maps to `1` in `Γ_A` exactly
when it is the image of an element of `Γ_U`. -/
theorem mem_convexKerMapOfLE_comapResidue_iff {γ : (A.comapResidue U).ValueGroupˣ} :
    γ ∈ convexKerMapOfLE _ _ comapResidue_le ↔
      ∃ δ : U.ValueGroupˣ, valueGroupToComapResidue U δ = γ := by
  rw [mem_convexKerMapOfLE]
  constructor
  · intro hγ
    obtain ⟨x, hx⟩ := (A.comapResidue U).valuation_surjective γ
    rw [← hx, mapOfLE_valuation_apply] at hγ
    have hxA : x ∈ A := A.mem_of_valuation_le_one x hγ.le
    have hres : residue A ⟨x, hxA⟩ ≠ 0 :=
      (residue_ne_zero_iff_isUnit _).mpr ((valuation_eq_one_iff A _).mpr hγ)
    refine ⟨Units.mk0 (U.valuation (residue A ⟨x, hxA⟩)) (by simpa using hres), ?_⟩
    simp [comapResidueValuation_residue U hres, hx]
  · rintro ⟨δ, hδ⟩
    rw [← hδ]
    obtain ⟨y, hy⟩ := U.valuation_surjective δ
    have hy0 : y ≠ 0 := (Valuation.ne_zero_iff _).mp (hy ▸ δ.ne_zero)
    obtain ⟨a, rfl⟩ := residue_surjective y
    have hau : IsUnit a := (residue_ne_zero_iff_isUnit a).mp hy0
    rw [← hy, valueGroupToComapResidue_valuation, comapResidueValuation_residue U hy0,
      mapOfLE_valuation_apply]
    exact (valuation_eq_one_iff A a).mp hau

/-- The group of units `Γ_U` of the value group of `U` is isomorphic, as an ordered group, to the
kernel of the map `Γ_C → Γ_A` for the composite `C = A.comapResidue U`. -/
noncomputable def unitsValueGroupEquivConvexKer :
    U.ValueGroupˣ ≃*o convexKerMapOfLE _ _ (comapResidue_le (U := U)) :=
  let f : U.ValueGroupˣ →* (A.comapResidue U).ValueGroupˣ :=
    Units.map (valueGroupToComapResidue U : U.ValueGroup →* (A.comapResidue U).ValueGroup)
  have hf (δ : U.ValueGroupˣ) : f δ ∈ convexKerMapOfLE _ _ (comapResidue_le (U := U)) :=
    (mem_convexKerMapOfLE_comapResidue_iff U).mpr ⟨δ, rfl⟩
  { MulEquiv.ofBijective (f.codRestrict _ hf)
      ⟨(f.injective_codRestrict _ hf).mpr
          (Units.map_injective (strictMono_valueGroupToComapResidue U).injective),
        fun γ ↦ by
          obtain ⟨δ, hδ⟩ := (mem_convexKerMapOfLE_comapResidue_iff U).mp γ.property
          exact ⟨δ, Subtype.ext (Units.ext hδ)⟩⟩ with
    map_le_map_iff' := (strictMono_valueGroupToComapResidue U).le_iff_le }

@[simp]
theorem coe_unitsValueGroupEquivConvexKer_apply (δ : U.ValueGroupˣ) :
    ((unitsValueGroupEquivConvexKer U δ : (A.comapResidue U).ValueGroupˣ) :
      (A.comapResidue U).ValueGroup) = valueGroupToComapResidue U δ :=
  (rfl)

/-- Let `U` be a valuation subring of the residue field `κ(A)`, with composite
`C = A.comapResidue U`, and `f : k →+* K` a homomorphism of fields. The value group of `U`
restricted along `κ(A.comap f) → κ(A)` (`ValuationSubring.residueFieldMapComap`) is the pullback,
along the embedding `Γ_U → Γ_C` (`ValuationSubring.valueGroupToComapResidue`), of the value group
of `C` restricted along `f`: the values of `κ(A.comap f)` are the values of `k` lying in the kernel
of `Γ_C → Γ_A`. -/
theorem valueGroup_comap_residueFieldMapComap {k : Type*} [Field k] (f : k →+* K) :
    (U.valuation.comap (A.residueFieldMapComap f)).valueGroup =
      ((A.comapResidue U).valuation.comap f).valueGroup.comap
        (Units.map
          (valueGroupToComapResidue U : U.ValueGroup →* (A.comapResidue U).ValueGroup)) := by
  ext δ
  simp only [Subgroup.mem_comap, MonoidWithZeroHom.mem_valueGroup_iff,
    Valuation.coe_toMonoidWithZeroHom, Valuation.comap_apply, Units.coe_map, MonoidHom.coe_ofClass]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := residue_surjective y
    rw [residueFieldMapComap_residue] at hy
    have h0 : residue A ⟨f a, mem_comap.mp a.property⟩ ≠ 0 := by
      rintro h0
      rw [h0, map_zero] at hy
      exact δ.ne_zero hy.symm
    refine ⟨a, ?_⟩
    rw [← comapResidueValuation_residue U h0, ← valueGroupToComapResidue_valuation, hy]
  · rintro ⟨x, hx⟩
    have hker := (unitsValueGroupEquivConvexKer U δ).property
    rw [mem_convexKerMapOfLE, coe_unitsValueGroupEquivConvexKer_apply, ← hx,
      mapOfLE_valuation_apply] at hker
    have hb : f x ∈ A := A.mem_of_valuation_le_one _ hker.le
    have h0 : residue A ⟨f x, hb⟩ ≠ 0 :=
      (residue_ne_zero_iff_isUnit _).mpr ((valuation_eq_one_iff A _).mpr hker)
    refine ⟨residue (A.comap f) ⟨x, mem_comap.mpr hb⟩,
      (strictMono_valueGroupToComapResidue U).injective ?_⟩
    rw [residueFieldMapComap_residue, valueGroupToComapResidue_valuation,
      comapResidueValuation_residue U h0]
    exact hx

open Set

/-- The embedding of value groups for a composite identifies the intervals below one
starting at the values of a unit of the coarser ring and its residue. -/
theorem bijOn_valueGroupToComapResidue_Ico
    {a : A} (ha : IsUnit a) :
    BijOn (valueGroupToComapResidue U) (Ico (U.valuation (residue A a)) 1)
      (Ico ((A.comapResidue U).valuation a) 1) := by
  have hmono := strictMono_valueGroupToComapResidue U
  have hval : valueGroupToComapResidue U (U.valuation (residue A a)) =
      (A.comapResidue U).valuation a := by
    rw [valueGroupToComapResidue_valuation,
      comapResidueValuation_residue U ((residue_ne_zero_iff_isUnit a).mpr ha)]
  refine ⟨?_, hmono.injective.injOn, ?_⟩
  · simpa only [hval, map_one] using hmono.mapsTo_Ico (a := U.valuation (residue A a)) (b := 1)
  · intro γ hγ
    -- The coarse value is trapped between the coarse values of a and 1.
    have hker : (A.comapResidue U).mapOfLE A comapResidue_le γ = 1 := by
      have hm := (A.comapResidue U).monotone_mapOfLE A comapResidue_le
      have h₁ := (mapOfLE_valuation_apply (A.comapResidue U) A comapResidue_le a).trans
        ((A.valuation_eq_one_iff a).mp ha)
      exact (hm.eq_of_ge_of_le (h₁.trans (map_one _).symm) hγ.1 hγ.2.le).trans h₁
    let u := Units.mk0 γ (ne_zero_of_map (hker.trans_ne one_ne_zero))
    obtain ⟨δ, he⟩ := (mem_convexKerMapOfLE_comapResidue_iff U (γ := u)).mp
      (mem_convexKerMapOfLE.mpr hker)
    refine ⟨δ, ⟨hmono.le_iff_le.mp ?_, hmono.lt_iff_lt.mp ?_⟩, he⟩
    · rw [he, hval]
      exact hγ.1
    · rw [he, map_one]
      exact hγ.2

variable (A) {V : ValuationSubring K} (h : V ≤ A)

/-- Coarsening by a valuation for which `a` is a unit preserves the number of values
between the value of `a` (inclusive) and one (exclusive) in the induced valuation. -/
theorem encard_Ico_mapResidue {a : A} (ha : IsUnit a) :
    (Ico ((A.mapResidue h).valuation (residue A a)) 1).encard =
      (Ico (V.valuation a) 1).encard := by
  obtain ⟨U, rfl⟩ := exists_comapResidue_eq h
  rw [mapResidue_comapResidue]
  have hb := bijOn_valueGroupToComapResidue_Ico U ha
  rw [← hb.image_eq, hb.injOn.encard_image]

end ValuationSubring
