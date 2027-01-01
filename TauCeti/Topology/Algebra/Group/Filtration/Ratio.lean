/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Filtration.Tower
import TauCeti.Algebra.Group.Subgroup.ModularLaw

/-!
# Stability of the strict APF condition in a filtered group

Suppose the indices `I_H(t) = [G : F(t) H]` are finite. Wintenberger’s ratio for the strict
APF condition is `ψ_H(u) I_H(0) / I_H(u)`. For nonnegative depths this is the integral of
`I_H(t) / I_H(u)` from zero to `u`. If `A ≤ B`, the factor `I_A(t) / I_B(t)` increases with
`t`, so the ratio for `A` is bounded above by that for `B`. At nonnegative depths, a finite relative
index bounds the loss in the other direction.

For fixing subgroups `A = G_N ≤ B = G_M` these are the comparisons for a tower `K ⊆ M ⊆ N`.
Restriction to `B` changes the depth by `ψ_B` and multiplies the ratio by `I_B(u) / I_B(0)`.
This gives the finite change of base result for the restricted filtration. Since the whole group
is strictly APF, with Herbrand ratio `u`, so is every subgroup of finite index.

## References

* J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de corps locaux;
  applications*, Ann. Sci. ÉNS (4) **16** (1983), 59–89, §§1.2.1–1.2.4.
-/

public section

open Filter intervalIntegral

namespace TauCeti.GroupFiltration

variable {G : Type*} [Group G] [TopologicalSpace G] (F : GroupFiltration G) (H : Subgroup G)

/-- Wintenberger's ratio of the Herbrand function to the normalized index at depth `u`. -/
noncomputable def herbrandRatio (u : ℝ) : ℝ :=
  F.herbrandPsi H u * (F 0 ⊔ H).index / (F u ⊔ H).index

/-- The index formula for the Herbrand ratio. -/
theorem herbrandRatio_def (u : ℝ) :
    F.herbrandRatio H u = F.herbrandPsi H u * (F 0 ⊔ H).index / (F u ⊔ H).index := (rfl)

/-- The subgroup form of strict APF. Every step times `H` has finite index and the Herbrand
ratio has positive lower limit at infinity, allowing the limit to be infinite. -/
def IsStrictlyArithmeticallyProfinite : Prop :=
  (∀ t, (F t ⊔ H).FiniteIndex) ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in atTop, c ≤ F.herbrandRatio H u

variable {F H} {A B : Subgroup G} {u : ℝ}

/-- For a strictly APF subgroup, adjoining any filtration step gives a subgroup of finite index. -/
theorem IsStrictlyArithmeticallyProfinite.finiteIndex_sup
    (ha : F.IsStrictlyArithmeticallyProfinite H) : ∀ t, (F t ⊔ H).FiniteIndex :=
  ha.1

/-- Strict APF in terms of an eventual positive lower bound. -/
theorem isStrictlyArithmeticallyProfinite_iff :
    F.IsStrictlyArithmeticallyProfinite H ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in atTop, c ≤ F.herbrandRatio H u := by
  refine ⟨And.right, fun h ↦ ⟨fun t ↦ ?_, h⟩⟩
  obtain ⟨c, hc, hbound⟩ := h
  obtain ⟨u, hcu, htu⟩ := (hbound.and (eventually_ge_atTop t)).exists
  have hne := (hc.trans_le hcu).ne'
  rw [herbrandRatio_def, div_ne_zero_iff, Nat.cast_ne_zero] at hne
  have : (F u ⊔ H).FiniteIndex := ⟨hne.2⟩
  exact Subgroup.finiteIndex_of_le (sup_le_sup_right (F.antitone htu) H)

/-- The Herbrand ratio vanishes at depth zero. -/
@[simp]
theorem herbrandRatio_zero : F.herbrandRatio H 0 = 0 := by
  simp [herbrandRatio_def]

/-- At nonnegative depths the denominator is the index relative to the depth-zero step
after adjoining the subgroup. -/
theorem herbrandRatio_eq_div_relIndex (hu : 0 ≤ u) :
    F.herbrandRatio H u = F.herbrandPsi H u / (F u ⊔ H).relIndex (F 0 ⊔ H) := by
  rw [herbrandRatio_def, ← Subgroup.relIndex_mul_index (sup_le_sup_right (F.antitone hu) H),
    Nat.cast_mul]
  by_cases h : (F 0 ⊔ H).index = 0
  · simp [herbrandPsi_of_nonneg hu, h]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr h)

/-- At a nonnegative depth the residue degree cancels from the ratio. -/
theorem herbrandRatio_of_nonneg (hu : 0 ≤ u) :
    F.herbrandRatio H u = (∫ t in (0 : ℝ)..u, ((F t ⊔ H).index : ℝ)) / (F u ⊔ H).index := by
  rw [herbrandRatio_eq_div_relIndex hu, herbrandPsi_of_nonneg hu, ← div_mul_eq_div_div_swap,
    ← Nat.cast_mul, Subgroup.relIndex_mul_index (sup_le_sup_right (F.antitone hu) H)]

/-- The Herbrand ratio is nonnegative at nonnegative depths. -/
theorem herbrandRatio_nonneg (hu : 0 ≤ u) : 0 ≤ F.herbrandRatio H u := by
  rw [herbrandRatio_of_nonneg hu]
  exact div_nonneg (integral_nonneg hu fun _ _ ↦ by positivity) (by positivity)

/-- **The depth divided by the index bounds the Herbrand ratio**: at a nonnegative depth `u`,
`u / [G : G(u)·H] ≤ ψ_H(u) · [G : G(0)·H] / [G : G(u)·H]`. -/
theorem div_index_le_herbrandRatio (hu : 0 ≤ u) : u / (F u ⊔ H).index ≤ F.herbrandRatio H u := by
  by_cases hz : (F u ⊔ H).index = 0
  · rw [hz, Nat.cast_zero, div_zero]
    exact herbrandRatio_nonneg hu
  -- Up to `u`, `ψ_H` is the Herbrand function of `G(u)·H`, all of whose steps have finite index.
  have : (F u ⊔ H).FiniteIndex := ⟨hz⟩
  have (t : ℝ) : (F t ⊔ (F u ⊔ H)).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have : (F 0 ⊔ H).FiniteIndex := Subgroup.finiteIndex_of_le (sup_le_sup_right (F.antitone hu) H)
  have h0 : (1 : ℝ) ≤ (F 0 ⊔ H).index := by exact_mod_cast Subgroup.index_pos
  have hψ : u ≤ F.herbrandPsi H u := by
    rw [← eqOn_herbrandPsi_of_le_of_le_sup le_sup_right le_rfl (Set.self_mem_Iic (a := u))]
    exact le_herbrandPsi hu
  rw [herbrandRatio_def]
  gcongr
  exact hψ.trans (le_mul_of_one_le_right (hu.trans hψ) h0)

/-- The Herbrand ratio of the whole group is the depth. -/
@[simp]
theorem herbrandRatio_top : F.herbrandRatio ⊤ u = u := by
  simp [herbrandRatio_def]

private theorem intervalIntegrable_index_sup_of_nonneg [(F u ⊔ H).FiniteIndex] (hu : 0 ≤ u) :
    IntervalIntegrable (fun t ↦ ((F t ⊔ H).index : ℝ)) MeasureTheory.volume 0 u := by
  apply MonotoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hu]
  intro s _ t ht hst
  have : (F t ⊔ H).FiniteIndex := Subgroup.finiteIndex_of_le (sup_le_sup_right (F.antitone ht.2) H)
  exact Nat.cast_le.mpr (Subgroup.index_antitone (sup_le_sup_right (F.antitone hst) H))

-- Cross-multiply the monotonicity of the relative factor in the tower formula.
private theorem index_mul_index_le [(F u ⊔ A).FiniteIndex] (h : A ≤ B)
    {t : ℝ} (htu : t ≤ u) :
    ((F t ⊔ A).index : ℝ) * (F u ⊔ B).index ≤ (F t ⊔ B).index * ((F u ⊔ A).index : ℝ) := by
  have hr := Subgroup.relIndex_le_of_le_left (sup_le_sup_right (F.antitone htu) A)
    (L := B) (mt Subgroup.index_eq_zero_of_relIndex_eq_zero Subgroup.index_ne_zero)
  rw [← Subgroup.relIndex_mul_index_sup (F t) h, ← Subgroup.relIndex_mul_index_sup (F u) h]
  simp only [Nat.cast_mul]
  rw [mul_assoc, mul_left_comm ((F t ⊔ B).index : ℝ)]
  gcongr

/-- Enlarging the subgroup increases the Herbrand ratio at every depth. -/
theorem herbrandRatio_le_of_le (h : A ≤ B) (u : ℝ) [(F (max u 0) ⊔ A).FiniteIndex] :
    F.herbrandRatio A u ≤ F.herbrandRatio B u := by
  have hA (t : ℝ) (ht : t ≤ max u 0) : (F t ⊔ A).FiniteIndex :=
    Subgroup.finiteIndex_of_le (sup_le_sup_right (F.antitone ht) A)
  have := hA u (le_max_left _ _)
  have : (F u ⊔ B).FiniteIndex := Subgroup.finiteIndex_of_le (sup_le_sup_left h _)
  rcases le_total u 0 with hu | hu
  · have := hA 0 (le_max_right _ _)
    rw [herbrandRatio_def, herbrandRatio_def, herbrandPsi_of_nonpos hu,
      herbrandPsi_of_nonpos hu, div_le_div_iff₀ (by exact_mod_cast Subgroup.index_pos)
        (by exact_mod_cast Subgroup.index_pos), mul_assoc, mul_assoc]
    rw [mul_comm ((F 0 ⊔ A).index : ℝ), mul_comm ((F 0 ⊔ B).index : ℝ)]
    exact mul_le_mul_of_nonpos_left (index_mul_index_le h hu) hu
  rw [herbrandRatio_of_nonneg hu, herbrandRatio_of_nonneg hu,
    div_le_div_iff₀ (by exact_mod_cast Subgroup.index_pos) (by exact_mod_cast Subgroup.index_pos),
    ← integral_mul_const, ← integral_mul_const]
  refine integral_mono_on hu
    ((intervalIntegrable_index_sup_of_nonneg hu).mul_const _)
    ((intervalIntegrable_index_sup_of_nonneg hu).mul_const _) fun t ht ↦ ?_
  exact index_mul_index_le h ht.2

private theorem herbrandRatio_le_mul_of_le [(F u ⊔ A).FiniteIndex] (h : A ≤ B) (hu : 0 ≤ u) :
    F.herbrandRatio B u ≤ (F u ⊔ A).relIndex B * F.herbrandRatio A u := by
  have : (F u ⊔ B).FiniteIndex := Subgroup.finiteIndex_of_le (sup_le_sup_left h _)
  rw [herbrandRatio_of_nonneg hu, herbrandRatio_of_nonneg hu, ← mul_div_assoc,
    div_le_div_iff₀ (by exact_mod_cast Subgroup.index_pos) (by exact_mod_cast Subgroup.index_pos),
    mul_comm ((F u ⊔ A).relIndex B : ℝ), mul_assoc, ← Nat.cast_mul,
    Subgroup.relIndex_mul_index_sup (F u) h]
  refine mul_le_mul_of_nonneg_right (integral_mono_on hu
    (intervalIntegrable_index_sup_of_nonneg hu) (intervalIntegrable_index_sup_of_nonneg hu)
    fun t ht ↦ ?_) (by positivity)
  have : (F t ⊔ A).FiniteIndex := Subgroup.finiteIndex_of_le (sup_le_sup_right (F.antitone ht.2) A)
  exact Nat.cast_le.mpr (Subgroup.index_antitone (sup_le_sup_left h _))

/-- At nonnegative depths a finite relative index bounds the ratio for `B` in terms of
that for `A`, even when the subgroups are not nested. -/
theorem herbrandRatio_le_relIndex_mul [A.IsFiniteRelIndex B] (hu : 0 ≤ u) :
    F.herbrandRatio B u ≤ A.relIndex B * F.herbrandRatio A u := by
  have hnonneg : 0 ≤ F.herbrandRatio A u := herbrandRatio_nonneg hu
  by_cases hB : (F u ⊔ B).FiniteIndex
  · have hr : (A ⊓ B).relIndex B ≠ 0 := by
      rw [Subgroup.inf_relIndex_right]
      exact Subgroup.relIndex_ne_zero
    have := Subgroup.finiteIndex_sup_of_relIndex_ne_zero (F u) hr
    have : (F (max u 0) ⊔ A ⊓ B).FiniteIndex := by rwa [max_eq_left hu]
    refine (herbrandRatio_le_mul_of_le (A := A ⊓ B) inf_le_right hu).trans ?_
    refine (mul_le_mul_of_nonneg_left (herbrandRatio_le_of_le inf_le_left u)
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right ?_ hnonneg)
    rw [← Subgroup.inf_relIndex_right A B]
    exact Nat.cast_le.mpr (Subgroup.relIndex_le_of_le_left le_sup_right hr)
  rw [Subgroup.finiteIndex_iff, not_ne_iff] at hB
  have hz : F.herbrandRatio B u = 0 := by simp [herbrandRatio_def, hB]
  rw [hz]
  exact mul_nonneg (Nat.cast_nonneg _) hnonneg

/-- At nonnegative depths the relative index at the endpoint also bounds the ratio for
`B` in terms of that for `A`. -/
theorem herbrandRatio_le_sup_relIndex_mul [(F u ⊔ A).IsFiniteRelIndex B] (hu : 0 ≤ u) :
    F.herbrandRatio B u ≤ (F u ⊔ A).relIndex B * F.herbrandRatio A u := by
  have h := herbrandRatio_le_relIndex_mul (F := F) (A := F u ⊔ A) (B := B) hu
  simpa only [herbrandRatio_def, sup_left_idem, ← sup_assoc, sup_eq_left.mpr (F.antitone hu),
    eqOn_herbrandPsi_of_le_of_le_sup le_sup_right le_rfl (Set.self_mem_Iic (a := u))] using h

/-- Strict APF descends to every intermediate extension. -/
theorem IsStrictlyArithmeticallyProfinite.mono (ha : F.IsStrictlyArithmeticallyProfinite A)
    (h : A ≤ B) : F.IsStrictlyArithmeticallyProfinite B := by
  obtain ⟨hA, c, hc, hc'⟩ := ha
  refine isStrictlyArithmeticallyProfinite_iff.mpr ⟨c, hc, ?_⟩
  exact hc'.mono fun u hcu ↦ hcu.trans (herbrandRatio_le_of_le h u)

/-- Strict APF is invariant under finite extension at the top of the tower. -/
theorem isStrictlyArithmeticallyProfinite_iff_of_isFiniteRelIndex
    [A.IsFiniteRelIndex B] (h : A ≤ B) :
    F.IsStrictlyArithmeticallyProfinite A ↔ F.IsStrictlyArithmeticallyProfinite B := by
  refine ⟨fun ha ↦ ha.mono h, fun hb ↦ ?_⟩
  obtain ⟨c, hc, hc'⟩ := isStrictlyArithmeticallyProfinite_iff.mp hb
  have hd : (0 : ℝ) < A.relIndex B := by exact_mod_cast Subgroup.relIndex_pos
  refine isStrictlyArithmeticallyProfinite_iff.mpr ⟨_, div_pos hc hd, ?_⟩
  filter_upwards [hc', eventually_ge_atTop 0] with u hcu hu
  rw [div_le_iff₀ hd, mul_comm]
  exact hcu.trans (herbrandRatio_le_relIndex_mul hu)

variable (F H) in
/-- **A subgroup of finite index is strictly APF.** For the upper filtration of `G_K` this says
that every finite separable extension is strictly APF. -/
theorem isStrictlyArithmeticallyProfinite_of_finiteIndex [H.FiniteIndex] :
    F.IsStrictlyArithmeticallyProfinite H := by
  have := Subgroup.isFiniteRelIndex_top_iff.2 ‹H.FiniteIndex›
  -- The whole group is strictly APF, with Herbrand ratio `u`.
  refine (isStrictlyArithmeticallyProfinite_iff_of_isFiniteRelIndex le_top).2
    (isStrictlyArithmeticallyProfinite_iff.2 ⟨1, one_pos, ?_⟩)
  filter_upwards [eventually_ge_atTop 1] with u hu
  simpa using hu

/-- Restricting to `B` multiplies the ratio at corresponding depths by the normalized
index for `B`. No finiteness assumption on the steps for `A` is needed. -/
@[simp]
theorem herbrandRatio_restrict_herbrandPsi [∀ t, (F t ⊔ B).FiniteIndex]
    (h : A ≤ B) (u : ℝ) :
    (F.restrict B).herbrandRatio (A.subgroupOf B) (F.herbrandPsi B u) =
      F.herbrandRatio A u * ((F u ⊔ B).index / ((F 0 ⊔ B).index : ℝ)) := by
  have h0 := F.index_sup_eq_mul_index_restrict_sup h 0
  rw [herbrandPsi_zero] at h0
  have hu := F.index_sup_eq_mul_index_restrict_sup h u
  by_cases hz : (F u ⊔ A).index = 0
  · have hr := (mul_eq_zero.mp (hu.symm.trans hz)).resolve_left Subgroup.index_ne_zero
    simp only [herbrandRatio_def, hz, hr, Nat.cast_zero, div_zero, zero_mul]
  -- Enlarge A inside B without changing either Herbrand function up to the given depth.
  have : (F u ⊔ A).FiniteIndex := ⟨hz⟩
  let C := (F u ⊔ A) ⊓ B
  have hAC : A ≤ C := le_inf le_sup_right h
  have hCB : C ≤ B := inf_le_right
  have hC (t : ℝ) : (F t ⊔ C).FiniteIndex := by
    apply Subgroup.finiteIndex_sup_of_relIndex_ne_zero (F t) (B := B)
    rw [Subgroup.inf_relIndex_right]
    exact mt Subgroup.index_eq_zero_of_relIndex_eq_zero hz
  have hsub : C.subgroupOf B ≤ F.restrict B (F.herbrandPsi B u) ⊔ A.subgroupOf B := by
    unfold C
    rw [restrict_herbrandPsi, sup_comm (F u) A, Subgroup.sup_inf_assoc_of_le_of_normal _ h,
      Subgroup.subgroupOf_sup h inf_le_right, Subgroup.inf_subgroupOf_right, sup_comm]
  have hψ := eqOn_herbrandPsi_of_le_of_le_sup (Subgroup.subgroupOf_mono B hAC) hsub
    Set.self_mem_Iic
  rw [herbrandRatio_def, herbrandRatio_def, ← hψ, F.herbrandPsi_restrict_herbrandPsi hCB,
    eqOn_herbrandPsi_of_le_of_le_sup hAC (show C ≤ F u ⊔ A from inf_le_left) Set.self_mem_Iic,
    h0, hu, Nat.cast_mul, Nat.cast_mul]
  have hB (t : ℝ) : ((F t ⊔ B).index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero
  have := hB 0
  have := hB u
  field_simp

/-- Strict APF passes to the restricted filtration whenever the base has finite step indices. -/
theorem IsStrictlyArithmeticallyProfinite.restrict [∀ t, (F t ⊔ B).FiniteIndex]
    (ha : F.IsStrictlyArithmeticallyProfinite A) (h : A ≤ B) :
    (F.restrict B).IsStrictlyArithmeticallyProfinite (A.subgroupOf B) := by
  obtain ⟨c, hc, hc'⟩ := isStrictlyArithmeticallyProfinite_iff.mp ha
  have hmap : map (F.herbrandPsi B) atTop = atTop := by
    rw [← coe_herbrandPsiOrderIso, OrderIso.map_atTop]
  have h0 : (0 : ℝ) < (F 0 ⊔ B).index := by exact_mod_cast Subgroup.index_pos
  refine isStrictlyArithmeticallyProfinite_iff.mpr ⟨c, hc, ?_⟩
  rw [← hmap, eventually_map]
  filter_upwards [hc', eventually_ge_atTop 0] with u hcu hu
  rw [herbrandRatio_restrict_herbrandPsi h]
  exact hcu.trans (le_mul_of_one_le_right (hc.le.trans hcu)
    ((one_le_div h0).mpr (Nat.cast_le.mpr (monotone_index_sup hu))))

/-- Strict APF is unchanged on passing to the restricted filtration on a finite-index
subgroup. The depth on `B` is measured by its own upper numbering. -/
theorem isStrictlyArithmeticallyProfinite_iff_restrict [B.FiniteIndex] :
    F.IsStrictlyArithmeticallyProfinite A ↔
      (F.restrict B).IsStrictlyArithmeticallyProfinite (A.subgroupOf B) := by
  have : (A ⊓ B).IsFiniteRelIndex A :=
    (inferInstance : A.IsFiniteRelIndex A).inf Subgroup.isFiniteRelIndex_of_finiteIndex
  rw [← isStrictlyArithmeticallyProfinite_iff_of_isFiniteRelIndex
    (inf_le_left : A ⊓ B ≤ A), ← Subgroup.inf_subgroupOf_right A B]
  have h : A ⊓ B ≤ B := inf_le_right
  refine ⟨fun ha ↦ ha.restrict h, ?_⟩
  rw [isStrictlyArithmeticallyProfinite_iff, isStrictlyArithmeticallyProfinite_iff]
  rintro ⟨c, hc, hc'⟩
  have hmap : map (F.herbrandPsi B) atTop = atTop := by
    rw [← coe_herbrandPsiOrderIso, OrderIso.map_atTop]
  have h0 : (0 : ℝ) < (F 0 ⊔ B).index := by exact_mod_cast Subgroup.index_pos
  have hd : (0 : ℝ) < B.index := by exact_mod_cast Subgroup.index_pos
  refine ⟨_, div_pos hc (div_pos hd h0), ?_⟩
  rw [← hmap, eventually_map] at hc'
  filter_upwards [hc'] with u hcu
  rw [herbrandRatio_restrict_herbrandPsi h] at hcu
  rw [div_le_iff₀ (div_pos hd h0)]
  have hu : (0 : ℝ) < (F u ⊔ B).index := by exact_mod_cast Subgroup.index_pos
  exact hcu.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Subgroup.index_antitone le_sup_right)) h0.le)
    (nonneg_of_mul_nonneg_left (hc.le.trans hcu) (div_pos hu h0)))

end TauCeti.GroupFiltration
