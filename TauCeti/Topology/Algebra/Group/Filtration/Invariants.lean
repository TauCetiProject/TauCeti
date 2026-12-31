/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Filtration.Ratio

/-!
# Wintenberger's invariants `i` and `c` and elementary subgroups

Let `F` be a filtration of a group `G` and `H` a subgroup. The subgroups `G(u)·H = F u ⊔ H`
decrease with `u`. Following Wintenberger, the **first jump** `i(H)` is the supremum of the depths
`u` with `G(u)·H = G`: below it `G(u)·H` is the whole group, above it `G(u)·H` is proper. The
invariant `c(H)` is the infimum, over the depths `u > i(H)`, of the Herbrand ratio
`ψ_H(u) [G : G(0)·H] / [G : G(u)·H]` whose eventual positivity defines strict APF. For the
fixing subgroup `G_L` of an extension `L / K` of local fields, with the upper filtration of `G_K`,
these are Wintenberger's `i(L/K)` and `c(L/K)`. The real number `i(H)` is meaningful when some
`G(u)·H` is the whole group and some is not; otherwise `sSup` returns its junk value `0`.

When `i(H) > 0`, the subgroup `H` is strictly APF exactly when `c(H) > 0`
(`isStrictlyArithmeticallyProfinite_iff_infHerbrandRatio_pos`): on a bounded interval above
`i(H)`, the ratio is bounded below by `i(H) / [G : G(u)·H]`, because `ψ_H(u) ≥ u`. Both invariants
decrease when `H` shrinks, which for a tower `K ⊆ M ⊆ N` gives `i(N/K) ≤ i(M/K)` and
`c(N/K) ≤ c(M/K)`.

A subgroup `H ≠ G` is **elementary of level `i > 0`** when `G(i)·H = G` and `G(v) ≤ H` for every
`v > i`, so that `u ↦ G(u)·H` jumps once, from `G` to `H`, at `i`. For the fixing subgroup of a
finite extension these are Wintenberger's elementary extensions, the steps of the elementary tower
of an APF extension. An elementary subgroup has first jump `i`; if its index `n` is finite, its
Herbrand function is `ψ_H(u) = i + n (u - i)` for `u ≥ i`, and `c(H) = i / n`.

## Main definitions

* `TauCeti.GroupFiltration.firstJump`: Wintenberger's `i(H)`, the supremum of the depths `u` with
  `G(u)·H = G`.
* `TauCeti.GroupFiltration.infHerbrandRatio`: Wintenberger's `c(H)`, the infimum of the Herbrand
  ratio over the depths above `i(H)`.
* `TauCeti.GroupFiltration.IsElementary`: `H` is elementary of level `i`.

## Main results

* `TauCeti.GroupFiltration.sup_eq_top_of_lt_firstJump`,
  `TauCeti.GroupFiltration.le_firstJump`, `TauCeti.GroupFiltration.firstJump_eq_of_forall`:
  `G(u)·H = G` below `i(H)` and not above it, and this characterizes `i(H)`.
* `TauCeti.GroupFiltration.herbrandPsi_of_le_firstJump`: `ψ_H(u) = u` for `u ≤ i(H)`.
* `TauCeti.GroupFiltration.isStrictlyArithmeticallyProfinite_iff_infHerbrandRatio_pos`: when
  `i(H) > 0`, `H` is strictly APF exactly when `c(H) > 0`.
* `TauCeti.GroupFiltration.firstJump_le_firstJump`,
  `TauCeti.GroupFiltration.infHerbrandRatio_le_infHerbrandRatio`: `i` and `c` are monotone in `H`.
* `TauCeti.GroupFiltration.IsElementary.firstJump_eq`,
  `TauCeti.GroupFiltration.IsElementary.herbrandPsi_of_ge`,
  `TauCeti.GroupFiltration.IsElementary.infHerbrandRatio_eq`: an elementary subgroup of level `i`
  and finite index `n` has `i(H) = i`, `ψ_H(u) = i + n (u - i)` for `u ≥ i`, and `c(H) = i / n`.

## References

* J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de corps locaux;
  applications*, Ann. Sci. ÉNS (4) **16** (1983), 59–89, §§1.2–1.4.
-/

public section

open Filter Set

namespace TauCeti.GroupFiltration

variable {G : Type*} [Group G] [TopologicalSpace G] (F : GroupFiltration G) (H : Subgroup G)

/-- Wintenberger's invariant `i(H)`: the supremum of the depths `u` at which `G(u)·H` is the whole
group. It is meaningful when some `G(u)·H` is the whole group and some is not
(`TauCeti.GroupFiltration.firstJump_eq_of_forall`); otherwise it takes the junk value `0`. -/
noncomputable def firstJump : ℝ :=
  sSup {u | F u ⊔ H = ⊤}

/-- Wintenberger's invariant `c(H)`: the infimum of the Herbrand ratio `herbrandRatio` over the
depths above the first jump `i(H)`. When `i(H) > 0`, it is positive exactly when `H` is strictly
APF (`TauCeti.GroupFiltration.isStrictlyArithmeticallyProfinite_iff_infHerbrandRatio_pos`). -/
noncomputable def infHerbrandRatio : ℝ :=
  ⨅ u : Ioi (F.firstJump H), F.herbrandRatio H u

/-- A subgroup `H ≠ G` is **elementary of level `i > 0`** when `G(i)·H = G` and `G(v) ≤ H` for every
`v > i`: the subgroups `G(u)·H` jump once, from `G` to `H`, at `i`. For the fixing subgroup of a
finite extension of local fields this is Wintenberger's elementary extension of level `i`. -/
structure IsElementary (i : ℝ) : Prop where
  /-- An elementary subgroup is proper. -/
  ne_top : H ≠ ⊤
  /-- The level of an elementary subgroup is positive. -/
  pos : 0 < i
  /-- At its level, an elementary subgroup still generates the whole group with the step. -/
  sup_eq_top : F i ⊔ H = ⊤
  /-- Above its level, the steps lie in the elementary subgroup. -/
  le_of_lt ⦃v : ℝ⦄ : i < v → F v ≤ H

variable {F H} {A B : Subgroup G} {a b u v i : ℝ}

/-- Unfolding `TauCeti.GroupFiltration.firstJump`. -/
theorem firstJump_def : F.firstJump H = sSup {u | F u ⊔ H = ⊤} :=
  (rfl)

/-- Unfolding `TauCeti.GroupFiltration.infHerbrandRatio`. -/
theorem infHerbrandRatio_def :
    F.infHerbrandRatio H = ⨅ u : Ioi (F.firstJump H), F.herbrandRatio H u :=
  (rfl)

/-- If `G(u)·H` is the whole group, so is every earlier `G(v)·H`. -/
theorem sup_eq_top_of_le (h : F u ⊔ H = ⊤) (hvu : v ≤ u) : F v ⊔ H = ⊤ :=
  top_unique (h ▸ sup_le_sup_right (F.antitone hvu) H)

/-- A depth at which `G(b)·H` is proper bounds the depths at which `G(u)·H` is the whole group. -/
theorem bddAbove_setOf_sup_eq_top (hb : F b ⊔ H ≠ ⊤) : BddAbove {u | F u ⊔ H = ⊤} :=
  ⟨b, fun _ hu ↦ le_of_not_gt fun hbu ↦ hb (sup_eq_top_of_le hu hbu.le)⟩

/-- **Below the first jump, `G(u)·H` is the whole group**, as soon as this happens at some
depth. -/
theorem sup_eq_top_of_lt_firstJump (ha : F a ⊔ H = ⊤) (hu : u < F.firstJump H) :
    F u ⊔ H = ⊤ := by
  obtain ⟨v, hv, huv⟩ : ∃ v ∈ {u | F u ⊔ H = ⊤}, u < v := by
    by_cases hb : BddAbove {u | F u ⊔ H = ⊤}
    · exact exists_lt_of_lt_csSup ⟨a, ha⟩ hu
    · exact not_bddAbove_iff.1 hb u
  exact sup_eq_top_of_le hv huv.le

/-- **A depth at which `G(u)·H` is the whole group is at most the first jump**, as soon as
`G(b)·H` is proper at some depth `b`. -/
theorem le_firstJump (hb : F b ⊔ H ≠ ⊤) (hu : F u ⊔ H = ⊤) : u ≤ F.firstJump H :=
  le_csSup (bddAbove_setOf_sup_eq_top hb) hu

/-- **Above the first jump, `G(u)·H` is proper**, as soon as this happens at some depth. -/
theorem sup_ne_top_of_firstJump_lt (hb : F b ⊔ H ≠ ⊤) (hu : F.firstJump H < u) :
    F u ⊔ H ≠ ⊤ :=
  fun h ↦ hu.not_ge (le_firstJump hb h)

/-- **A depth at which `G(u)·H` is proper is at least the first jump**, as soon as `G(a)·H` is the
whole group at some depth `a`. -/
theorem firstJump_le (ha : F a ⊔ H = ⊤) (hu : F u ⊔ H ≠ ⊤) : F.firstJump H ≤ u :=
  le_of_not_gt fun h ↦ hu (sup_eq_top_of_lt_firstJump ha h)

/-- A nonzero first jump is not the junk value: some `G(a)·H` is the whole group. -/
theorem exists_sup_eq_top_of_firstJump_ne_zero (h : F.firstJump H ≠ 0) :
    ∃ a, F a ⊔ H = ⊤ := by
  by_contra! h'
  exact h (by rw [firstJump_def, eq_empty_of_forall_notMem (s := {u | F u ⊔ H = ⊤}) h',
    Real.sSup_empty])

/-- A nonzero first jump is not the junk value: some `G(b)·H` is proper. -/
theorem exists_sup_ne_top_of_firstJump_ne_zero (h : F.firstJump H ≠ 0) :
    ∃ b, F b ⊔ H ≠ ⊤ := by
  by_contra! h'
  exact h (by rw [firstJump_def, eq_univ_of_forall (s := {u | F u ⊔ H = ⊤}) h',
    Real.sSup_univ])

/-- **The first jump is characterized** by `G(u)·H = G` for `u < i` and `G(u)·H ≠ G` for
`u > i`. -/
theorem firstJump_eq_of_forall (h₁ : ∀ u < i, F u ⊔ H = ⊤) (h₂ : ∀ u > i, F u ⊔ H ≠ ⊤) :
    F.firstJump H = i := by
  have hb : F (i + 1) ⊔ H ≠ ⊤ := h₂ _ (lt_add_one i)
  refine le_antisymm (csSup_le ⟨i - 1, h₁ _ (sub_one_lt i)⟩ fun u hu ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun u hu ↦ le_firstJump hb (h₁ u hu))
  exact le_of_not_gt fun hiu ↦ h₂ u hiu hu

/-- **The first jump decreases when the subgroup shrinks**: for `A ≤ B`, `i(A) ≤ i(B)`, as soon as
`i(A)` and `i(B)` are not junk values. For fixing subgroups of a tower `K ⊆ M ⊆ N` this is
`i(N/K) ≤ i(M/K)`. -/
theorem firstJump_le_firstJump (h : A ≤ B) (ha : F a ⊔ A = ⊤) (hb : F b ⊔ B ≠ ⊤) :
    F.firstJump A ≤ F.firstJump B :=
  csSup_le_csSup (bddAbove_setOf_sup_eq_top hb) ⟨a, ha⟩
    fun _ hu ↦ top_unique (hu ▸ sup_le_sup_left h _)

/-- **`ψ_H` is the identity up to a depth at which `G(v)·H` is the whole group**: there `ψ_H`
agrees with `ψ_G = id`. -/
theorem herbrandPsi_of_sup_eq_top (hv : F v ⊔ H = ⊤) (hu : u ≤ v) : F.herbrandPsi H u = u := by
  rw [← eqOn_herbrandPsi_of_le_of_le_sup le_top hv.ge hu, herbrandPsi_top, id]

/-- **`ψ_H` is the identity up to the first jump**, including at the first jump itself, where
`G(u)·H` may already be proper. -/
theorem herbrandPsi_of_le_firstJump (hu : u ≤ F.firstJump H) : F.herbrandPsi H u = u := by
  rcases le_or_gt u 0 with hu0 | hu0
  · exact herbrandPsi_of_nonpos hu0
  obtain ⟨a, ha⟩ := exists_sup_eq_top_of_firstJump_ne_zero (hu0.trans_le hu).ne'
  have h0 : F 0 ⊔ H = ⊤ := sup_eq_top_of_lt_firstJump ha (hu0.trans_le hu)
  have h : EqOn (fun t ↦ ((F t ⊔ H).index : ℝ)) (fun _ ↦ 1) (Ioo 0 u) := fun t ht ↦ by
    simp [Subgroup.index_eq_one.mpr (sup_eq_top_of_lt_firstJump ha (ht.2.trans_le hu))]
  rw [herbrandPsi_of_nonneg hu0.le, h0, Subgroup.index_top, Nat.cast_one, div_one,
    intervalIntegral.integral_of_le hu0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h]
  simp [hu0.le]

/-- **The Herbrand ratio is bounded below on every half-line `(a, ∞)`**: by `0` at nonnegative
depths, and by `a [G : G(0)·H]` at negative ones. -/
theorem bddBelow_herbrandRatio_Ioi (a : ℝ) : BddBelow (F.herbrandRatio H '' Ioi a) := by
  refine ⟨min 0 (a * (F 0 ⊔ H).index), ?_⟩
  rintro _ ⟨u, hau, rfl⟩
  rcases le_total 0 u with hu | hu
  · exact (min_le_left _ _).trans (herbrandRatio_nonneg hu)
  refine (min_le_right _ _).trans ?_
  have hI0 : (0 : ℝ) ≤ (F 0 ⊔ H).index := Nat.cast_nonneg _
  have ha : a * (F 0 ⊔ H).index ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mem_Ioi.1 hau |>.le.trans hu) hI0
  rw [herbrandRatio_def, herbrandPsi_of_nonpos hu]
  rcases Nat.eq_zero_or_pos (F u ⊔ H).index with hz | hp
  · simpa [hz] using ha
  have hIu : (1 : ℝ) ≤ (F u ⊔ H).index := by exact_mod_cast hp
  rw [le_div_iff₀ (zero_lt_one.trans_le hIu)]
  nlinarith [mem_Ioi.1 hau]

/-- `c(H)` is at most the Herbrand ratio at every depth above the first jump. -/
theorem infHerbrandRatio_le (hu : F.firstJump H < u) : F.infHerbrandRatio H ≤ F.herbrandRatio H u :=
  ciInf_le (image_eq_range _ _ ▸ bddBelow_herbrandRatio_Ioi _) ⟨u, hu⟩

/-- **`c(H)` is the greatest lower bound of the Herbrand ratio above the first jump.** -/
theorem le_infHerbrandRatio_iff {c : ℝ} :
    c ≤ F.infHerbrandRatio H ↔ ∀ u, F.firstJump H < u → c ≤ F.herbrandRatio H u := by
  have : Nonempty (Ioi (F.firstJump H)) := nonempty_Ioi.to_subtype
  exact ⟨fun h u hu ↦ h.trans (infHerbrandRatio_le hu), fun h ↦ le_ciInf fun u ↦ h u u.property⟩

/-- **Strict APF through `c(H)`** (Wintenberger 1983, §1.2.1). When the first jump `i(H)` is
positive, `H` is strictly APF exactly when `c(H) > 0`. -/
theorem isStrictlyArithmeticallyProfinite_iff_infHerbrandRatio_pos (hi : 0 < F.firstJump H) :
    F.IsStrictlyArithmeticallyProfinite H ↔ 0 < F.infHerbrandRatio H := by
  refine ⟨fun hs ↦ ?_, fun hc ↦ isStrictlyArithmeticallyProfinite_iff.mpr ⟨_, hc, ?_⟩⟩
  swap
  · filter_upwards [eventually_gt_atTop (F.firstJump H)] with u hu using infHerbrandRatio_le hu
  have := hs.finiteIndex_sup
  obtain ⟨c, hc, hcU⟩ := isStrictlyArithmeticallyProfinite_iff.mp hs
  obtain ⟨U, hU⟩ := eventually_atTop.mp hcU
  obtain ⟨a, ha⟩ := exists_sup_eq_top_of_firstJump_ne_zero hi.ne'
  have h0 : F 0 ⊔ H = ⊤ := sup_eq_top_of_lt_firstJump ha hi
  have hIU : (0 : ℝ) < (F U ⊔ H).index := by exact_mod_cast Subgroup.index_pos
  -- On `(i(H), U]` the ratio is at least `i(H) / [G : G(U)·H]`, and from `U` on at least `c`.
  refine (lt_min hc (div_pos hi hIU)).trans_le (le_infHerbrandRatio_iff.mpr fun u hu ↦ ?_)
  rcases le_total U u with hUu | huU
  · exact (min_le_left _ _).trans (hU u hUu)
  have hu0 : 0 ≤ u := hi.le.trans hu.le
  have hIu : (0 : ℝ) < (F u ⊔ H).index := by exact_mod_cast Subgroup.index_pos
  rw [herbrandRatio_def, h0, Subgroup.index_top, Nat.cast_one, mul_one]
  calc min c (F.firstJump H / (F U ⊔ H).index) ≤ F.firstJump H / (F U ⊔ H).index :=
        min_le_right _ _
    _ ≤ u / (F u ⊔ H).index :=
        div_le_div₀ hu0 hu.le hIu (by exact_mod_cast monotone_index_sup huU)
    _ ≤ F.herbrandPsi H u / (F u ⊔ H).index :=
        div_le_div_of_nonneg_right (le_herbrandPsi hu0) hIu.le

/-- **`c(H)` decreases when the subgroup shrinks**: for `A ≤ B` with every `G(t)·A` of finite
index, `c(A) ≤ c(B)`, as soon as `i(A)` and `i(B)` are not junk values. For fixing subgroups of a
tower `K ⊆ M ⊆ N` this is `c(N/K) ≤ c(M/K)`. -/
theorem infHerbrandRatio_le_infHerbrandRatio [∀ t, (F t ⊔ A).FiniteIndex] (h : A ≤ B)
    (ha : F a ⊔ A = ⊤) (hb : F b ⊔ B ≠ ⊤) :
    F.infHerbrandRatio A ≤ F.infHerbrandRatio B :=
  le_infHerbrandRatio_iff.mpr fun u hu ↦
    (infHerbrandRatio_le ((firstJump_le_firstJump h ha hb).trans_lt hu)).trans
      (herbrandRatio_le_of_le h u)

namespace IsElementary

variable (hH : F.IsElementary H i)
include hH

/-- Up to its level, an elementary subgroup generates the whole group with each step. -/
theorem sup_eq_top_of_le (hu : u ≤ i) : F u ⊔ H = ⊤ :=
  GroupFiltration.sup_eq_top_of_le hH.sup_eq_top hu

/-- Above its level, an elementary subgroup absorbs each step. -/
theorem sup_eq_of_lt (hu : i < u) : F u ⊔ H = H :=
  sup_eq_right.mpr (hH.le_of_lt hu)

/-- **The first jump of an elementary subgroup is its level.** In particular the level is
determined by the subgroup. -/
theorem firstJump_eq : F.firstJump H = i :=
  firstJump_eq_of_forall (fun _ hu ↦ hH.sup_eq_top_of_le hu.le)
    fun _ hu ↦ (hH.sup_eq_of_lt hu).trans_ne hH.ne_top

/-- **The Herbrand function of an elementary subgroup is the identity up to its level.** -/
theorem herbrandPsi_of_le (hu : u ≤ i) : F.herbrandPsi H u = u :=
  herbrandPsi_of_sup_eq_top hH.sup_eq_top hu

/-- **The Herbrand function of an elementary subgroup of finite index `n` has slope `n` above its
level**: `ψ_H(u) = i + n (u - i)` for `u ≥ i`. -/
theorem herbrandPsi_of_ge [H.FiniteIndex] (hu : i ≤ u) :
    F.herbrandPsi H u = i + H.index * (u - i) := by
  have h := herbrandPsi_sub_herbrandPsi_of_forall_eq (F := F) (H := H) hH.pos.le hu
    fun t ht _ ↦ congrArg Subgroup.index (hH.sup_eq_of_lt ht)
  rw [hH.herbrandPsi_of_le le_rfl, hH.sup_eq_top_of_le hH.pos.le, Subgroup.index_top,
    Nat.cast_one, div_one] at h
  linarith

/-- **The Herbrand ratio of an elementary subgroup of finite index `n`** is `u - i + i / n` above
its level `i`. -/
theorem herbrandRatio_of_lt [H.FiniteIndex] (hu : i < u) :
    F.herbrandRatio H u = u - i + i / H.index := by
  have hn : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero
  rw [herbrandRatio_def, hH.herbrandPsi_of_ge hu.le, hH.sup_eq_top_of_le hH.pos.le,
    hH.sup_eq_of_lt hu, Subgroup.index_top, Nat.cast_one, mul_one]
  field_simp
  ring

/-- **`c(H) = i / n` for an elementary subgroup of level `i` and finite index `n`.** -/
theorem infHerbrandRatio_eq [H.FiniteIndex] : F.infHerbrandRatio H = i / H.index := by
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (le_infHerbrandRatio_iff.mpr fun u hu ↦ ?_)
  · have hlt : F.firstJump H < i + ε / 2 := by rw [hH.firstJump_eq]; linarith
    calc F.infHerbrandRatio H ≤ F.herbrandRatio H (i + ε / 2) := infHerbrandRatio_le hlt
      _ = ε / 2 + i / H.index := by
          rw [hH.herbrandRatio_of_lt (by linarith)]
          ring
      _ < i / H.index + ε := by linarith
  · rw [hH.firstJump_eq] at hu
    rw [hH.herbrandRatio_of_lt hu]
    linarith

end IsElementary

end TauCeti.GroupFiltration
