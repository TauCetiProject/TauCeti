/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import TauCeti.Topology.Algebra.Group.Filtration.Ratio

/-!
# The first jump and Wintenberger's constant of a subgroup of a filtered group

Let `F` be a filtration of a group `G` and `H` a subgroup. The subgroups `G(u)·H = F u ⊔ H`
decrease in `u`, and the **first jump** of `H` is the supremum

`i(H) = sup {u : G(u)·H = G}`

in the extended reals. Below it `G(u)·H` is the whole group, above it `G(u)·H` is proper. It is
`⊤` exactly when every `G(u)·H` is the whole group, and `⊥` exactly when none is. On the Herbrand
function this says that `ψ_H` is the identity up to `i(H)`.

When `H` has a first jump `i(H)` that is a positive real number, **Wintenberger's constant** of `H`
is the infimum

`c(H) = inf_{u > i(H)} ψ_H(u) · [G : G(0)·H] / [G : G(u)·H]`

of the Herbrand ratios above the first jump. Then `H` is strictly arithmetically profinite exactly
when `c(H) > 0`: the strict APF condition bounds the ratio below at large depths, and between
`i(H)` and a large depth `U` the ratio is at least `i(H) / [G : G(U)·H]`, because `ψ_H(u) ≥ u`.

For the upper filtration of the absolute Galois group `G_K` of a complete discretely valued field
`K` and `H = G_L`, the fixing subgroup of a separable algebraic extension `L / K`, these are
Wintenberger's invariants `i(L / K)` and `c(L / K)`, the latter when `i(L / K)` is a positive real
number. Both increase with the subgroup: for a tower `K ⊆ M ⊆ N`, `i(N / K) ≤ i(M / K)`, and
`c(N / K) ≤ c(M / K)` when `i(N / K) ≥ 0` and `i(M / K) ≠ ⊤`, i.e. `M ≠ K`.

## Main definitions

* `TauCeti.GroupFiltration.firstJump F H`: the first jump `i(H) = sup {u : G(u)·H = G}`, in
  `EReal`.
* `TauCeti.GroupFiltration.wintenbergerConstant F H`: Wintenberger's constant `c(H)`, the infimum of
  the Herbrand ratios at real depths above the first jump. It takes the junk value `0` when
  `i(H) = ⊤`, e.g. for `H = G`.

## Main results

* `TauCeti.GroupFiltration.sup_eq_top_of_lt_firstJump`,
  `TauCeti.GroupFiltration.sup_ne_top_of_firstJump_lt`: `G(u)·H` is the whole group below the first
  jump and proper above it; `TauCeti.GroupFiltration.lt_firstJump_iff` and
  `TauCeti.GroupFiltration.firstJump_lt_iff` characterize the first jump.
* `TauCeti.GroupFiltration.herbrandPsi_eq_self_of_le_firstJump`: `ψ_H` is the identity up to the
  first jump.
* `TauCeti.GroupFiltration.firstJump_mono`: the first jump increases with the subgroup.
* `TauCeti.GroupFiltration.wintenbergerConstant_mono`: Wintenberger's constant increases with the
  subgroup `A ≤ B` when `0 ≤ i(A)` and `i(B) ≠ ⊤`.
* `TauCeti.GroupFiltration.isStrictlyArithmeticallyProfinite_iff_wintenbergerConstant_pos`: when the
  first jump is a positive real number, `H` is strictly APF exactly when `c(H) > 0`.

## References

* J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de corps locaux;
  applications*, Ann. Sci. ÉNS (4) **16** (1983), 59–89, §1.2.1.
-/

public section

open Filter

namespace TauCeti.GroupFiltration

variable {G : Type*} [Group G] [TopologicalSpace G] (F : GroupFiltration G) (H : Subgroup G)

/-! ### The first jump -/

/-- The **first jump** `i(H) = sup {u : G(u)·H = G}` of a subgroup `H` for a filtration `F`, in
the extended reals. Below it `G(u)·H` is the whole group and above it `G(u)·H` is proper
(`sup_eq_top_of_lt_firstJump`, `sup_ne_top_of_firstJump_lt`). For the upper filtration of `G_K`
and `H = G_L` this is Wintenberger's invariant `i(L / K)`. -/
noncomputable def firstJump : EReal :=
  ⨆ u ∈ {u : ℝ | F u ⊔ H = ⊤}, (u : EReal)

variable {F H} {A B : Subgroup G} {u : ℝ}

/-- Unfolding `TauCeti.GroupFiltration.firstJump`. -/
theorem firstJump_def : F.firstJump H = ⨆ u ∈ {u : ℝ | F u ⊔ H = ⊤}, (u : EReal) :=
  (rfl)

/-- Every depth at which `G(u)·H` is the whole group is at most the first jump. -/
theorem le_firstJump_of_sup_eq_top (h : F u ⊔ H = ⊤) : (u : EReal) ≤ F.firstJump H :=
  le_iSup₂ (f := fun (v : ℝ) (_ : v ∈ {v : ℝ | F v ⊔ H = ⊤}) ↦ (v : EReal)) u h

/-- **The first jump is at most every depth at which `G(u)·H` is proper.** -/
theorem firstJump_le_of_sup_ne_top (h : F u ⊔ H ≠ ⊤) : F.firstJump H ≤ u := by
  -- The depths at which `G(v)·H` is the whole group form a lower set, as the steps decrease.
  refine iSup₂_le fun v hv ↦ EReal.coe_le_coe_iff.2 (le_of_not_gt fun huv ↦ h ?_)
  exact top_le_iff.1 (hv.symm.trans_le (sup_le_sup_right (F.antitone huv.le) H))

/-- **A depth lies below the first jump** exactly when some larger depth has `G(v)·H = G`. -/
theorem lt_firstJump_iff : (u : EReal) < F.firstJump H ↔ ∃ v, u < v ∧ F v ⊔ H = ⊤ := by
  rw [firstJump_def, lt_biSup_iff]
  exact exists_congr fun v ↦ by rw [EReal.coe_lt_coe_iff, Set.mem_ofPred_eq, and_comm]

/-- **A depth lies above the first jump** exactly when some smaller depth has `G(v)·H` proper. -/
theorem firstJump_lt_iff : F.firstJump H < u ↔ ∃ v < u, F v ⊔ H ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hvu, hv⟩ ↦
    (firstJump_le_of_sup_ne_top hv).trans_lt (EReal.coe_lt_coe_iff.2 hvu)⟩
  obtain ⟨v, hiv, hvu⟩ := EReal.lt_iff_exists_real_btwn.1 h
  exact ⟨v, EReal.coe_lt_coe_iff.1 hvu, fun hv ↦ (le_firstJump_of_sup_eq_top hv).not_gt hiv⟩

/-- **Below the first jump `G(u)·H` is the whole group.** -/
theorem sup_eq_top_of_lt_firstJump (hu : (u : EReal) < F.firstJump H) : F u ⊔ H = ⊤ := by
  obtain ⟨v, huv, hv⟩ := lt_firstJump_iff.1 hu
  exact top_le_iff.1 (hv.symm.trans_le (sup_le_sup_right (F.antitone huv.le) H))

/-- **Above the first jump `G(u)·H` is proper.** -/
theorem sup_ne_top_of_firstJump_lt (hu : F.firstJump H < u) : F u ⊔ H ≠ ⊤ :=
  fun h ↦ (le_firstJump_of_sup_eq_top h).not_gt hu

/-- The first jump is `⊤` exactly when every `G(u)·H` is the whole group. -/
theorem firstJump_eq_top_iff : F.firstJump H = ⊤ ↔ ∀ u, F u ⊔ H = ⊤ := by
  refine ⟨fun h u ↦ sup_eq_top_of_lt_firstJump (h ▸ EReal.coe_lt_top u), fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨v, hv, -⟩ := EReal.exists_between_coe_real (Ne.lt_top hne)
  exact (le_firstJump_of_sup_eq_top (h v)).not_gt hv

/-- The first jump is `⊥` exactly when no `G(u)·H` is the whole group. -/
theorem firstJump_eq_bot_iff : F.firstJump H = ⊥ ↔ ∀ u, F u ⊔ H ≠ ⊤ := by
  refine ⟨fun h u hu ↦ (EReal.bot_lt_coe u).not_ge (h ▸ le_firstJump_of_sup_eq_top hu),
    fun h ↦ ?_⟩
  rw [firstJump_def]
  exact iSup₂_eq_bot.2 fun u hu ↦ absurd hu (h u)

/-- The first jump of the whole group is `⊤`. -/
@[simp]
theorem firstJump_top : F.firstJump ⊤ = ⊤ :=
  firstJump_eq_top_iff.2 fun _ ↦ sup_top_eq _

/-- **The first jump increases with the subgroup**: for fixing subgroups `G_N ≤ G_M` of a tower
`K ⊆ M ⊆ N`, `i(N / K) ≤ i(M / K)`. -/
theorem firstJump_mono (h : A ≤ B) : F.firstJump A ≤ F.firstJump B :=
  iSup₂_le fun _ hu ↦ le_firstJump_of_sup_eq_top
    (top_le_iff.1 (hu.symm.trans_le (sup_le_sup_left h _)))

/-- **`ψ_H` is the identity up to the first jump**: `ψ_H(u) = u` for `u ≤ i(H)`. -/
theorem herbrandPsi_eq_self_of_le_firstJump (hu : (u : EReal) ≤ F.firstJump H) :
    F.herbrandPsi H u = u := by
  rcases le_or_gt u 0 with hu0 | hu0
  · exact herbrandPsi_of_nonpos hu0
  -- Below the first jump `G(t)·H` is the whole group, so the integrand of `ψ_H` is `1`.
  have hlt {t : ℝ} (ht : t < u) : F t ⊔ H = ⊤ :=
    sup_eq_top_of_lt_firstJump ((EReal.coe_lt_coe_iff.2 ht).trans_le hu)
  rw [herbrandPsi_of_nonneg hu0.le, intervalIntegral.integral_congr_Ioo_of_le hu0.le
    (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by simp [hlt ht.2]]
  simp [hlt hu0]

/-! ### Wintenberger's constant -/

variable (F H) in
/-- **Wintenberger's constant** `c(H)`: the infimum of the Herbrand ratios
`ψ_H(u) · [G : G(0)·H] / [G : G(u)·H]` at real depths `u` above the first jump `i(H)`. When
`i(H)` is a positive real number, `H` is strictly APF exactly when `c(H) > 0`
(`isStrictlyArithmeticallyProfinite_iff_wintenbergerConstant_pos`). For the upper filtration of
`G_K` and `H = G_L` with `i(L / K)` a positive real number this is Wintenberger's invariant
`c(L / K)`.

As a real infimum it takes the junk value `0` when there are no depths above `i(H)`, that is when
`i(H) = ⊤` (`wintenbergerConstant_of_firstJump_eq_top`), e.g. for `H = G`, which is strictly APF.
It is also `0` when the ratios are unbounded below, which can happen only when `i(H) = ⊥`. -/
noncomputable def wintenbergerConstant : ℝ :=
  ⨅ u : {u : ℝ // F.firstJump H < u}, F.herbrandRatio H u

/-- Unfolding `TauCeti.GroupFiltration.wintenbergerConstant`. -/
theorem wintenbergerConstant_def :
    F.wintenbergerConstant H = ⨅ u : {u : ℝ // F.firstJump H < u}, F.herbrandRatio H u :=
  (rfl)

/-- The Herbrand ratios above a first jump other than `⊥` are bounded below: at a negative depth
`u > i(H)` the ratio is at least `i(H) · [G : G(0)·H]`, and at nonnegative depths it is
nonnegative. -/
private theorem bddBelow_range_herbrandRatio (hi : F.firstJump H ≠ ⊥) :
    BddBelow (Set.range fun u : {u : ℝ // F.firstJump H < u} ↦ F.herbrandRatio H u) := by
  refine ⟨min 0 ((F.firstJump H).toReal * (F 0 ⊔ H).index), Set.forall_mem_range.2 ?_⟩
  rintro ⟨u, hu⟩
  rcases le_total 0 u with hu0 | hu0
  · exact (min_le_left _ _).trans (herbrandRatio_nonneg hu0)
  refine (min_le_right _ _).trans ?_
  lift F.firstJump H to ℝ using ⟨(hu.trans (EReal.coe_lt_top u)).ne, hi⟩ with i
  rw [EReal.coe_lt_coe_iff] at hu
  rw [EReal.toReal_coe, herbrandRatio_def, herbrandPsi_of_nonpos hu0]
  have h0 : (0 : ℝ) ≤ (F 0 ⊔ H).index := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (F u ⊔ H).index with hz | hpos
  · rw [hz, Nat.cast_zero, div_zero]
    nlinarith
  have hpos' : (1 : ℝ) ≤ (F u ⊔ H).index := by exact_mod_cast hpos
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hpos'), mul_nonneg h0 (sub_nonneg.2 hu.le)]

/-- **Wintenberger's constant takes the junk value `0` when the first jump is `⊤`.** -/
theorem wintenbergerConstant_of_firstJump_eq_top (h : F.firstJump H = ⊤) :
    F.wintenbergerConstant H = 0 := by
  have : IsEmpty {u : ℝ // F.firstJump H < u} :=
    ⟨fun u ↦ (EReal.coe_lt_top u.val).not_ge (h ▸ u.property.le)⟩
  exact Real.iInf_of_isEmpty _

/-- Wintenberger's constant of the whole group is the junk value `0`. -/
@[simp]
theorem wintenbergerConstant_top : F.wintenbergerConstant ⊤ = 0 :=
  wintenbergerConstant_of_firstJump_eq_top firstJump_top

/-- Wintenberger's constant is nonnegative when the first jump is. -/
theorem wintenbergerConstant_nonneg (hi : 0 ≤ F.firstJump H) : 0 ≤ F.wintenbergerConstant H :=
  Real.iInf_nonneg fun u ↦ herbrandRatio_nonneg (EReal.coe_nonneg.1 (hi.trans u.property.le))

/-- **Wintenberger's constant bounds the Herbrand ratio** at every depth above the first jump,
when the first jump is not `⊥`. -/
theorem wintenbergerConstant_le_herbrandRatio (hi : F.firstJump H ≠ ⊥)
    (hu : F.firstJump H < u) : F.wintenbergerConstant H ≤ F.herbrandRatio H u :=
  ciInf_le (bddBelow_range_herbrandRatio hi) ⟨u, hu⟩

/-- **A lower bound for the Herbrand ratio above the first jump bounds Wintenberger's constant**,
when the first jump is not `⊤`. -/
theorem le_wintenbergerConstant {c : ℝ} (hi : F.firstJump H ≠ ⊤)
    (h : ∀ u : ℝ, F.firstJump H < u → c ≤ F.herbrandRatio H u) : c ≤ F.wintenbergerConstant H := by
  obtain ⟨u, hu⟩ := EReal.exists_between_coe_real (Ne.lt_top hi)
  have : Nonempty {u : ℝ // F.firstJump H < u} := ⟨⟨u, hu.1⟩⟩
  exact le_ciInf fun u ↦ h u u.property

/-- **Wintenberger's constant increases with the subgroup**, when the first jump of the smaller
subgroup is nonnegative and that of the larger one is not `⊤`: for fixing subgroups `G_N ≤ G_M` of
a tower `K ⊆ M ⊆ N`, `c(N / K) ≤ c(M / K)`. -/
theorem wintenbergerConstant_mono (h : A ≤ B) (hA : 0 ≤ F.firstJump A)
    (hB : F.firstJump B ≠ ⊤) : F.wintenbergerConstant A ≤ F.wintenbergerConstant B := by
  refine le_wintenbergerConstant hB fun u hu ↦ ?_
  have hAu := wintenbergerConstant_le_herbrandRatio (EReal.bot_lt_zero.trans_le hA).ne'
    ((firstJump_mono h).trans_lt hu)
  have hu0 : 0 ≤ u := EReal.coe_nonneg.1 (hA.trans ((firstJump_mono h).trans hu.le))
  by_cases hfin : (F u ⊔ A).FiniteIndex
  · rw [← max_eq_left hu0] at hfin
    exact hAu.trans (herbrandRatio_le_of_le h u)
  -- Otherwise the ratio for `A` at `u` is `0`, as its denominator vanishes.
  rw [Subgroup.finiteIndex_iff, not_ne_iff] at hfin
  rw [herbrandRatio_def, hfin, Nat.cast_zero, div_zero] at hAu
  exact hAu.trans (herbrandRatio_nonneg hu0)

/-! ### Strictly arithmetically profinite subgroups -/

/-- **A positive Wintenberger constant makes `H` strictly APF.** -/
theorem isStrictlyArithmeticallyProfinite_of_wintenbergerConstant_pos
    (h : 0 < F.wintenbergerConstant H) : F.IsStrictlyArithmeticallyProfinite H := by
  -- `c(H)` bounds the Herbrand ratio below at every depth above the first jump.
  have hne : Nonempty {u : ℝ // F.firstJump H < u} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h.ne' (Real.iInf_of_isEmpty _)
  have hbdd : BddBelow (Set.range fun u : {u : ℝ // F.firstJump H < u} ↦ F.herbrandRatio H u) :=
    by_contra fun hb ↦ h.ne' (Real.iInf_of_not_bddBelow hb)
  obtain ⟨⟨u₀, hu₀⟩⟩ := hne
  refine isStrictlyArithmeticallyProfinite_iff.2 ⟨_, h, ?_⟩
  filter_upwards [eventually_gt_atTop u₀] with u hu
  exact ciInf_le hbdd ⟨u, hu₀.trans (EReal.coe_lt_coe_iff.2 hu)⟩

/-- **A strictly APF subgroup whose first jump is a positive real number has positive Wintenberger
constant.** -/
theorem IsStrictlyArithmeticallyProfinite.wintenbergerConstant_pos
    (ha : F.IsStrictlyArithmeticallyProfinite H) (hi : 0 < F.firstJump H)
    (hi' : F.firstJump H ≠ ⊤) : 0 < F.wintenbergerConstant H := by
  -- Past some depth `U` the strict APF bound applies. Between the first jump and `U` the ratio is
  -- at least `i(H) / [G : G(U)·H]`, since `ψ_H(u) ≥ u` and the index increases.
  have := ha.finiteIndex_sup
  obtain ⟨c, hc, hbound⟩ := isStrictlyArithmeticallyProfinite_iff.1 ha
  obtain ⟨U, hU⟩ := eventually_atTop.1 hbound
  -- The first jump is a positive real number `i`.
  lift F.firstJump H to ℝ using ⟨hi', hi.ne_bot⟩ with i hiH
  have hi0 : 0 < i := EReal.coe_pos.1 hi
  have hIU : (0 : ℝ) < (F U ⊔ H).index := by exact_mod_cast Subgroup.index_pos
  refine (lt_min hc (div_pos hi0 hIU)).trans_le
    (le_wintenbergerConstant (hiH ▸ EReal.coe_ne_top i) fun u hu ↦ ?_)
  rw [← hiH, EReal.coe_lt_coe_iff] at hu
  rcases le_total U u with hUu | huU
  · exact (min_le_left _ _).trans (hU u hUu)
  have hu0 : (0 : ℝ) < (F u ⊔ H).index := by exact_mod_cast Subgroup.index_pos
  have huU' : ((F u ⊔ H).index : ℝ) ≤ (F U ⊔ H).index := by
    exact_mod_cast monotone_index_sup huU
  exact (min_le_right _ _).trans ((div_le_div₀ (hi0.trans hu).le hu.le hu0 huU').trans
    (div_index_le_herbrandRatio (hi0.trans hu).le))

/-- **Wintenberger's criterion for strict APF** (Wintenberger 1983, §1.2.1): when the first jump
`i(H)` is a positive real number, `H` is strictly arithmetically profinite exactly when its
constant `c(H)` is positive. -/
theorem isStrictlyArithmeticallyProfinite_iff_wintenbergerConstant_pos (hi : 0 < F.firstJump H)
    (hi' : F.firstJump H ≠ ⊤) :
    F.IsStrictlyArithmeticallyProfinite H ↔ 0 < F.wintenbergerConstant H :=
  ⟨fun ha ↦ ha.wintenbergerConstant_pos hi hi',
    isStrictlyArithmeticallyProfinite_of_wintenbergerConstant_pos⟩

end TauCeti.GroupFiltration
