/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.Idx
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Data.Set.Card
import TauCeti.RingTheory.Valuation.ValueGroupTransport

/-!
# The initial index of a valuation on an algebra

Let `w` be a valuation on a `K`-algebra `L`, with value group `Γ_L` and with `Γ_K ≤ Γ_L` the value
group of its restriction to `K`. In additive notation, the *initial index* `ε(Γ_L | Γ_K)` is the
number of `γ ∈ Γ_L` with `0 ≤ γ < α` for every positive `α ∈ Γ_K`. Values are multiplicative here,
as in Mathlib, so these are the `γ ∈ Γ_L` with `γ ≤ 1` and `α < γ` for every `α ∈ Γ_K` with
`α < 1` (`Valuation.initialValues`); `Valuation.initialIndex` is their number.

Each class of `Γ_L / Γ_K` contains at most one such value, and it is then the largest element
`≤ 1` of its class (`Valuation.le_of_mem_initialValues`). So `1 ≤ ε ≤ e` when the ramification
index `e = [Γ_L : Γ_K]` is finite, and `ε = e` exactly when every class has such a
representative. The two indices differ in general: for `Γ_K = ℤ ×ₗ ℤ` and `Γ_L = ½ℤ ×ₗ ℤ`,
`e = 2` and `ε = 1`. For a finite extension of valued fields with valuation rings `V ⊆ W`, it is
the initial index, not the ramification index, that Cutkosky and Novacoski identify with the
length of `W / 𝔪_V W`.

## Main definitions

* `Valuation.initialValues`: the values `γ ≤ 1` of `w` lying above every value `α < 1` of `K`.
* `Valuation.initialIndex`: their number `ε(Γ_L | Γ_K)`, `0` when infinite.

## Main results

* `Valuation.injOn_mk_initialValues`: distinct initial values lie in distinct classes of
  `Γ_L / Γ_K`.
* `Valuation.initialIndex_pos` and `Valuation.initialIndex_le_ramificationIdx`: `1 ≤ ε ≤ e` when
  `e` is finite.
* `Valuation.initialIndex_eq_ramificationIdx_of_forall_exists` and
  `Valuation.initialIndex_eq_ramificationIdx_iff`: `ε = e` exactly when every class of
  `Γ_L / Γ_K` contains an initial value.
* `Valuation.initialIndex_eq_ramificationIdx_iff_exists_finset`: `ε = e` exactly when the values
  `≤ 1` of `w` are covered by finitely many translates `γᵢ · (Γ_K)_{≤ 1}` with `γᵢ ≤ 1`.
* `Valuation.initialIndex_eq_one_of_denselyOrdered`: if `Γ_K` is densely ordered (it has no
  largest element below `1`) and `Γ_L / Γ_K` is torsion, then `ε = 1`.
* `Valuation.initialIndex_eq_ramificationIdx_of_isCyclic`: if `Γ_K` is cyclic (for instance
  discrete of rank one) and `Γ_L / Γ_K` is torsion, then `ε = e`.

## References

* S. D. Cutkosky and J. Novacoski, *Essentially finite generation of valuation rings in terms of
  classical invariants*, Math. Nachr. 294 (2021), §1 and Proposition 3.3.
* O. Endler, *Valuation theory*, Springer, 1972, §18.
-/

public section

open MonoidWithZeroHom

namespace Valuation

variable {K L Γ : Type*} [CommRing K] [Ring L] [Algebra K L] [LinearOrderedCommMonoidWithZero Γ]
  (w : Valuation L Γ)

variable (K) in
/-- The **initial values** of a valuation `w` on a `K`-algebra `L`: the elements `γ` of the value
group of `w` with `γ ≤ 1` and `α < γ` for every value `α < 1` of the restriction of `w` to `K`.
In additive notation, these are the `γ ≥ 0` below every positive value of `K`. -/
def initialValues : Set w.valueGroup :=
  {γ | (γ : Γˣ) ≤ 1 ∧ ∀ α ∈ (w.comap (algebraMap K L)).valueGroup, α < 1 → α < γ}

variable (K) in
/-- The **initial index** `ε(Γ_L | Γ_K)` of a valuation `w` on a `K`-algebra `L`: the number of
initial values of `w` (`Valuation.initialValues`), `0` when there are infinitely many. -/
noncomputable def initialIndex : ℕ :=
  (w.initialValues K).ncard

/-- The defining formula of `Valuation.initialIndex`. -/
theorem initialIndex_def : w.initialIndex K = (w.initialValues K).ncard := (rfl)

variable {w}

@[simp]
theorem mem_initialValues_iff {γ : w.valueGroup} :
    γ ∈ w.initialValues K ↔
      (γ : Γˣ) ≤ 1 ∧ ∀ α ∈ (w.comap (algebraMap K L)).valueGroup, α < 1 → α < γ :=
  Iff.rfl

variable (w K) in
/-- The value `1` is an initial value. -/
theorem one_mem_initialValues : 1 ∈ w.initialValues K :=
  ⟨le_rfl, fun _ _ h ↦ h⟩

/-- **An initial value is the largest value `≤ 1` in its class.** If `γ` is an initial value and
`δ ≤ 1` lies in the same class of `Γ_L / Γ_K`, then `δ ≤ γ`. -/
theorem le_of_mem_initialValues {γ δ : w.valueGroup} (hγ : γ ∈ w.initialValues K)
    (hδ : (δ : Γˣ) ≤ 1)
    (h : (QuotientGroup.mk γ : w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) = QuotientGroup.mk δ) :
    δ ≤ γ := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
  by_contra! hlt
  -- `α = γ / δ` is a value of `K` below `1`, so `γ / δ < γ`, which forces `1 < δ`.
  have hα := hγ.2 _ (inv_mem h) (by simpa using (Subtype.coe_lt_coe.2 hlt))
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv] at hα
  exact hδ.not_gt (by simpa using hα)

variable (w K) in
/-- **Distinct initial values lie in distinct classes of `Γ_L / Γ_K`.** -/
theorem injOn_mk_initialValues :
    Set.InjOn (QuotientGroup.mk : w.valueGroup → w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) (w.initialValues K) :=
  fun _ hγ _ hδ h ↦ le_antisymm (le_of_mem_initialValues hδ hγ.1 h.symm)
    (le_of_mem_initialValues hγ hδ.1 h)

/-- If `γ = g * α` with `α` a value of `K`, then `γ` and `g` have the same class in
`Γ_L / Γ_K`. -/
private theorem mk_eq_mk_of_coe_eq_mul {γ g : w.valueGroup} {α : Γˣ}
    (hα : α ∈ (w.comap (algebraMap K L)).valueGroup) (h : (γ : Γˣ) = g * α) :
    (QuotientGroup.mk g : w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) = QuotientGroup.mk γ := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simpa [h] using hα

/-- The initial index is the number of classes of `Γ_L / Γ_K` containing an initial value. -/
private theorem initialIndex_eq_ncard_image :
    w.initialIndex K = (QuotientGroup.mk '' w.initialValues K : Set (w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup)).ncard :=
  (w.injOn_mk_initialValues K).ncard_image.symm

/-- **The initial index is the ramification index when every class has an initial value.** If
every class of `Γ_L / Γ_K` contains an initial value, then `ε(Γ_L | Γ_K) = [Γ_L : Γ_K]`. -/
theorem initialIndex_eq_ramificationIdx_of_forall_exists
    (h : ∀ g : w.valueGroup, ∃ γ ∈ w.initialValues K,
      (QuotientGroup.mk γ : w.valueGroup ⧸
        ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) = QuotientGroup.mk g) :
    w.initialIndex K = w.ramificationIdx K := by
  rw [initialIndex_eq_ncard_image, ← natCard_quotient_valueGroup_eq_ramificationIdx,
    ← Set.ncard_univ]
  congr
  refine Set.eq_univ_of_forall fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H g => exact h g

section FiniteRelIndex

variable [((w.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w.valueGroup]

variable (w K) in
/-- If `[Γ_L : Γ_K]` is finite, then there are finitely many initial values. -/
theorem finite_initialValues : (w.initialValues K).Finite :=
  Set.Finite.of_finite_image (Set.toFinite _) (w.injOn_mk_initialValues K)

variable (w K) in
/-- **The initial index is positive** when `[Γ_L : Γ_K]` is finite: `1 ≤ ε(Γ_L | Γ_K)`. -/
theorem initialIndex_pos : 0 < w.initialIndex K :=
  (Set.ncard_pos (w.finite_initialValues K)).2 ⟨1, w.one_mem_initialValues K⟩

variable (w K) in
/-- **The initial index is at most the ramification index**: `ε(Γ_L | Γ_K) ≤ [Γ_L : Γ_K]` when
the latter is finite. -/
theorem initialIndex_le_ramificationIdx : w.initialIndex K ≤ w.ramificationIdx K := by
  rw [initialIndex_eq_ncard_image, ← natCard_quotient_valueGroup_eq_ramificationIdx]
  exact Set.ncard_le_card _

/-- **When the initial index is the ramification index** (Cutkosky–Novacoski, Proposition 3.3).
If `[Γ_L : Γ_K]` is finite, then `ε(Γ_L | Γ_K) = [Γ_L : Γ_K]` exactly when every class of
`Γ_L / Γ_K` contains an initial value. -/
theorem initialIndex_eq_ramificationIdx_iff :
    w.initialIndex K = w.ramificationIdx K ↔ ∀ g : w.valueGroup, ∃ γ ∈ w.initialValues K,
      (QuotientGroup.mk γ : w.valueGroup ⧸
        ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) = QuotientGroup.mk g := by
  refine ⟨fun h g ↦ ?_, initialIndex_eq_ramificationIdx_of_forall_exists⟩
  rw [initialIndex_eq_ncard_image, ← natCard_quotient_valueGroup_eq_ramificationIdx] at h
  have huniv := not_ne_iff.1 fun hne ↦ (Set.ncard_lt_card hne).ne h
  exact (Set.eq_univ_iff_forall.1 huniv (QuotientGroup.mk g) :)

/-- Every class of `Γ_L / Γ_K` contains a value `≤ 1`, when `[Γ_L : Γ_K]` is finite. -/
private theorem exists_le_one_mk_eq (g : w.valueGroup) :
    ∃ δ : w.valueGroup, (δ : Γˣ) ≤ 1 ∧
      (QuotientGroup.mk δ : w.valueGroup ⧸
        ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) = QuotientGroup.mk g := by
  rcases le_total (g : Γˣ) 1 with hg | hg
  · exact ⟨g, hg, rfl⟩
  -- Otherwise `g ^ n` lies in `Γ_K` for some `n ≥ 1`, and `g / g ^ n ≤ 1`.
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite
    (QuotientGroup.mk g : w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup))
  refine ⟨g * (g ^ n)⁻¹, ?_, ?_⟩
  · simpa using le_self_pow hg hn.ne'
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hgn, inv_one, mul_one]

/-- **When the initial index is the ramification index, by covering** (Cutkosky–Novacoski,
Proposition 3.3(ii)). If `[Γ_L : Γ_K]` is finite, then `ε(Γ_L | Γ_K) = [Γ_L : Γ_K]` exactly when
there are finitely many values `γᵢ ≤ 1` of `w` such that every value `γ ≤ 1` of `w` is
`γᵢ * α` for some `i` and some value `α ≤ 1` of `K`. In additive notation,
`(Γ_L)_{≥ 0} = ⋃ᵢ (γᵢ + (Γ_K)_{≥ 0})`. -/
theorem initialIndex_eq_ramificationIdx_iff_exists_finset :
    w.initialIndex K = w.ramificationIdx K ↔
      ∃ s : Finset w.valueGroup, (∀ g ∈ s, (g : Γˣ) ≤ 1) ∧
        ∀ γ : w.valueGroup, (γ : Γˣ) ≤ 1 →
          ∃ g ∈ s, ∃ α ∈ (w.comap (algebraMap K L)).valueGroup, α ≤ 1 ∧ (γ : Γˣ) = g * α := by
  rw [initialIndex_eq_ramificationIdx_iff]
  constructor
  · -- The initial values cover: `γ = γ₀ * α` with `γ₀` the initial value of the class of `γ`.
    refine fun h ↦ ⟨(w.finite_initialValues K).toFinset, fun g hg ↦
      ((Set.Finite.mem_toFinset _).1 hg).1, fun γ hγ ↦ ?_⟩
    obtain ⟨γ₀, hγ₀, hγ₀γ⟩ := h γ
    have hα := QuotientGroup.eq.1 hγ₀γ
    rw [Subgroup.mem_subgroupOf] at hα
    refine ⟨γ₀, (Set.Finite.mem_toFinset _).2 hγ₀, _, hα, ?_, by simp⟩
    have := Subtype.coe_le_coe.2 (le_of_mem_initialValues hγ₀ hγ hγ₀γ)
    simpa [inv_mul_le_one_iff] using this
  · -- In the class of `g`, the largest member of `s` is an initial value.
    classical
    rintro ⟨s, hs1, hs⟩ g
    obtain ⟨δ, hδ1, hδg⟩ := exists_le_one_mk_eq (K := K) g
    obtain ⟨t₀, ht₀s, α₀, hα₀, -, ht₀δ⟩ := hs δ hδ1
    obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image (s.filter fun t ↦ (QuotientGroup.mk t :
      w.valueGroup ⧸ ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) =
        QuotientGroup.mk g) id
      ⟨t₀, Finset.mem_filter.2 ⟨ht₀s, (mk_eq_mk_of_coe_eq_mul hα₀ ht₀δ).trans hδg⟩⟩
    rw [Finset.mem_filter] at ht
    refine ⟨t, ⟨hs1 t ht.1, fun α hα hα1 ↦ ?_⟩, ht.2⟩
    by_contra! htα
    -- `t / α ≤ 1` lies in the class of `t` and is `t' * β` with `t' ∈ s` and `β ≤ 1`, so
    -- `t < t / α ≤ t'` contradicts the maximality of `t`.
    let γ : w.valueGroup := t * ⟨α⁻¹, w.valueGroup_comap_le (algebraMap K L) (inv_mem hα)⟩
    obtain ⟨t', ht's, β, hβ, hβ1, hγ⟩ := hs γ (by simpa [γ, mul_inv_le_one_iff_le] using htα)
    have hγt : (QuotientGroup.mk t : w.valueGroup ⧸
        ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) = QuotientGroup.mk γ :=
      mk_eq_mk_of_coe_eq_mul (inv_mem hα) rfl
    have ht't := htmax t' (Finset.mem_filter.2 ⟨ht's,
      ((mk_eq_mk_of_coe_eq_mul hβ hγ).trans hγt.symm).trans ht.2⟩)
    have hlt : (t : Γˣ) < γ := by simpa [γ] using one_lt_inv.2 hα1
    have hle : (γ : Γˣ) ≤ t' := by rw [hγ]; exact mul_le_of_le_one_right' hβ1
    exact (hlt.trans_le hle).not_ge (Subtype.coe_le_coe.2 ht't)

end FiniteRelIndex

section Torsion

/-- If `Γ_L / Γ_K` is torsion, then some positive power of each value of `w` is a value of `K`. -/
private theorem exists_pow_mem_of_isMulTorsion
    (ht : IsMulTorsion (w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup)) (g : w.valueGroup) :
    ∃ n : ℕ, 0 < n ∧ (g : Γˣ) ^ n ∈ (w.comap (algebraMap K L)).valueGroup := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (ht (QuotientGroup.mk g))
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
  exact ⟨n, hn, by simpa using h⟩

/-- **The initial index of a densely ordered value group is `1`.** If `Γ_K` is densely ordered,
that is, has no largest element below `1` (in additive notation, no least positive element), and
`Γ_L / Γ_K` is torsion, as for an algebraic extension
(`Valuation.isMulTorsion_quotient_valueGroup`), then `ε(Γ_L | Γ_K) = 1`. -/
theorem initialIndex_eq_one_of_denselyOrdered
    [DenselyOrdered (w.comap (algebraMap K L)).valueGroup]
    (ht : IsMulTorsion (w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup)) :
    w.initialIndex K = 1 := by
  rw [initialIndex_def, Set.ncard_eq_one]
  refine ⟨1, Set.eq_singleton_iff_unique_mem.2 ⟨w.one_mem_initialValues K, fun γ hγ ↦ ?_⟩⟩
  refine Subtype.ext (hγ.1.antisymm (not_lt.1 fun hlt ↦ ?_))
  -- Some `δ = γ ^ n` with `n ≥ 1` is a value of `K` below `1`. Halving `δ` in `Γ_K` gives a value
  -- `α < 1` of `K` with `δ < α ^ n`, while `α < γ` gives `α ^ n < δ`.
  obtain ⟨n, hn, hγn⟩ := exists_pow_mem_of_isMulTorsion ht γ
  have hδ : (⟨(γ : Γˣ) ^ n, hγn⟩ : (w.comap (algebraMap K L)).valueGroup) < 1 :=
    Subtype.coe_lt_coe.1 ((Left.pow_lt_one_iff' hn).2 hlt)
  obtain ⟨y, hy, hyn⟩ := exists_pow_lt_of_one_lt (one_lt_inv.2 hδ) n
  have hα := hγ.2 _ (inv_mem y.property) (inv_lt_one.2 (Subtype.coe_lt_coe.2 hy))
  have h1 := pow_lt_pow_left hn.ne' hα
  have h2 : (y : Γˣ) ^ n < ((γ : Γˣ) ^ n)⁻¹ := Subtype.coe_lt_coe.2 hyn
  rw [inv_pow, inv_lt] at h1
  exact h1.not_gt h2

/-- **The initial index of a cyclic value group is the ramification index.** If `Γ_K` is cyclic,
as for a discrete valuation of rank one, and `Γ_L / Γ_K` is torsion, as for an algebraic extension
(`Valuation.isMulTorsion_quotient_valueGroup`), then `ε(Γ_L | Γ_K) = [Γ_L : Γ_K]`. -/
theorem initialIndex_eq_ramificationIdx_of_isCyclic
    [IsCyclic (w.comap (algebraMap K L)).valueGroup]
    (ht : IsMulTorsion (w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup)) :
    w.initialIndex K = w.ramificationIdx K := by
  -- A generator `a ≥ 1` of `Γ_K`.
  obtain ⟨a, haH, ha1, ha⟩ : ∃ a ∈ (w.comap (algebraMap K L)).valueGroup, 1 ≤ a ∧
      ∀ α ∈ (w.comap (algebraMap K L)).valueGroup, ∃ j : ℤ, a ^ j = α := by
    obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (w.comap (algebraMap K L)).valueGroup)
    rcases le_total 1 (a : Γˣ) with h | h
    · refine ⟨a, a.property, h, fun α hα ↦ ?_⟩
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (ha ⟨α, hα⟩)
      exact ⟨j, by simpa using congrArg Subtype.val hj⟩
    · refine ⟨(a : Γˣ)⁻¹, inv_mem a.property, one_le_inv.2 h, fun α hα ↦ ?_⟩
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (ha ⟨α, hα⟩)
      exact ⟨-j, by simpa using congrArg Subtype.val hj⟩
  refine initialIndex_eq_ramificationIdx_of_forall_exists fun g ↦ ?_
  -- With `g ^ n = a ^ m`, the member `γ = g * a ^ q` of the class of `g`, for `q = (-m) / n`,
  -- has `γ ^ n = a ^ (-r)` with `r = (-m) % n`, and `a⁻¹ < γ ≤ 1` since `0 ≤ r < n`.
  obtain ⟨n, hn, hgn⟩ := exists_pow_mem_of_isMulTorsion ht g
  obtain ⟨m, hm⟩ := ha _ hgn
  have haG : a ∈ w.valueGroup := w.valueGroup_comap_le (algebraMap K L) haH
  let γ : w.valueGroup := g * ⟨a, haG⟩ ^ ((-m) / n)
  have hγn : (γ : Γˣ) ^ n = a ^ (-((-m) % n)) := by
    have : -((-m) % (n : ℤ)) = m + (-m) / n * n := by rw [Int.emod_def]; ring
    rw [this, zpow_add, hm, zpow_mul, zpow_natCast]
    simp [γ, mul_pow]
  have hr0 : 0 ≤ (-m) % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have hrn : (-m) % (n : ℤ) < n := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  refine ⟨γ, ⟨?_, fun α hα hα1 ↦ ?_⟩,
    (mk_eq_mk_of_coe_eq_mul (zpow_mem haH ((-m) / n)) (by simp [γ])).symm⟩
  · rw [← pow_le_one_iff hn.ne', hγn, zpow_neg]
    exact inv_le_one.2 (one_le_zpow ha1 hr0)
  · obtain ⟨j, rfl⟩ := ha α hα
    have ha1' : 1 < a := ha1.lt_of_ne fun h ↦ by simp [← h] at hα1
    have hj : j ≤ -1 := by
      rw [← zpow_zero a, zpow_lt_zpow_iff_right ha1'] at hα1
      omega
    refine ((zpow_le_zpow_iff_right ha1').2 hj).trans_lt (lt_of_pow_lt_pow_left n ?_)
    rw [hγn, ← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right ha1']
    omega

end Torsion

end Valuation
