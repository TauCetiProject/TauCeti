/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The translation flow of the extended reals

The real line acts on `EReal = [-∞, ∞]` by translation: time `t` moves `x` to `x + t`. This is a
flow of `ℝ` on a compact space (`EReal.translationFlow`), the two-point compactification of the
translation flow of `ℝ`. Its rest points are `⊥` and `⊤`
(`EReal.forall_translationFlow_apply_eq_iff`), and the orbit of every real number runs from `⊥` to
`⊤` (`EReal.tendsto_translationFlow_atBot`, `EReal.tendsto_translationFlow_atTop`).

## Main definitions

* `EReal.translationFlow`: the flow `(t, x) ↦ x + t` of `ℝ` on `EReal`.

## Main results

* `EReal.forall_translationFlow_apply_eq_iff`: the rest points are `⊥` and `⊤`.
* `EReal.tendsto_translationFlow_atBot`, `EReal.tendsto_translationFlow_atTop`: the orbit of a real
  number tends to `⊥` in backward time and to `⊤` in forward time.
* `EReal.eq_bot_or_eq_coe_or_eq_top_of_tendsto_translationFlow`: the two limits of an orbit.
* `EReal.forall_le_eq_bot_and_forall_gt_eq_top_of_eq_coe`: a chain of orbits of which one runs from
  `⊥` to `⊤` lies over `⊥` before it and over `⊤` after it.
-/

public section

noncomputable section

open Filter Topology

namespace EReal

/-- The translation flow `x ↦ x + t` of `ℝ` on the extended reals, fixing `⊥` and `⊤`. -/
def translationFlow : Flow ℝ EReal where
  toFun t x := x + t
  cont' := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    have h : ContinuousAt (fun q : EReal × EReal ↦ q.1 + q.2) (p.2, (p.1 : EReal)) :=
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    have hg : Continuous fun q : ℝ × EReal ↦ (q.2, (q.1 : EReal)) :=
      continuous_snd.prodMk (continuous_coe_real_ereal.comp continuous_fst)
    exact ContinuousAt.comp (f := fun q : ℝ × EReal ↦ (q.2, (q.1 : EReal))) h hg.continuousAt
  map_add' t s x := by
    simp only [EReal.coe_add]
    rw [add_comm (t : EReal), add_assoc]
  map_zero' x := by simp

/-- The translation flow at time `t` adds `t`. -/
@[simp]
theorem translationFlow_apply (t : ℝ) (x : EReal) : translationFlow t x = x + t :=
  (rfl)

/-- The translation flow moves a real number `x` to the real number `x + t`. -/
theorem translationFlow_coe (t x : ℝ) : translationFlow t (x : EReal) = ((x + t : ℝ) : EReal) := by
  rw [translationFlow_apply, EReal.coe_add]

/-- The orbit of a real number under the translation flow tends to `⊥` in backward time. -/
theorem tendsto_translationFlow_atBot (x : ℝ) :
    Tendsto (fun t ↦ translationFlow t (x : EReal)) atBot (𝓝 ⊥) := by
  simp only [translationFlow_coe]
  exact EReal.tendsto_coe_atBot.comp (tendsto_atBot_add_const_left _ x tendsto_id)

/-- The orbit of a real number under the translation flow tends to `⊤` in forward time. -/
theorem tendsto_translationFlow_atTop (x : ℝ) :
    Tendsto (fun t ↦ translationFlow t (x : EReal)) atTop (𝓝 ⊤) := by
  simp only [translationFlow_coe]
  exact EReal.tendsto_coe_atTop.comp (tendsto_atTop_add_const_left _ x tendsto_id)

/-- **The two limits of an orbit of the translation flow** are equal to the point `x` if `x` is `⊥`
or `⊤`, and they are `⊥` and `⊤` if `x` is a real number. -/
theorem eq_bot_or_eq_coe_or_eq_top_of_tendsto_translationFlow {x a b : EReal}
    (ha : Tendsto (fun t ↦ translationFlow t x) atBot (𝓝 a))
    (hb : Tendsto (fun t ↦ translationFlow t x) atTop (𝓝 b)) :
    (x = ⊥ ∧ a = ⊥ ∧ b = ⊥) ∨ ((∃ s : ℝ, x = s) ∧ a = ⊥ ∧ b = ⊤) ∨ (x = ⊤ ∧ a = ⊤ ∧ b = ⊤) := by
  induction x with
  | bot =>
    simp only [translationFlow_apply, EReal.bot_add, tendsto_const_nhds_iff] at ha hb
    exact .inl ⟨rfl, ha.symm, hb.symm⟩
  | coe s =>
    exact .inr (.inl ⟨⟨s, rfl⟩, tendsto_nhds_unique ha (tendsto_translationFlow_atBot s),
      tendsto_nhds_unique hb (tendsto_translationFlow_atTop s)⟩)
  | top =>
    simp only [translationFlow_apply, EReal.top_add_coe, tendsto_const_nhds_iff] at ha hb
    exact .inr (.inr ⟨rfl, ha.symm, hb.symm⟩)

/-- **A chain of orbits of the translation flow with one orbit at a finite point.** Let `b i` be
points of `EReal` whose orbits run from `a i.castSucc` to `a i.succ`, in the form of
`EReal.eq_bot_or_eq_coe_or_eq_top_of_tendsto_translationFlow`. If `b j` is a real number, then the
chain lies over `⊥` before `b j` and over `⊤` after it. -/
theorem forall_le_eq_bot_and_forall_gt_eq_top_of_eq_coe {k : ℕ} {a : Fin (k + 1) → EReal}
    {b : Fin k → EReal}
    (hab : ∀ i, (b i = ⊥ ∧ a i.castSucc = ⊥ ∧ a i.succ = ⊥) ∨
      ((∃ s : ℝ, b i = s) ∧ a i.castSucc = ⊥ ∧ a i.succ = ⊤) ∨
        (b i = ⊤ ∧ a i.castSucc = ⊤ ∧ a i.succ = ⊤))
    {j : Fin k} (hj : ∃ s : ℝ, b j = s) :
    (∀ i ≤ j.castSucc, a i = ⊥) ∧ (∀ i > j.castSucc, a i = ⊤) ∧ (∀ i < j, b i = ⊥) ∧
      ∀ i > j, b i = ⊤ := by
  have hmono : Monotone a := Fin.monotone_iff_le_succ.2 fun i ↦ by
    rcases hab i with h | h | h <;> simp [h.2.1, h.2.2]
  have hj' : a j.castSucc = ⊥ ∧ a j.succ = ⊤ := by
    obtain ⟨s, hs⟩ := hj
    rcases hab j with h | h | h
    · exact absurd (hs.symm.trans h.1) (EReal.coe_ne_bot s)
    · exact h.2
    · exact absurd (hs.symm.trans h.1) (EReal.coe_ne_top s)
  have hle (i) (hi : i ≤ j.castSucc) : a i = ⊥ := le_bot_iff.1 (hj'.1 ▸ hmono hi)
  have hgt (i) (hi : i > j.castSucc) : a i = ⊤ :=
    top_le_iff.1 (hj'.2 ▸ hmono (Fin.castSucc_lt_iff_succ_le.1 hi))
  refine ⟨hle, hgt, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h' := hle i.succ (Fin.succ_le_castSucc_iff.2 hi)
    rcases hab i with h | h | h
    · exact h.1
    all_goals exact absurd (h'.symm.trans h.2.2) bot_ne_top
  · have h' := hgt i.castSucc (Fin.castSucc_lt_castSucc_iff.2 hi)
    rcases hab i with h | h | h
    · exact absurd (h.2.1.symm.trans h') bot_ne_top
    · exact absurd (h.2.1.symm.trans h') bot_ne_top
    · exact h.1

/-- The rest points of the translation flow on `EReal` are `⊥` and `⊤`. -/
theorem forall_translationFlow_apply_eq_iff {x : EReal} :
    (∀ t, translationFlow t x = x) ↔ x = ⊥ ∨ x = ⊤ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction x with
    | bot => exact .inl rfl
    | top => exact .inr rfl
    | coe s =>
      have h1 := h 1
      rw [translationFlow_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
      exact absurd h1 (by simp)
  · rintro (rfl | rfl) t <;> simp

end EReal
