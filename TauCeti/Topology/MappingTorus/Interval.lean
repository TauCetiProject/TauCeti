/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingTorus.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# The closed-interval model of a mapping torus

For a homeomorphism `φ : F ≃ₜ F`, the mapping torus `TauCeti.MappingTorus φ` is the quotient of
the cylinder `F × ℝ` by the integer action `n +ᵥ (x, t) = (φⁿ x, t + n)`. This file constructs its
closed-interval model

`T_φ = (F × [0, 1]) / ((x, 0) ∼ (φ x, 1))`,

the quotient of `F × I` by the relation that glues the bottom end of the cylinder to its top end
along `φ` (`TauCeti.IntervalMappingTorus φ`). It is the model in which a point of the mapping torus
is a point of the fibre together with a time in `[0, 1]`, and a `φ`-seamed path `γ`, with
`γ 1 = φ (γ 0)`, traces the closed curve `t ↦ [γ t, t]`.

The two models are homeomorphic, by `[x, t] ↦ [x, t]`
(`TauCeti.IntervalMappingTorus.homeomorphMappingTorus`). The inverse sends the class of `(x, t)`,
`t ∈ ℝ`, to the class of `(φ^(-⌊t⌋) x, fract t)`. The floor jumps at the integers, but there the
two one-sided values `[φ^(-n) x, 0]` and `[φ^(-n+1) x, 1]` are glued, so the inverse is continuous:
on each closed slab `F × [n, n + 1]` it is `(x, t) ↦ [φ^(-n) x, t - n]`, and these slabs form a
locally finite closed cover of the cylinder.

Through the homeomorphism, the gluing relation generates exactly the identifications of the
cylinder `F × I` made in the mapping torus: two points `[x, t]` and `[y, s]` agree exactly when
the points are equal or form a glued pair `(x, 0)`, `(φ x, 1)` in one order or the other
(`TauCeti.IntervalMappingTorus.mk_eq_mk_iff`). The time coordinate `t` reads the projection of the
mapping torus to the circle, since `[x, t]` lies over the class of `t`
(`TauCeti.MappingTorus.proj_mk`).

## Main definitions

* `TauCeti.MappingTorus.IntervalRel φ`: the gluing relation `(x, 0) ∼ (φ x, 1)` on `F × I`.
* `TauCeti.IntervalMappingTorus φ`: the quotient of `F × I` by this relation.
* `TauCeti.IntervalMappingTorus.mk φ x t`: the class of `(x, t)`.
* `TauCeti.IntervalMappingTorus.lift`: its universal property as a quotient.
* `TauCeti.IntervalMappingTorus.homeomorphMappingTorus φ`: the homeomorphism with
  `TauCeti.MappingTorus φ`.

## Main results

* `TauCeti.IntervalMappingTorus.mk_apply_one`: the seam `[φ x, 1] = [x, 0]`.
* `TauCeti.IntervalMappingTorus.mk_eq_mk_iff`: the identifications made by the quotient.
* `TauCeti.IntervalMappingTorus.homeomorphMappingTorus_mk`,
  `TauCeti.IntervalMappingTorus.homeomorphMappingTorus_symm_mk`: the homeomorphism and its inverse
  are `[x, t] ↦ [x, t]` on times in `[0, 1]`.
* `TauCeti.IntervalMappingTorus.homeomorphMappingTorus_symm_mk_real`: the inverse sends `[x, t]`,
  `t ∈ ℝ`, to `[φ^(-⌊t⌋) x, fract t]`.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2, for the mapping torus.
-/

public section

noncomputable section

open Set Topology unitInterval Filter

namespace TauCeti

variable {F : Type*} [TopologicalSpace F] (φ : F ≃ₜ F)

/-- The gluing relation of the closed-interval model of the mapping torus: the point `(x, 0)` of
the bottom end of the cylinder `F × I` is related to the point `(φ x, 1)` of its top end. -/
def MappingTorus.IntervalRel (p q : F × I) : Prop :=
  p.2 = 0 ∧ q = (φ p.1, 1)

/-- The **closed-interval model** `(F × [0, 1]) / ((x, 0) ∼ (φ x, 1))` of the mapping torus of
`φ`, with the quotient topology. It is homeomorphic to `TauCeti.MappingTorus φ`
(`TauCeti.IntervalMappingTorus.homeomorphMappingTorus`). -/
abbrev IntervalMappingTorus :=
  Quot (MappingTorus.IntervalRel φ)

namespace IntervalMappingTorus

/-- The class `[x, t]` of a point `(x, t)` of the cylinder `F × I`. -/
def mk (x : F) (t : I) : IntervalMappingTorus φ :=
  Quot.mk _ (x, t)

/-- **The seam** of the closed-interval model: `[φ x, 1] = [x, 0]`. -/
@[simp]
theorem mk_apply_one (x : F) : mk φ (φ x) 1 = mk φ x 0 :=
  (Quot.sound ⟨rfl, rfl⟩).symm

/-- Every point of the closed-interval model is the class of a point of the cylinder `F × I`. -/
theorem mk_surjective : Function.Surjective fun p : F × I ↦ mk φ p.1 p.2 :=
  fun z ↦ Quot.exists_rep z

/-- The quotient map from the cylinder `F × I` onto the closed-interval model is a quotient
map. -/
theorem isQuotientMap_mk : IsQuotientMap fun p : F × I ↦ mk φ p.1 p.2 :=
  isQuotientMap_quot_mk

/-- The quotient map from the cylinder `F × I` onto the closed-interval model is continuous. -/
theorem continuous_mk : Continuous fun p : F × I ↦ mk φ p.1 p.2 :=
  continuous_quot_mk

/-- **The universal property of the closed-interval model.** A function on the cylinder `F × I`
taking the same value at `(x, 0)` and `(φ x, 1)` for every `x` descends to the closed-interval
model. -/
def lift {β : Sort*} (f : F × I → β) (hf : ∀ x, f (x, 0) = f (φ x, 1)) :
    IntervalMappingTorus φ → β :=
  Quot.lift f fun p q ⟨hp, hq⟩ ↦ by
    obtain ⟨x, t⟩ := p
    simp only at hp
    subst hp hq
    exact hf x

@[simp]
lemma lift_mk {β : Sort*} (f : F × I → β) (hf : ∀ x, f (x, 0) = f (φ x, 1)) (x : F) (t : I) :
    lift φ f hf (mk φ x t) = f (x, t) := (rfl)

/-- A continuous function on the cylinder `F × I` compatible with the gluing descends to a
continuous function on the closed-interval model. -/
theorem continuous_lift {β : Type*} [TopologicalSpace β] {f : F × I → β}
    (hf : ∀ x, f (x, 0) = f (φ x, 1)) (hc : Continuous f) : Continuous (lift φ f hf) :=
  continuous_quot_lift _ hc

/-! ### The homeomorphism with the mapping torus -/

/-- Applying `φ ^ n` and then `φ ^ m` is applying `φ ^ (m + n)`. -/
private theorem zpow_apply_zpow_apply (m n : ℤ) (x : F) :
    (φ ^ m) ((φ ^ n) x) = (φ ^ (m + n)) x := by
  rw [zpow_add, Homeomorph.mul_apply]

/-- The point `(φ^(-⌊t⌋) x, fract t)` of the cylinder `F × I` representing the class of `(x, t)`,
`t ∈ ℝ`, in the mapping torus, read in the closed-interval model. -/
private def ofCylinder (p : F × ℝ) : IntervalMappingTorus φ :=
  mk φ ((φ ^ (-⌊p.2⌋)) p.1) ⟨Int.fract p.2, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The class of `(x, t)` is invariant under the integer action defining the mapping torus. -/
private theorem ofCylinder_vadd (n : ℤ) (x : F) (t : ℝ) :
    ofCylinder φ ((φ ^ n) x, t + n) = ofCylinder φ (x, t) := by
  simp only [ofCylinder, Int.floor_add_intCast, Int.fract_add_intCast]
  rw [zpow_apply_zpow_apply]
  congr 3
  ring

/-- On the closed slab `F × [n, n + 1]`, the class of `(x, t)` is `[φ^(-n) x, t - n]`. -/
private theorem ofCylinder_eq_of_mem_Icc (n : ℤ) {x : F} {t : ℝ} (ht : t ∈ Icc (n : ℝ) (n + 1)) :
    ofCylinder φ (x, t) = mk φ ((φ ^ (-n)) x) (projIcc 0 1 zero_le_one (t - n)) := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · -- At the top of the slab the floor has jumped to `n + 1`; the seam glues the two values.
    have hfl : ⌊t⌋ = n + 1 := by rw [h]; exact_mod_cast Int.floor_intCast (n + 1)
    have hfr : Int.fract t = 0 := by rw [h]; exact_mod_cast Int.fract_intCast (n + 1)
    have hφ : (φ ^ (-n)) x = φ ((φ ^ (-(n + 1))) x) := by
      rw [show -n = 1 + -(n + 1) by ring, ← zpow_apply_zpow_apply, zpow_one]
    have h1 : projIcc (0 : ℝ) 1 zero_le_one (t - n) = 1 := by
      rw [h, add_sub_cancel_left]
      exact projIcc_right zero_le_one
    rw [h1, hφ, mk_apply_one]
    simp only [ofCylinder, hfl]
    congr 1
    exact Subtype.ext hfr
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨ht.1, h⟩
    have hfr : Int.fract t = t - n := by rw [Int.fract, hfl]
    simp only [ofCylinder, hfl]
    congr 1
    refine Subtype.ext ?_
    dsimp only
    rw [hfr, projIcc_of_mem _ ⟨sub_nonneg.2 ht.1, by linarith⟩]

/-- The closed slabs `F × [n, n + 1]` form a locally finite family. -/
private theorem locallyFinite_slab :
    LocallyFinite fun n : ℤ ↦ (univ : Set F) ×ˢ Icc (n : ℝ) (n + 1) :=
  (locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
    (tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.2 tendsto_id))).prod_left _

private theorem continuous_ofCylinder : Continuous (ofCylinder φ) := by
  have hcov : (⋃ n : ℤ, (univ : Set F) ×ˢ Icc (n : ℝ) (n + 1)) = univ := by
    refine eq_univ_of_forall fun p ↦ mem_iUnion.2 ⟨⌊p.2⌋, mem_univ _, Int.floor_le _, ?_⟩
    exact (Int.lt_floor_add_one _).le
  rw [← continuousOn_univ, ← hcov]
  refine locallyFinite_slab.continuousOn_iUnion (fun n ↦ isClosed_univ.prod isClosed_Icc)
    fun n ↦ ?_
  -- On each slab the map agrees with a continuous formula.
  have hc : Continuous fun p : F × ℝ ↦
      mk φ ((φ ^ (-n)) p.1) (projIcc 0 1 zero_le_one (p.2 - n)) :=
    (continuous_mk φ).comp (((φ ^ (-n)).continuous.comp continuous_fst).prodMk
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
        (continuous_snd.sub continuous_const)))
  exact hc.continuousOn.congr fun p hp ↦ ofCylinder_eq_of_mem_Icc φ n hp.2

/-- The map from the closed-interval model to the mapping torus, `[x, t] ↦ [x, t]`. -/
private def toMappingTorus : IntervalMappingTorus φ → MappingTorus φ :=
  lift φ (fun p ↦ MappingTorus.mk φ p.1 p.2) fun x ↦ by
    simpa using (MappingTorus.mk_apply_add_one φ x 0).symm

/-- In the mapping torus, `[φ^(-⌊t⌋) x, fract t] = [x, t]` for every real time `t`. -/
private theorem mappingTorus_mk_zpow_floor_fract (x : F) (t : ℝ) :
    MappingTorus.mk φ ((φ ^ (-⌊t⌋)) x) (Int.fract t) = MappingTorus.mk φ x t := by
  have h := MappingTorus.mk_vadd φ ⌊t⌋ ((φ ^ (-⌊t⌋)) x) (Int.fract t)
  simpa [zpow_apply_zpow_apply, Int.fract_add_floor] using h.symm

/-- **The closed-interval model is the mapping torus**: `[x, t] ↦ [x, t]` is a homeomorphism from
`(F × [0, 1]) / ((x, 0) ∼ (φ x, 1))` onto `TauCeti.MappingTorus φ`. Its inverse sends the class of
`(x, t)`, `t ∈ ℝ`, to `[φ^(-⌊t⌋) x, fract t]`. -/
def homeomorphMappingTorus : IntervalMappingTorus φ ≃ₜ MappingTorus φ where
  toFun := toMappingTorus φ
  invFun := MappingTorus.lift φ (ofCylinder φ) (ofCylinder_vadd φ)
  left_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
    simp only [toMappingTorus, lift_mk, MappingTorus.lift_mk]
    rw [ofCylinder_eq_of_mem_Icc φ 0 (by simp)]
    simp [projIcc_of_mem _ t.property]
  right_inv w := by
    obtain ⟨⟨x, t⟩, rfl⟩ := MappingTorus.mk_surjective φ w
    simp only [MappingTorus.lift_mk, ofCylinder, toMappingTorus, lift_mk]
    exact mappingTorus_mk_zpow_floor_fract φ x t
  continuous_toFun := continuous_lift φ _ <|
    (MappingTorus.continuous_mk φ).comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))
  continuous_invFun := MappingTorus.continuous_lift φ _ (continuous_ofCylinder φ)

/-- The homeomorphism with the mapping torus sends `[x, t]` to `[x, t]`. -/
@[simp]
theorem homeomorphMappingTorus_mk (x : F) (t : I) :
    homeomorphMappingTorus φ (mk φ x t) = MappingTorus.mk φ x t := (rfl)

/-- The inverse of the homeomorphism with the mapping torus sends `[x, t]`, for a time `t` in
`[0, 1]`, to `[x, t]`. -/
@[simp]
theorem homeomorphMappingTorus_symm_mk (x : F) (t : I) :
    (homeomorphMappingTorus φ).symm (MappingTorus.mk φ x t) = mk φ x t :=
  (homeomorphMappingTorus φ).symm_apply_eq.2 (homeomorphMappingTorus_mk φ x t).symm

/-- The inverse of the homeomorphism with the mapping torus sends `[x, t]`, for any real time `t`,
to `[φ^(-⌊t⌋) x, fract t]`. -/
theorem homeomorphMappingTorus_symm_mk_real (x : F) (t : ℝ) :
    (homeomorphMappingTorus φ).symm (MappingTorus.mk φ x t) =
      mk φ ((φ ^ (-⌊t⌋)) x) ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ := by
  rw [Homeomorph.symm_apply_eq, homeomorphMappingTorus_mk]
  exact (mappingTorus_mk_zpow_floor_fract φ x t).symm

/-- **The identifications of the closed-interval model.** Two points `[x, t]` and `[y, s]` agree
exactly when `(x, t) = (y, s)`, or the two points are a glued pair: `t = 0`, `s = 1` and `y = φ x`,
or `t = 1`, `s = 0` and `x = φ y`. -/
theorem mk_eq_mk_iff {x y : F} {t s : I} :
    mk φ x t = mk φ y s ↔
      x = y ∧ t = s ∨ t = 0 ∧ s = 1 ∧ y = φ x ∨ t = 1 ∧ s = 0 ∧ x = φ y := by
  constructor
  · intro h
    have h' := congrArg (homeomorphMappingTorus φ) h
    simp only [homeomorphMappingTorus_mk, MappingTorus.mk_eq_iff] at h'
    obtain ⟨n, hxy, hst⟩ := h'
    have ht₀ := unitInterval.nonneg t
    have ht₁ := unitInterval.le_one t
    have hs₀ := unitInterval.nonneg s
    have hs₁ := unitInterval.le_one s
    -- Two times in `[0, 1]` differ by an integer `n ∈ {-1, 0, 1}`.
    have hn : n = -1 ∨ n = 0 ∨ n = 1 := by
      have h₁ : (n : ℝ) ≤ 1 := by linarith
      have h₂ : ((-1 : ℤ) : ℝ) ≤ n := by push_cast; linarith
      have : n ≤ 1 := by exact_mod_cast h₁
      have : -1 ≤ n := by exact_mod_cast h₂
      omega
    rcases hn with rfl | rfl | rfl
    · push_cast at hst
      refine Or.inr (Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_, ?_⟩)
      · rw [Set.Icc.coe_zero]
        linarith
      · rw [Set.Icc.coe_one]
        linarith
      · simp [← hxy]
    · push_cast at hst
      exact Or.inl ⟨by simpa using hxy.symm, Subtype.ext (by linarith)⟩
    · push_cast at hst
      refine Or.inr (Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_, by simpa using hxy.symm⟩)
      · rw [Set.Icc.coe_one]
        linarith
      · rw [Set.Icc.coe_zero]
        linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · exact (mk_apply_one φ x).symm
    · exact mk_apply_one φ y

end IntervalMappingTorus

end TauCeti
