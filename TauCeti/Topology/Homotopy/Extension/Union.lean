/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Extension.Basic
import TauCeti.Topology.Category.TopCat.Pushout.Union
import TauCeti.Topology.Homotopy.Extension.NDRPair
import TauCeti.Topology.Homotopy.Extension.Pushout

/-!
# Unions of cofibrations

The union of two disjoint closed subsets which have the homotopy extension property has it as well
(`TauCeti.HasHomotopyExtensionProperty.union_of_disjoint`), the disjoint case of Lillig's union
theorem for closed cofibrations. In a Hausdorff space, every subset with the homotopy extension
property is closed. Both subsets carry NDR data (`TauCeti.nonempty_ndrPair_iff`), and their control
functions `u` and `v`, which vanish exactly on the two subsets, never vanish together. Two
homotopies which extend the given ones can then be slowed down to the constant homotopy according
to the value of `u / (u + v)`, and glued.

Conversely, let `A ⊆ X` be closed and `j : W → X` a closed embedding such that `j⁻¹(A)` has the
homotopy extension property in `W`. Then `A ∪ j(W)` is obtained from `A` by attaching `W` along a
cofibration, so `A` has the homotopy extension property in `X` as soon as `A ∪ j(W)` does
(`TauCeti.HasHomotopyExtensionProperty.of_union_range`).

## Main results

* `TauCeti.HasHomotopyExtensionProperty.union_of_disjoint`: the union of two disjoint closed subsets
  with the homotopy extension property has it.
* `TauCeti.HasHomotopyExtensionProperty.of_union_range`: the first member of a union `A ∪ j(W)` with
  the homotopy extension property has it, if `j⁻¹(A) ⊆ W` does.

## References

* J. Lillig, *A union theorem for cofibrations*, Arch. Math. (Basel) 24 (1973), 410–415.
-/

public section

open Set Topology unitInterval

namespace TauCeti

universe u

variable {X : Type u} [TopologicalSpace X] {A B : Set X}

/-- **Disjoint unions of closed cofibrations** (the disjoint case of Lillig's union theorem). The
union of two disjoint closed subsets which have the homotopy extension property has the homotopy
extension property. In a Hausdorff space, the closedness hypotheses follow from the homotopy
extension property (`TauCeti.HasHomotopyExtensionProperty.isClosed`). -/
theorem HasHomotopyExtensionProperty.union_of_disjoint
    (hA : HasHomotopyExtensionProperty A) (hB : HasHomotopyExtensionProperty B)
    (hAc : IsClosed A) (hBc : IsClosed B) (hAB : Disjoint A B) :
    HasHomotopyExtensionProperty (A ∪ B) := by
  classical
  refine hasHomotopyExtensionProperty_iff.2 fun f H hH ↦ ?_
  obtain ⟨GA, hGA₀, hGA⟩ := hA.exists_extension f
    (H.comp ((ContinuousMap.id I).prodMap (.inclusion subset_union_left))) fun a ↦ hH _
  obtain ⟨GB, hGB₀, hGB⟩ := hB.exists_extension f
    (H.comp ((ContinuousMap.id I).prodMap (.inclusion subset_union_right))) fun b ↦ hH _
  -- The control functions of NDR data for `A` and `B` vanish exactly there, so never together,
  -- and `w = u / (u + v)` is `0` on `A` and `1` on `B`.
  obtain ⟨NA⟩ := nonempty_ndrPair_iff.2 ⟨hAc, hA⟩
  obtain ⟨NB⟩ := nonempty_ndrPair_iff.2 ⟨hBc, hB⟩
  have hpos (x : X) : 0 < (NA.control x : ℝ) + NB.control x := by
    have hu₀ := unitInterval.nonneg (NA.control x)
    have hv₀ := unitInterval.nonneg (NB.control x)
    refine lt_of_le_of_ne (add_nonneg hu₀ hv₀) fun h ↦ ?_
    have hu : NA.control x = 0 := Subtype.ext (by rw [Icc.coe_zero]; linarith)
    have hv : NB.control x = 0 := Subtype.ext (by rw [Icc.coe_zero]; linarith)
    exact hAB.ne_of_mem ((NA.control_eq_zero_iff x).1 hu) ((NB.control_eq_zero_iff x).1 hv) rfl
  let w : C(X, ℝ) := ⟨fun x ↦ NA.control x / (NA.control x + NB.control x),
    Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (hpos x).ne'⟩
  have hwA {a : X} (ha : a ∈ A) : w a = 0 := by
    simp [w, (NA.control_eq_zero_iff a).2 ha]
  have hwB {b : X} (hb : b ∈ B) : w b = 1 := by
    have hv : (NB.control b : ℝ) = 0 := by simp [(NB.control_eq_zero_iff b).2 hb]
    have hu := hpos b
    rw [hv, add_zero] at hu
    simp only [w, ContinuousMap.coe_mk, hv, add_zero]
    exact div_self hu.ne'
  -- The time factors `u` and `v` are `1` on `A` and on `B`, and one of them vanishes at each point.
  let u : C(X, I) := ⟨fun x ↦ projIcc 0 1 zero_le_one (1 - 2 * w x), by fun_prop⟩
  let v : C(X, I) := ⟨fun x ↦ projIcc 0 1 zero_le_one (2 * w x - 1), by fun_prop⟩
  have hu (x : X) (hx : 1 / 2 ≤ w x) : u x = 0 := projIcc_of_le_left zero_le_one (by linarith)
  have hv (x : X) (hx : w x ≤ 1 / 2) : v x = 0 := projIcc_of_le_left zero_le_one (by linarith)
  have huA (a : X) (ha : a ∈ A) : u a = 1 := projIcc_of_right_le zero_le_one (by simp [hwA ha])
  have hvB (b : X) (hb : b ∈ B) : v b = 1 := projIcc_of_right_le zero_le_one (by norm_num [hwB hb])
  refine ⟨⟨fun p ↦ if w p.2 ≤ 1 / 2 then GA (p.1 * u p.2, p.2) else GB (p.1 * v p.2, p.2),
    Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun p hp ↦ ?_⟩,
      fun x ↦ ?_, ?_⟩
  · rw [hu _ hp.ge, hv _ hp.le, mul_zero, hGA₀, hGB₀]
  · simp [hGA₀, hGB₀]
  · rintro t ⟨x, hx | hx⟩
    · have hw : w x ≤ 1 / 2 := by norm_num [hwA hx]
      simp only [ContinuousMap.coe_mk, hw, ite_true, huA x hx, mul_one]
      exact hGA t ⟨x, hx⟩
    · have hw : ¬ w x ≤ 1 / 2 := by norm_num [hwB hx]
      simp only [ContinuousMap.coe_mk, hw, ite_false, hvB x hx, mul_one]
      exact hGB t ⟨x, hx⟩

/-- **The first member of a union is a cofibration.** Let `A ⊆ X` be closed and `j : W → X` a closed
embedding such that `j⁻¹(A) ⊆ W` has the homotopy extension property. If `A ∪ j(W)` has the
homotopy extension property in `X`, then so does `A`. -/
theorem HasHomotopyExtensionProperty.of_union_range {W : Type u} [TopologicalSpace W] {j : C(W, X)}
    (h : HasHomotopyExtensionProperty (A ∪ range j)) (hA : IsClosed A) (hj : IsClosedEmbedding j)
    (hW : HasHomotopyExtensionProperty (j ⁻¹' A)) : HasHomotopyExtensionProperty A := by
  have hk := (isPushout_union_range hA hj).hasHomotopyExtensionProperty_range_inr
    IsEmbedding.subtypeVal (Subtype.range_coe.symm ▸ hW)
  have := hk.image_of_isEmbedding (IsEmbedding.subtypeVal (p := (· ∈ A ∪ range j)))
    (Subtype.range_coe.symm ▸ h)
  convert this using 1
  ext x
  constructor
  · exact fun hx ↦ ⟨⟨x, .inl hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact a.property

end TauCeti
