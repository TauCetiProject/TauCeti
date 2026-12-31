/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Order.Circular.CyclicSucc
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Data.Fintype.Lattice
import TauCeti.Algebra.Order.ToIntervalMod

/-!
# Positive arcs of a circle

From a point `θ` of the circle `𝕜 / pℤ`, for `p > 0` in an Archimedean ordered additive group `𝕜`
such as `ℝ`, one reaches a point `φ` by moving in the positive direction through a unique distance
in `(0, p]`, the length `AddCircle.positiveArcLength θ φ` of the positive arc from `θ` to `φ`. The
convention at `φ = θ` is a full turn, of length `p`, rather than the constant path. It is the one
that suits finite nonempty sets of points on a circle: the arcs from the points of such a set to
their cyclic successors (`Set.cyclicSucc`) then cover the circle once, also when the set has a
single point.

On the circle `ℝ / pℤ`, the path `AddCircle.positiveArc θ φ` runs along this arc at constant speed.
Two consecutive arcs whose lengths add up to at most `p` concatenate to the arc between their
extreme ends, up to homotopy (`AddCircle.positiveArc_trans_homotopic`): both lift to paths of `ℝ`
with the same ends.

## Main declarations

* `AddCircle.positiveArcLength`: the length in `(0, p]` of the positive arc between two points.
* `AddCircle.positiveArc`: the positive arc between two points, as a path.
* `AddCircle.sbtw_iff_positiveArcLength_lt`: a point lies strictly between `θ` and `φ ≠ θ` exactly
  when the arc from `θ` reaches it before `φ`.
* `AddCircle.positiveArcLength_cyclicSucc_add`: the arc from a point of a finite set to another one
  passes through the cyclic successor of the first.
* `AddCircle.positiveArc_cyclicSucc_notMem` and `AddCircle.positiveArc_cyclicSucc_eq_iff`: the arcs
  from the points of a finite set to their cyclic successors do not overlap, and meet the set only
  in their ends.
* `AddCircle.exists_positiveArc_cyclicSucc_eq`: these arcs cover the circle, for a nonempty set.
* `AddCircle.positiveArc_trans_homotopic`: concatenation of consecutive arcs.
-/

public section

noncomputable section

open Set unitInterval

namespace AddCircle

section Length

variable {𝕜 : Type*} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] [Archimedean 𝕜]
  {p : 𝕜} [hp : Fact (0 < p)]

/-! ### The length of a positive arc -/

/-- The length of the positive arc from `θ` to `φ`: the representative of `φ - θ` in `(0, p]`. For
`φ = θ` the arc is the whole circle, of length `p`. -/
def positiveArcLength (θ φ : AddCircle p) : 𝕜 :=
  equivIoc p 0 (φ - θ)

theorem positiveArcLength_pos (θ φ : AddCircle p) : 0 < positiveArcLength θ φ :=
  (equivIoc p 0 (φ - θ)).property.1

theorem positiveArcLength_le (θ φ : AddCircle p) : positiveArcLength θ φ ≤ p :=
  (equivIoc p 0 (φ - θ)).property.2.trans_eq (zero_add p)

@[simp]
theorem coe_positiveArcLength (θ φ : AddCircle p) :
    ((positiveArcLength θ φ : 𝕜) : AddCircle p) = φ - θ :=
  (equivIoc p 0).symm_apply_apply (φ - θ)

/-- The length of the positive arc from `θ` to `φ` is the only number of `(0, p]` representing
`φ - θ`. -/
theorem positiveArcLength_eq_of_coe_eq {θ φ : AddCircle p} {d : 𝕜} (hd₀ : 0 < d) (hd : d ≤ p)
    (h : (d : AddCircle p) = φ - θ) : positiveArcLength θ φ = d := by
  rw [positiveArcLength, ← h, equivIoc_coe_of_mem ⟨hd₀, by rwa [zero_add]⟩]

@[simp]
theorem positiveArcLength_self (θ : AddCircle p) : positiveArcLength θ θ = p :=
  positiveArcLength_eq_of_coe_eq hp.out le_rfl (by rw [coe_period, sub_self])

/-- The positive arc from `θ` to `θ + d`, for `0 < d ≤ p`, has length `d`. -/
theorem positiveArcLength_self_add (θ : AddCircle p) {d : 𝕜} (hd₀ : 0 < d) (hd : d ≤ p) :
    positiveArcLength θ (θ + d) = d :=
  positiveArcLength_eq_of_coe_eq hd₀ hd (add_sub_cancel_left _ _).symm

/-- If the positive arc from `θ` reaches `ψ` before `φ`, then it is made of the arc from `θ` to `ψ`
and the arc from `ψ` to `φ`. -/
theorem positiveArcLength_add_of_lt {θ ψ φ : AddCircle p}
    (h : positiveArcLength θ ψ < positiveArcLength θ φ) :
    positiveArcLength θ ψ + positiveArcLength ψ φ = positiveArcLength θ φ := by
  rw [positiveArcLength_eq_of_coe_eq (θ := ψ) (φ := φ) (sub_pos.2 h)
    ((sub_le_self _ (positiveArcLength_pos θ ψ).le).trans (positiveArcLength_le θ φ))
    (by rw [coe_sub, coe_positiveArcLength, coe_positiveArcLength]; abel), add_sub_cancel]

/-- **Strict betweenness in terms of arcs**: a point `ψ` lies strictly between `θ` and `φ ≠ θ` in
the circular order exactly when the positive arc from `θ` reaches `ψ` before `φ`. -/
theorem sbtw_iff_positiveArcLength_lt {θ ψ φ : AddCircle p} (hφ : φ ≠ θ) :
    sbtw θ ψ φ ↔ positiveArcLength θ ψ < positiveArcLength θ φ := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hlt : positiveArcLength (a : AddCircle p) φ < p :=
    (positiveArcLength_le _ φ).lt_of_ne fun e ↦ hφ <| by
      have := coe_positiveArcLength (a : AddCircle p) φ
      rwa [e, coe_period, eq_comm, sub_eq_zero] at this
  have hcoe (χ : AddCircle p) :
      ((a + positiveArcLength (a : AddCircle p) χ : 𝕜) : AddCircle p) = χ := by
    rw [coe_add, coe_positiveArcLength, add_sub_cancel]
  have key := QuotientAddGroup.sbtw_coe_add_iff (a := a) (b := a + positiveArcLength a ψ)
    (positiveArcLength_pos (a : AddCircle p) φ) hlt
  rw [hcoe, hcoe] at key
  refine key.trans ?_
  have h₀ := positiveArcLength_pos (a : AddCircle p) ψ
  rcases (positiveArcLength_le (a : AddCircle p) ψ).lt_or_eq with hψp | hψp
  · rw [(toIcoMod_eq_self hp.out).2 ⟨le_add_of_nonneg_right h₀.le, add_lt_add_right hψp a⟩,
      lt_add_iff_pos_right, add_lt_add_iff_left, and_iff_right h₀]
  · rw [hψp, toIcoMod_add_right, toIcoMod_apply_left]
    exact iff_of_false (fun h ↦ h.1.false) hlt.not_gt

/-! ### Arcs to the cyclic successor -/

section CyclicSucc

variable {s : Set (AddCircle p)} [Finite s]

/-- The positive arc from a point of a finite set reaches the cyclic successor of the point no
later than any point of the set. -/
theorem positiveArcLength_cyclicSucc_le (θ φ : s) :
    positiveArcLength (θ : AddCircle p) (s.cyclicSucc θ) ≤
      positiveArcLength (θ : AddCircle p) φ := by
  by_contra! h
  by_cases hs : s.cyclicSucc θ = θ
  · obtain rfl : φ = θ := Subtype.ext (cyclicSucc_eq_self_iff.1 hs φ.property θ.property)
    exact h.ne' (by rw [hs])
  · exact not_sbtw_cyclicSucc θ φ.property
      ((sbtw_iff_positiveArcLength_lt fun e ↦ hs (Subtype.ext e)).2 h)

/-- The positive arc from a point `θ` of a finite set to a point `φ` of the set other than the
cyclic successor of `θ` passes through the successor. -/
theorem positiveArcLength_cyclicSucc_add {θ φ : s} (h : s.cyclicSucc θ ≠ φ) :
    positiveArcLength (θ : AddCircle p) (s.cyclicSucc θ) +
      positiveArcLength (s.cyclicSucc θ : AddCircle p) φ =
        positiveArcLength (θ : AddCircle p) φ := by
  refine positiveArcLength_add_of_lt ((positiveArcLength_cyclicSucc_le θ φ).lt_of_ne fun e ↦ h ?_)
  have := congrArg ((↑) : 𝕜 → AddCircle p) e
  rw [coe_positiveArcLength, coe_positiveArcLength, sub_left_inj] at this
  exact Subtype.ext this

/-- The cyclic successor of a point `θ` of a finite set `s` is `θ + d` when `θ + d` is the first
point of `s` that one meets when moving from `θ` in the positive direction. -/
theorem cyclicSucc_eq_add_of_forall_notMem (θ : s) {d : 𝕜} (hd₀ : 0 < d) (hd : d ≤ p)
    (hmem : (θ : AddCircle p) + d ∈ s)
    (h : ∀ t : 𝕜, 0 < t → t < d → (θ : AddCircle p) + t ∉ s) :
    (s.cyclicSucc θ : AddCircle p) = θ + d := by
  have hcoe : (θ : AddCircle p) + positiveArcLength (θ : AddCircle p) (s.cyclicSucc θ) =
      s.cyclicSucc θ := by rw [coe_positiveArcLength, add_sub_cancel]
  have hle := positiveArcLength_cyclicSucc_le θ ⟨_, hmem⟩
  rw [positiveArcLength_self_add _ hd₀ hd] at hle
  rcases hle.lt_or_eq with hlt | heq
  · exact (h _ (positiveArcLength_pos _ _) hlt
      (hcoe.symm ▸ (s.cyclicSucc θ).property : (θ : AddCircle p) + _ ∈ s)).elim
  · rw [← heq, hcoe]

end CyclicSucc

end Length

/-! ### The path along a positive arc -/

variable {p : ℝ} [Fact (0 < p)]

/-- The positive arc from `θ` to `φ`, run at constant speed; for `φ = θ` it is one full positive
turn. -/
def positiveArc (θ φ : AddCircle p) : Path θ φ where
  toFun t := θ + ((t * positiveArcLength θ φ : ℝ) : AddCircle p)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp]
theorem positiveArc_apply (θ φ : AddCircle p) (t : I) :
    positiveArc θ φ t = θ + ((t * positiveArcLength θ φ : ℝ) : AddCircle p) :=
  (rfl)

/-! ### The arcs of a finite set -/

section Interior

variable {s : Set (AddCircle p)} [Finite s]

/-- The interior of the positive arc from a point of a finite set to its cyclic successor contains
no point of the set. -/
theorem positiveArc_cyclicSucc_notMem (θ : s) {t : I} (ht₀ : 0 < t) (ht₁ : t < 1) :
    positiveArc (θ : AddCircle p) (s.cyclicSucc θ) t ∉ s := by
  intro h
  have hL := positiveArcLength_pos (θ : AddCircle p) (s.cyclicSucc θ)
  have hlt : t * positiveArcLength (θ : AddCircle p) (s.cyclicSucc θ) <
      positiveArcLength (θ : AddCircle p) (s.cyclicSucc θ) := mul_lt_of_lt_one_left hL ht₁
  have hle := positiveArcLength_cyclicSucc_le θ ⟨_, h⟩
  simp only [positiveArc_apply] at hle
  rw [positiveArcLength_self_add _ (mul_pos (Subtype.coe_lt_coe.2 ht₀) hL)
    (hlt.le.trans (positiveArcLength_le _ _))] at hle
  exact hle.not_gt hlt

/-- **The arcs of a finite set of points do not overlap.** An interior point of the positive arc
from a point of a finite set to its cyclic successor lies on no other such arc, and is passed only
once. -/
theorem positiveArc_cyclicSucc_eq_iff {θ θ' : s} {t t' : I} (ht₀ : 0 < t) (ht₁ : t < 1) :
    positiveArc (θ' : AddCircle p) (s.cyclicSucc θ') t' =
      positiveArc (θ : AddCircle p) (s.cyclicSucc θ) t ↔ θ' = θ ∧ t' = t := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hmem := positiveArc_cyclicSucc_notMem θ ht₀ ht₁
  have ht₀' : 0 < t' := unitInterval.pos_iff_ne_zero.2 (by
    rintro rfl
    exact hmem (h ▸ by simp))
  have ht₁' : t' < 1 := unitInterval.lt_one_iff_ne_one.2 (by
    rintro rfl
    exact hmem (h ▸ by simp))
  -- If the distances run along the two arcs differed, the longer arc would contain the starting
  -- point of the other one in its interior.
  have key {φ φ' : s} {u u' : I} (hu : 0 < u) (hu' : u' < 1)
      (h : positiveArc (φ' : AddCircle p) (s.cyclicSucc φ') u' =
        positiveArc (φ : AddCircle p) (s.cyclicSucc φ) u) :
      u' * positiveArcLength (φ' : AddCircle p) (s.cyclicSucc φ') ≤
        u * positiveArcLength (φ : AddCircle p) (s.cyclicSucc φ) := by
    by_contra! hlt
    have hL := positiveArcLength_pos (φ : AddCircle p) (s.cyclicSucc φ)
    have hL' := positiveArcLength_pos (φ' : AddCircle p) (s.cyclicSucc φ')
    have hd : u' * positiveArcLength (φ' : AddCircle p) (s.cyclicSucc φ') -
        u * positiveArcLength (φ : AddCircle p) (s.cyclicSucc φ) <
          positiveArcLength (φ' : AddCircle p) (s.cyclicSucc φ') :=
      (sub_lt_self _ (mul_pos (Subtype.coe_lt_coe.2 hu) hL)).trans
        (mul_lt_of_lt_one_left hL' hu')
    rw [positiveArc_apply, positiveArc_apply] at h
    refine (positiveArcLength_cyclicSucc_le φ' φ).not_gt ?_
    rwa [positiveArcLength_eq_of_coe_eq (sub_pos.2 hlt) (hd.le.trans (positiveArcLength_le _ _))
      (by rw [coe_sub, sub_eq_sub_iff_add_eq_add, add_comm, h, add_comm])]
  have hlen := (key ht₀ ht₁' h).antisymm (key ht₀' ht₁ h.symm)
  obtain rfl : θ' = θ := Subtype.ext (by simpa [positiveArc_apply, hlen] using h)
  exact ⟨rfl, Subtype.ext (mul_right_cancel₀ (positiveArcLength_pos _ _).ne' hlen)⟩

/-- **The arcs of a nonempty finite set cover the circle.** Every point of the circle lies on the
positive arc from some point of the set to its cyclic successor. -/
theorem exists_positiveArc_cyclicSucc_eq (hs : s.Nonempty) (θ : AddCircle p) :
    ∃ (φ : s) (t : I), positiveArc (φ : AddCircle p) (s.cyclicSucc φ) t = θ := by
  have := hs.to_subtype
  -- Start from the point of `s` from which `θ` is reached first.
  obtain ⟨φ, hφ⟩ :=
    Finite.exists_min fun φ : s ↦ positiveArcLength (φ : AddCircle p) θ
  have hle : positiveArcLength (φ : AddCircle p) θ ≤
      positiveArcLength (φ : AddCircle p) (s.cyclicSucc φ) := by
    by_contra! h
    have := positiveArcLength_add_of_lt h
    linarith [hφ (s.cyclicSucc φ), positiveArcLength_pos (φ : AddCircle p) (s.cyclicSucc φ)]
  have hL := positiveArcLength_pos (φ : AddCircle p) (s.cyclicSucc φ)
  refine ⟨φ, ⟨_, div_nonneg (positiveArcLength_pos (φ : AddCircle p) θ).le hL.le,
    (div_le_one hL).2 hle⟩, ?_⟩
  rw [positiveArc_apply, div_mul_cancel₀ _ hL.ne', coe_positiveArcLength, add_sub_cancel]

end Interior

/-- **Concatenation of arcs.** Two consecutive positive arcs whose lengths add up to the length of
the arc between their extreme ends concatenate to that arc, up to homotopy. -/
theorem positiveArc_trans_homotopic {θ ψ φ : AddCircle p}
    (h : positiveArcLength θ ψ + positiveArcLength ψ φ = positiveArcLength θ φ) :
    ((positiveArc θ ψ).trans (positiveArc ψ φ)).Homotopic (positiveArc θ φ) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  let a := positiveArcLength (x : AddCircle p) ψ
  let b := positiveArcLength (x : AddCircle p) φ
  have ha : ((x + a : ℝ) : AddCircle p) = ψ := by
    rw [coe_add, coe_positiveArcLength, add_sub_cancel]
  have hb : ((x + b : ℝ) : AddCircle p) = φ := by
    rw [coe_add, coe_positiveArcLength, add_sub_cancel]
  let π : C(ℝ, AddCircle p) := ⟨(↑), AddCircle.continuous_mk' p⟩
  have hπ (s : ℝ) : π s = (s : AddCircle p) := rfl
  have key := (SimplyConnectedSpace.paths_homotopic
    ((Path.segment x (x + a)).trans (Path.segment (x + a) (x + b))) (Path.segment x (x + b))).map π
  have h₁ : (positiveArc (x : AddCircle p) ψ).trans (positiveArc ψ φ) =
      (((Path.segment x (x + a)).trans (Path.segment (x + a) (x + b))).map π.continuous).cast
        rfl hb.symm := by
    ext t
    simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs
    · simp [Path.segment_apply, AffineMap.lineMap_apply, hπ, a, add_comm]
    · have hab : positiveArcLength ψ φ = b - a := (add_sub_cancel_left a _).symm.trans (by rw [h])
      rw [positiveArc_apply, hab, ← ha]
      simp [Path.segment_apply, AffineMap.lineMap_apply, hπ, add_comm]
  have h₂ : positiveArc (x : AddCircle p) φ =
      ((Path.segment x (x + b)).map π.continuous).cast rfl hb.symm := by
    ext t
    simp [Path.segment_apply, AffineMap.lineMap_apply, hπ, b, add_comm]
  rw [h₁, h₂]
  exact key.pathCast rfl hb.symm

end AddCircle
