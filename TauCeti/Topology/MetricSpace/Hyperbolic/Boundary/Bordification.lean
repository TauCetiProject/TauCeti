/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Topology.MetricSpace.Hyperbolic.Boundary.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The Gromov bordification and the extended Gromov product

The *Gromov bordification* of a pseudometric space `X` is the disjoint union of `X` and its Gromov
boundary. A point of `X` is represented by the sequences that converge to it, and a point of the
boundary by its members. The *extended Gromov product* `(a | b)_p` of two points of the
bordification is the infimum of `liminf (x n | y n)_p` over the sequences `x` and `y` that represent
`a` and `b`. It takes values in `[0, ∞]`.

## Main definitions

* `Metric.GromovBordification X`: the Gromov bordification.
* `Metric.GromovBordification.IsRepresentedBy`: the sequences that represent a point.
* `Metric.extGromovProduct`: the extended Gromov product.

## Main results

* `Metric.extGromovProduct_ofSpace_ofSpace`: the extended product restricts to the Gromov product on
  `X`.
* `Metric.extGromovProduct_ofBoundary_eq_top_iff`: in a Gromov hyperbolic space, the product of two
  boundary points is infinite if and only if they are equal.
* `Metric.extGromovProduct_le_add_edist_basepoint`, `Metric.extGromovProduct_ofSpace_le_add_edist`:
  the extended product is `1`-Lipschitz in the base point and in points of `X`.
* `Metric.IsHyperbolicWith.min_extGromovProduct_le`: Gromov's inequality on the bordification, with
  the constant of `X`.
* `Metric.IsHyperbolicWith.liminf_le_extGromovProduct_add`: in a `δ`-hyperbolic space, along
  any two representing sequences the lower limit of the Gromov products exceeds the extended product
  by at most `2δ`.
* `Metric.IsHyperbolicWith.extGromovProduct_eq_liminf`: in a `0`-hyperbolic space, the extended
  product can be computed along any two representing sequences.
* `Metric.extGromovProduct_eq_iInf_liminf_prod`: the lower limit over pairs of indices `(m, n)`
  gives the same infimum.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §11.12, Exercise 11.99 and Lemma 11.100.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {p q : X} {x y : ℕ → X}

/-- The *Gromov bordification* of `X`: the disjoint union of `X` and its Gromov boundary. -/
inductive GromovBordification (X : Type*) [PseudoMetricSpace X]
  /-- A point of the space, as a point of its bordification. -/
  | ofSpace (x : X)
  /-- A point of the Gromov boundary, as a point of the bordification. -/
  | ofBoundary (ξ : GromovBoundary X)

namespace GromovBordification

theorem ofSpace_injective : Function.Injective (ofSpace : X → GromovBordification X) :=
  fun _ _ ↦ ofSpace.inj

theorem ofBoundary_injective : Function.Injective (ofBoundary (X := X)) :=
  fun _ _ ↦ ofBoundary.inj

/-- The points of the bordification that are not in the space are the boundary points. -/
@[simp]
theorem compl_range_ofSpace :
    (Set.range (ofSpace : X → GromovBordification X))ᶜ = Set.range ofBoundary := by
  ext a
  cases a <;> simp

/-- The sequences that represent a point of the bordification: those converging to a point of the
space, and the members of a point of the boundary. -/
def IsRepresentedBy : GromovBordification X → (ℕ → X) → Prop
  | ofSpace y, x => Tendsto x atTop (𝓝 y)
  | ofBoundary ξ, x => ∃ hx : ConvergesAtInfinity x, GromovBoundary.mk x hx = ξ

@[simp]
theorem isRepresentedBy_ofSpace {y : X} : (ofSpace y).IsRepresentedBy x ↔ Tendsto x atTop (𝓝 y) :=
  Iff.rfl

@[simp]
theorem isRepresentedBy_ofBoundary {ξ : GromovBoundary X} : (ofBoundary ξ).IsRepresentedBy x ↔
    ∃ hx : ConvergesAtInfinity x, GromovBoundary.mk x hx = ξ :=
  Iff.rfl

/-- In a Gromov hyperbolic space, a sequence represents the class of a sequence `y` if and only if
it converges at infinity and is equivalent to `y`. -/
theorem isRepresentedBy_ofBoundary_mk (h : IsGromovHyperbolic X) {hy : ConvergesAtInfinity y} :
    (ofBoundary (.mk y hy)).IsRepresentedBy x ↔
      ConvergesAtInfinity x ∧ EquivalentAtInfinity x y := by
  simp [isRepresentedBy_ofBoundary, GromovBoundary.mk_eq_mk_iff h]

theorem isRepresentedBy_const (y : X) : (ofSpace y).IsRepresentedBy fun _ ↦ y :=
  isRepresentedBy_ofSpace.2 tendsto_const_nhds

/-- A sequence that converges at infinity represents its class. -/
theorem isRepresentedBy_mk (hx : ConvergesAtInfinity x) :
    (ofBoundary (.mk x hx)).IsRepresentedBy x :=
  isRepresentedBy_ofBoundary.2 ⟨hx, rfl⟩

/-- Every point of the bordification is represented by a sequence. -/
theorem exists_isRepresentedBy (a : GromovBordification X) : ∃ x, a.IsRepresentedBy x := by
  cases a with
  | ofSpace y => exact ⟨_, isRepresentedBy_const y⟩
  | ofBoundary ξ => cases ξ with | mk x hx => exact ⟨x, isRepresentedBy_mk hx⟩

/-- Subsequences of a sequence that represents a point represent the same point. -/
theorem IsRepresentedBy.comp_tendsto {a : GromovBordification X} (hx : a.IsRepresentedBy x)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : a.IsRepresentedBy (x ∘ φ) := by
  cases a with
  | ofSpace y => exact isRepresentedBy_ofSpace.2 ((isRepresentedBy_ofSpace.1 hx).comp hφ)
  | ofBoundary ξ =>
    obtain ⟨hx', rfl⟩ := isRepresentedBy_ofBoundary.1 hx
    exact isRepresentedBy_ofBoundary.2 ⟨hx'.comp_tendsto hφ,
      GromovBoundary.mk_eq_mk (hx'.equivalentAtInfinity_comp hφ tendsto_id)⟩

end GromovBordification

open GromovBordification

variable {a b c : GromovBordification X}

/-! ### The extended Gromov product -/

/-- The *extended Gromov product* `(a | b)_p` of two points of the Gromov bordification: the infimum
of `liminf (x n | y n)_p` over the sequences `x` and `y` that represent `a` and `b`. -/
noncomputable def extGromovProduct (p : X) (a b : GromovBordification X) : ℝ≥0∞ :=
  ⨅ (x : ℕ → X) (_ : a.IsRepresentedBy x) (y : ℕ → X) (_ : b.IsRepresentedBy y),
    liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (x n) (y n))) atTop

/-- The characterization of the extended Gromov product as a greatest lower bound. -/
theorem le_extGromovProduct_iff {r : ℝ≥0∞} : r ≤ extGromovProduct p a b ↔
    ∀ x y, a.IsRepresentedBy x → b.IsRepresentedBy y →
      r ≤ liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (x n) (y n))) atTop := by
  simp only [extGromovProduct, le_iInf_iff]
  exact ⟨fun h x y hx hy ↦ h x hx y hy, fun h x hx y hy ↦ h x y hx hy⟩

/-- The extended Gromov product is at most the lower limit along representing sequences. -/
theorem extGromovProduct_le_liminf (hx : a.IsRepresentedBy x) (hy : b.IsRepresentedBy y) :
    extGromovProduct p a b ≤ liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (x n) (y n))) atTop :=
  le_extGromovProduct_iff.1 le_rfl x y hx hy

/-- A bound for the extended Gromov product with an additive error can be checked along representing
sequences. -/
theorem le_extGromovProduct_add_iff {r s : ℝ≥0∞} : r ≤ extGromovProduct p a b + s ↔
    ∀ x y, a.IsRepresentedBy x → b.IsRepresentedBy y →
      r ≤ liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (x n) (y n)) + s) atTop := by
  simp only [← tsub_le_iff_right, le_extGromovProduct_iff,
    liminf_add_const atTop _ s (by isBoundedDefault) (by isBoundedDefault)]

/-- The extended Gromov product is symmetric. -/
theorem extGromovProduct_comm (p : X) (a b : GromovBordification X) :
    extGromovProduct p a b = extGromovProduct p b a := by
  suffices H : ∀ a b : GromovBordification X, extGromovProduct p a b ≤ extGromovProduct p b a from
    (H a b).antisymm (H b a)
  refine fun a b ↦ le_extGromovProduct_iff.2 fun y x hy hx ↦ ?_
  simpa only [gromovProduct_comm p (y _)] using extGromovProduct_le_liminf hx hy

/-- On the space itself, the extended Gromov product is the Gromov product. -/
@[simp]
theorem extGromovProduct_ofSpace_ofSpace (p y z : X) :
    extGromovProduct p (ofSpace y) (ofSpace z) = ENNReal.ofReal (gromovProduct p y z) := by
  refine le_antisymm ?_ (le_extGromovProduct_iff.2 fun x x' hx hx' ↦ ?_)
  · simpa using extGromovProduct_le_liminf (p := p) (isRepresentedBy_const y)
      (isRepresentedBy_const z)
  · have hcont : Continuous fun w : X × X ↦ ENNReal.ofReal (gromovProduct p w.1 w.2) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact ((hcont.tendsto (y, z)).comp
      ((isRepresentedBy_ofSpace.1 hx).prodMk_nhds (isRepresentedBy_ofSpace.1 hx'))).liminf_eq.ge

/-- The extended Gromov product with a point of the space is at most the distance of that point from
the base point. -/
theorem extGromovProduct_ofSpace_le_edist (p : X) (a : GromovBordification X) (y : X) :
    extGromovProduct p a (ofSpace y) ≤ edist p y := by
  obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
  refine (extGromovProduct_le_liminf hx (isRepresentedBy_const y)).trans ?_
  refine liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (gromovProduct_le_dist_right p (x n) y)

/-- The extended Gromov product with the base point vanishes. -/
@[simp]
theorem extGromovProduct_self_right (p : X) (a : GromovBordification X) :
    extGromovProduct p a (ofSpace p) = 0 := by
  simpa using extGromovProduct_ofSpace_le_edist p a p

/-- The extended Gromov product of the base point with any point vanishes. -/
@[simp]
theorem extGromovProduct_self_left (p : X) (a : GromovBordification X) :
    extGromovProduct p (ofSpace p) a = 0 := by
  rw [extGromovProduct_comm, extGromovProduct_self_right]

/-- The extended Gromov product with a point of the space is finite. -/
@[simp]
theorem extGromovProduct_ofSpace_ne_top (p : X) (a : GromovBordification X) (y : X) :
    extGromovProduct p a (ofSpace y) ≠ ∞ :=
  ne_top_of_le_ne_top (edist_ne_top p y) (extGromovProduct_ofSpace_le_edist p a y)

/-- The extended Gromov product of a point of the space with any point is finite. -/
@[simp]
theorem extGromovProduct_ofSpace_left_ne_top (p y : X) (a : GromovBordification X) :
    extGromovProduct p (ofSpace y) a ≠ ∞ := by
  simp [extGromovProduct_comm p (ofSpace y)]

/-- The extended Gromov product is `1`-Lipschitz in the base point. -/
theorem extGromovProduct_le_add_edist_basepoint (p q : X) (a b : GromovBordification X) :
    extGromovProduct p a b ≤ extGromovProduct q a b + edist p q := by
  refine le_extGromovProduct_add_iff.2 fun x y hx hy ↦ ?_
  refine (extGromovProduct_le_liminf hx hy).trans (liminf_le_liminf (.of_forall fun n ↦ ?_))
  rw [edist_dist, ← ENNReal.ofReal_add (gromovProduct_nonneg _ _ _) dist_nonneg, add_comm]
  exact ENNReal.ofReal_le_ofReal (gromovProduct_le_dist_add_gromovProduct p q (x n) (y n))

/-- The extended Gromov product is `1`-Lipschitz in points of the space. -/
theorem extGromovProduct_ofSpace_le_add_edist (p : X) (a : GromovBordification X) (y z : X) :
    extGromovProduct p a (ofSpace y) ≤ extGromovProduct p a (ofSpace z) + edist y z := by
  refine le_extGromovProduct_add_iff.2 fun x z' hx hz' ↦ ?_
  -- Compare `(x n | y)` with `(x n | z' n)`, where `z' n` tends to `z`.
  have hz : Tendsto (fun n ↦ edist z (z' n)) atTop (𝓝 0) := by
    simpa only [edist_comm z] using tendsto_iff_edist_tendsto_0.1 (isRepresentedBy_ofSpace.1 hz')
  rw [← ENNReal.liminf_add_of_right_tendsto_zero hz]
  refine (extGromovProduct_le_liminf hx (isRepresentedBy_const y)).trans
    (liminf_le_liminf (.of_forall fun n ↦ ?_))
  rw [Pi.add_apply, add_assoc]
  refine le_trans ?_ (add_le_add_right (edist_triangle y z (z' n)) _)
  rw [edist_dist, ← ENNReal.ofReal_add (gromovProduct_nonneg _ _ _) dist_nonneg]
  exact ENNReal.ofReal_le_ofReal
    (sub_le_iff_le_add'.1 (abs_le.1 (abs_gromovProduct_sub_gromovProduct_le_dist_right ..)).2)

/-- The extended Gromov product is continuous in points of the space. -/
theorem continuous_extGromovProduct_ofSpace (p : X) (a : GromovBordification X) :
    Continuous fun y ↦ extGromovProduct p a (ofSpace y) :=
  continuous_of_le_add_edist 1 ENNReal.one_ne_top fun y z ↦ by
    simpa using extGromovProduct_ofSpace_le_add_edist p a y z

/-- If the extended Gromov product of two boundary points is infinite, they are equal. -/
theorem eq_of_extGromovProduct_ofBoundary_eq_top {ξ η : GromovBoundary X}
    (h : extGromovProduct p (ofBoundary ξ) (ofBoundary η) = ∞) : ξ = η := by
  cases ξ with | mk x hx
  cases η with | mk y hy
  refine GromovBoundary.mk_eq_mk ((equivalentAtInfinity_iff p).2 (ENNReal.tendsto_ofReal_nhds_top.1
    (tendsto_of_le_liminf_of_limsup_le ?_ le_top)))
  exact h.ge.trans (extGromovProduct_le_liminf (isRepresentedBy_mk hx) (isRepresentedBy_mk hy))

/-- In a Gromov hyperbolic space, the extended Gromov product of two boundary points is infinite if
and only if they are equal. -/
@[simp]
theorem extGromovProduct_ofBoundary_eq_top_iff (h : IsGromovHyperbolic X) {ξ η : GromovBoundary X} :
    extGromovProduct p (ofBoundary ξ) (ofBoundary η) = ∞ ↔ ξ = η := by
  refine ⟨eq_of_extGromovProduct_ofBoundary_eq_top, ?_⟩
  rintro rfl
  refine top_le_iff.1 (le_extGromovProduct_iff.2 fun x y hx hy ↦ ?_)
  obtain ⟨hx, rfl⟩ := isRepresentedBy_ofBoundary.1 hx
  obtain ⟨hy, hxy⟩ := isRepresentedBy_ofBoundary.1 hy
  have := ((GromovBoundary.mk_eq_mk_iff h).1 hxy).symm.tendsto p
  exact (ENNReal.tendsto_ofReal_nhds_top.2 this).liminf_eq.ge

/-- In a Gromov hyperbolic space, the extended Gromov product of a boundary point with itself is
infinite. -/
@[simp]
theorem extGromovProduct_ofBoundary_self (h : IsGromovHyperbolic X) (p : X) (ξ : GromovBoundary X) :
    extGromovProduct p (ofBoundary ξ) (ofBoundary ξ) = ∞ :=
  (extGromovProduct_ofBoundary_eq_top_iff h).2 rfl

/-! ### Gromov's inequality -/

/-- **Gromov's inequality on the bordification**, with the hyperbolicity constant of the space. -/
theorem IsHyperbolicWith.min_extGromovProduct_le (h : IsHyperbolicWith X δ) (p : X)
    (a b c : GromovBordification X) :
    min (extGromovProduct p a b) (extGromovProduct p b c) ≤
      extGromovProduct p a c + ENNReal.ofReal δ := by
  have : Nonempty X := ⟨p⟩
  obtain ⟨y, hy⟩ := b.exists_isRepresentedBy
  refine le_extGromovProduct_add_iff.2 fun x z hx hz ↦ ?_
  refine (min_le_min (extGromovProduct_le_liminf hx hy) (extGromovProduct_le_liminf hy hz)).trans ?_
  rw [← liminf_min]
  refine liminf_le_liminf (.of_forall fun n ↦ ?_)
  rw [← ENNReal.ofReal_min, ← ENNReal.ofReal_add (gromovProduct_nonneg _ _ _) h.nonneg]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.1 (h.min_gromovProduct_sub_le ..))

/-- In a Gromov hyperbolic space, the lower limit of the Gromov products of a sequence that
represents `a` with any other sequence is at most `(a | a)_p`. -/
theorem IsGromovHyperbolic.liminf_le_extGromovProduct_self (h : IsGromovHyperbolic X)
    (hx : a.IsRepresentedBy x) (p : X) (y : ℕ → X) :
    liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (x n) (y n))) atTop ≤
      extGromovProduct p a a := by
  cases a with
  | ofBoundary ξ => simp [h]
  | ofSpace z =>
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (dist p (x n))) atTop
        (𝓝 (ENNReal.ofReal (dist p z))) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.dist (isRepresentedBy_ofSpace.1 hx))
    rw [extGromovProduct_ofSpace_ofSpace, gromovProduct_self, ← hlim.liminf_eq]
    exact liminf_le_liminf (.of_forall fun n ↦
      ENNReal.ofReal_le_ofReal (gromovProduct_le_dist_left p (x n) (y n)))

/-- In a `δ`-hyperbolic space, the lower limit of the Gromov products along any two representing
sequences exceeds the extended Gromov product by at most `2δ`. -/
theorem IsHyperbolicWith.liminf_le_extGromovProduct_add (h : IsHyperbolicWith X δ)
    (hx : a.IsRepresentedBy x) (hy : b.IsRepresentedBy y) (p : X) :
    liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (x n) (y n))) atTop ≤
      extGromovProduct p a b + ENNReal.ofReal (2 * δ) := by
  have : Nonempty X := ⟨p⟩
  refine le_extGromovProduct_add_iff.2 fun x' y' hx' hy' ↦ ?_
  -- Apply Gromov's inequality to the chains `x' n, x n, y n, y' n`.
  have hxx' : liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (x n) (y n))) atTop ≤
      liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (x' n) (x n))) atTop :=
    (h.isGromovHyperbolic.liminf_le_extGromovProduct_self hx p y).trans
      (extGromovProduct_le_liminf hx' hx)
  have hyy' : liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (x n) (y n))) atTop ≤
      liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (y n) (y' n))) atTop := by
    simp only [gromovProduct_comm p (x _) (y _)]
    exact (h.isGromovHyperbolic.liminf_le_extGromovProduct_self hy p x).trans
      (extGromovProduct_le_liminf hy hy')
  refine (le_min (le_min hxx' le_rfl) hyy').trans ?_
  rw [← liminf_min, ← liminf_min]
  refine liminf_le_liminf (.of_forall fun n ↦ ?_)
  rw [← ENNReal.ofReal_min, ← ENNReal.ofReal_min,
    ← ENNReal.ofReal_add (gromovProduct_nonneg _ _ _) (mul_nonneg zero_le_two h.nonneg)]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.1 (h.min_min_gromovProduct_sub_le ..))

/-- In a `0`-hyperbolic space, the extended Gromov product is the lower limit of the Gromov products
along any two representing sequences. -/
theorem IsHyperbolicWith.extGromovProduct_eq_liminf (h : IsHyperbolicWith X 0)
    (hx : a.IsRepresentedBy x) (hy : b.IsRepresentedBy y) (p : X) :
    extGromovProduct p a b = liminf (fun n ↦ ENNReal.ofReal (gromovProduct p (x n) (y n))) atTop :=
  (extGromovProduct_le_liminf hx hy).antisymm
    (by simpa using h.liminf_le_extGromovProduct_add hx hy p)

/-! ### The lower limit over pairs of indices -/

/-- The extended Gromov product is also the infimum, over representing sequences `x` and `y`, of the
lower limit of `(x m | y n)_p` as `m, n → ∞` independently. -/
theorem extGromovProduct_eq_iInf_liminf_prod (p : X) (a b : GromovBordification X) :
    extGromovProduct p a b =
      ⨅ (x : ℕ → X) (_ : a.IsRepresentedBy x) (y : ℕ → X) (_ : b.IsRepresentedBy y),
        liminf (fun n : ℕ × ℕ ↦ ENNReal.ofReal (gromovProduct p (x n.1) (y n.2))) atTop := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ le_of_forall_gt fun r hr ↦ ?_)
    (le_extGromovProduct_iff.2 fun x y hx hy ↦ ?_)
  · -- Values below `r` recur along pairs `(φ k, ψ k)` with `φ` and `ψ` tending to infinity.
    obtain ⟨s, hs, hsr⟩ := exists_between hr
    obtain ⟨φ, hφ, hφs⟩ := exists_seq_forall_of_frequently (frequently_lt_of_liminf_lt (h := hs))
    rw [← prod_atTop_atTop_eq] at hφ
    refine lt_of_le_of_lt ?_ hsr
    exact (extGromovProduct_le_liminf (hx.comp_tendsto (tendsto_fst.comp hφ))
      (hy.comp_tendsto (tendsto_snd.comp hφ))).trans
        (liminf_le_of_frequently_le' (.of_forall fun k ↦ (hφs k).le))
  · refine (iInf₂_le x hx).trans ((iInf₂_le y hy).trans ?_)
    exact tendsto_atTop_diagonal.liminf_le_liminf_comp

end Metric
