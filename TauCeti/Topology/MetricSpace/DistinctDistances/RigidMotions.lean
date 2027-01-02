/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Topology.MetricSpace.DistinctDistances

/-!
# Rigid motions and equal-distance quadruples

An affine rigid motion of a normed division ring `𝕜` is a map `z ↦ a * z + b` with `‖a‖ = 1`;
when `𝕜 = ℂ`, these are precisely the orientation-preserving rigid motions of the Euclidean
plane. They form a group under composition and act on `𝕜` by isometries. A motion is a
translation when `a = 1`.

For any `p ≠ q` and `r, s` in `𝕜` with `dist p q = dist r s`, there is a unique rigid motion `g`
sending `p` to `r` and `q` to `s`, namely `a = (s - r) / (q - p)` and `b = r - a * p`. This
assigns a rigid motion `motionOf x` to each equal-distance quadruple `x ∈ P.distanceQuadruples`
of a finite set `P ⊆ 𝕜`.

For a motion `g`, `motionCount P g` counts the points `p ∈ P` with `g p ∈ P`, and
`richMotions P k` is the set of motions with count at least `k`. Each motion `g` is the image
under `motionOf` of exactly `m * (m - 1)` quadruples where `m = motionCount P g`. For `k ≥ 2`,
`richMotions P k` is finite (and empty when `k > #P`), whereas over `ℂ` the set `richMotions P 1`
is infinite for every nonempty `P`. Double counting gives the identity
`#P.distanceQuadruples = ∑ k ∈ Finset.Icc 2 P.card, (2 * k - 2) * (richMotions P k).ncard`,
and at most `(#P) ^ 3` quadruples map to a translation.

## Main definitions

* `TauCeti.RigidMotion`: unit-scaling affine maps `z ↦ a * z + b` with `‖a‖ = 1`.
* `TauCeti.RigidMotion.IsTranslation`: predicate `g.rot = 1` characterizing translations.
* `TauCeti.RigidMotion.ofPair`: the unique rigid motion sending `p ↦ r` and `q ↦ s`.
* `TauCeti.motionOf`: the rigid motion attached to a quadruple `(p, q, r, s)`.
* `TauCeti.motionCount`: the number of points `p ∈ P` with `g p ∈ P`.
* `TauCeti.richMotions`: the set of rigid motions with `motionCount P g ≥ k`.

## Main results

* `TauCeti.RigidMotion.isometry`: every rigid motion is an isometry.
* `TauCeti.existsUnique_motion`: unique rigid motion sending an ordered pair to an equidistant
  ordered pair (Guth–Katz, Proposition 2.3).
* `TauCeti.card_fiber_motionOf`, `TauCeti.card_fiber_motion`: a motion of count `m` receives
  `m * (m - 1)` equal-distance quadruples (Guth–Katz, Lemma 2.4).
* `TauCeti.finite_richMotions`: `richMotions P k` is finite for `k ≥ 2`.
* `TauCeti.card_distanceQuadruples_filter_eq_sum`, `TauCeti.card_distanceQuadruples_eq_sum`:
  double-counting identity expressing `#P.distanceQuadruples` in terms of rich motions
  (Guth–Katz, Proposition 2.5).
* `TauCeti.card_translation_quadruples_le`: at most `(#P) ^ 3` quadruples map to a translation
  (Guth–Katz, Lemma 2.12).
* `TauCeti.card_distanceQuadruples_le_cube_add_sum`: upper bound separating translations from
  non-translation rigid motions.
* `TauCeti.infinite_richMotions_one`: over `ℂ`, `richMotions P 1` is infinite for nonempty `P`.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  arXiv:1011.4105, Propositions 2.3 and 2.5, Lemmas 2.4 and 2.12.
* György Elekes and Micha Sharir, *Incidences in three dimensions and distinct distances in the
  plane*, Combin. Probab. Comput. 20 (2011), 571–608.
-/

public section

namespace TauCeti

section RigidMotion

variable {𝕜 : Type*} [NormedDivisionRing 𝕜]

/-- A unit-scaling affine rigid motion `z ↦ rot * z + trans` of a normed division ring `𝕜`,
with `‖rot‖ = 1`. Over `ℂ`, these are the orientation-preserving rigid motions of the plane. -/
@[ext]
structure RigidMotion (𝕜 : Type*) [NormedDivisionRing 𝕜] where
  /-- The unit scaling (rotation) factor. -/
  rot : 𝕜
  /-- The additive translation offset. -/
  trans : 𝕜
  /-- The scaling factor has norm `1`. -/
  norm_rot : ‖rot‖ = 1

namespace RigidMotion

/-- The scaling factor of a rigid motion is nonzero. -/
theorem rot_ne_zero (g : RigidMotion 𝕜) : g.rot ≠ 0 := by
  intro h
  have h1 : (0 : ℝ) = 1 := by simpa [h] using g.norm_rot
  exact zero_ne_one h1

instance : EquivLike (RigidMotion 𝕜) 𝕜 𝕜 where
  coe g z := g.rot * z + g.trans
  inv g z := g.rot⁻¹ * (z - g.trans)
  left_inv g z := by
    simp [← mul_assoc, inv_mul_cancel₀ g.rot_ne_zero]
  right_inv g z := by
    simp [← mul_assoc, mul_inv_cancel₀ g.rot_ne_zero]
  coe_injective' g h hgh _ := by
    have h0 : g.trans = h.trans := by
      simpa using congrFun hgh 0
    have h1 : g.rot + g.trans = h.rot + h.trans := by
      simpa using congrFun hgh 1
    exact RigidMotion.ext (add_right_cancel (h0 ▸ h1)) h0

/-- The action of a rigid motion on `𝕜`. -/
theorem apply_eq (g : RigidMotion 𝕜) (z : 𝕜) : g z = g.rot * z + g.trans := rfl

/-- Evaluation of a rigid motion constructed from explicit parameters. -/
@[simp]
theorem coe_mk (a b : 𝕜) (ha : ‖a‖ = 1) (z : 𝕜) :
    (⟨a, b, ha⟩ : RigidMotion 𝕜) z = a * z + b := rfl

/-- Every rigid motion is an isometry of `𝕜`. -/
theorem isometry (g : RigidMotion 𝕜) : Isometry g :=
  Isometry.of_dist_eq fun z w ↦ by
    simp only [apply_eq, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul,
      g.norm_rot, one_mul]

/-- A rigid motion promoted to an isometric equivalence of `𝕜`. -/
def toIsometryEquiv (g : RigidMotion 𝕜) : 𝕜 ≃ᵢ 𝕜 :=
  ⟨EquivLike.toEquiv g, g.isometry⟩

/-- Evaluation of the underlying isometric equivalence agrees with application. -/
@[simp]
theorem toIsometryEquiv_apply (g : RigidMotion 𝕜) (z : 𝕜) :
    g.toIsometryEquiv z = g z := by
  rfl

instance : Group (RigidMotion 𝕜) where
  one := ⟨1, 0, norm_one⟩
  mul g h := ⟨g.rot * h.rot, g.rot * h.trans + g.trans, by
    rw [norm_mul, g.norm_rot, h.norm_rot, mul_one]⟩
  inv g := ⟨g.rot⁻¹, -(g.rot⁻¹ * g.trans), by
    rw [norm_inv, g.norm_rot, inv_one]⟩
  mul_assoc a b c := by
    ext
    · exact mul_assoc a.rot b.rot c.rot
    · change a.rot * b.rot * c.trans + (a.rot * b.trans + a.trans) =
        a.rot * (b.rot * c.trans + b.trans) + a.trans
      rw [mul_add, mul_assoc, add_assoc]
  one_mul g := by
    ext
    · exact one_mul g.rot
    · change 1 * g.trans + 0 = g.trans
      rw [one_mul, add_zero]
  mul_one g := by
    ext
    · exact mul_one g.rot
    · change g.rot * 0 + g.trans = g.trans
      rw [mul_zero, zero_add]
  inv_mul_cancel g := by
    ext
    · exact inv_mul_cancel₀ g.rot_ne_zero
    · change g.rot⁻¹ * g.trans + -(g.rot⁻¹ * g.trans) = 0
      exact add_neg_cancel _

/-- The identity motion has scaling factor `1`. -/
@[simp]
theorem one_rot : (1 : RigidMotion 𝕜).rot = 1 := rfl

/-- The identity motion has translation offset `0`. -/
@[simp]
theorem one_trans : (1 : RigidMotion 𝕜).trans = 0 := rfl

/-- The scaling factor of a product is the product of the scaling factors. -/
@[simp]
theorem mul_rot (g h : RigidMotion 𝕜) : (g * h).rot = g.rot * h.rot := rfl

/-- The translation offset of a composition `g * h`. -/
@[simp]
theorem mul_trans (g h : RigidMotion 𝕜) : (g * h).trans = g.rot * h.trans + g.trans := rfl

/-- The scaling factor of an inverse motion is the inverse scaling factor. -/
@[simp]
theorem inv_rot (g : RigidMotion 𝕜) : g⁻¹.rot = g.rot⁻¹ := rfl

/-- The translation offset of an inverse motion. -/
@[simp]
theorem inv_trans (g : RigidMotion 𝕜) : g⁻¹.trans = -(g.rot⁻¹ * g.trans) := rfl

/-- The identity rigid motion acts as the identity map. -/
@[simp]
theorem one_apply (z : 𝕜) : (1 : RigidMotion 𝕜) z = z := by
  rw [apply_eq, one_rot, one_trans, one_mul, add_zero]

/-- Group multiplication of rigid motions corresponds to function composition. -/
@[simp]
theorem mul_apply (g h : RigidMotion 𝕜) (z : 𝕜) : (g * h) z = g (h z) := by
  rw [apply_eq, apply_eq, apply_eq, mul_rot, mul_trans, mul_add, mul_assoc, add_assoc]

/-- Action of the inverse rigid motion on `𝕜`. -/
theorem inv_apply (g : RigidMotion 𝕜) (z : 𝕜) : g⁻¹ z = g.rot⁻¹ * (z - g.trans) := by
  rw [apply_eq, inv_rot, inv_trans, mul_sub, sub_eq_add_neg]

/-- Left inverse action of a rigid motion. -/
@[simp]
theorem inv_apply_apply (g : RigidMotion 𝕜) (z : 𝕜) : g⁻¹ (g z) = z := by
  rw [← mul_apply, inv_mul_cancel, one_apply]

/-- Right inverse action of a rigid motion. -/
@[simp]
theorem apply_inv_apply (g : RigidMotion 𝕜) (z : 𝕜) : g (g⁻¹ z) = z := by
  rw [← mul_apply, mul_inv_cancel, one_apply]

/-- A rigid motion is a translation when its scaling factor equals `1`. -/
def IsTranslation (g : RigidMotion 𝕜) : Prop :=
  g.rot = 1

/-- The pure translation `z ↦ z + v`. -/
def translation (v : 𝕜) : RigidMotion 𝕜 :=
  ⟨1, v, norm_one⟩

/-- A pure translation acts by adding its offset. -/
@[simp]
theorem translation_apply (v z : 𝕜) : translation v z = z + v := by
  rw [translation, coe_mk, one_mul]

/-- Every pure translation satisfies `IsTranslation`. -/
@[simp]
theorem isTranslation_translation (v : 𝕜) : (translation v).IsTranslation := by
  rfl

/-- The identity rigid motion is a translation. -/
@[simp]
theorem isTranslation_one : (1 : RigidMotion 𝕜).IsTranslation := by
  rfl

/-- A rigid motion is a translation if and only if it adds a constant offset to every point. -/
theorem isTranslation_iff_apply (g : RigidMotion 𝕜) :
    g.IsTranslation ↔ ∀ z : 𝕜, g z = z + g.trans := by
  constructor
  · intro hg z
    rw [apply_eq, hg, one_mul]
  · intro h
    have h1 := h 1
    rw [apply_eq, mul_one] at h1
    exact add_right_cancel h1

/-- The unique rigid motion mapping `p` to `r` and `q` to `s`, given `p ≠ q` and
`dist p q = dist r s`. -/
def ofPair {p q r s : 𝕜} (hpq : p ≠ q) (hdist : dist p q = dist r s) : RigidMotion 𝕜 where
  rot := (s - r) / (q - p)
  trans := r - (s - r) / (q - p) * p
  norm_rot := by
    have hne : dist p q ≠ 0 := dist_ne_zero.2 hpq
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, dist_comm s r, dist_comm q p, ← hdist,
      div_self hne]

/-- `ofPair hpq hdist` maps `p` to `r`. -/
@[simp]
theorem ofPair_apply_left {p q r s : 𝕜} (hpq : p ≠ q) (hdist : dist p q = dist r s) :
    ofPair hpq hdist p = r := by
  rw [apply_eq, ofPair, add_sub_cancel]

/-- `ofPair hpq hdist` maps `q` to `s`. -/
@[simp]
theorem ofPair_apply_right {p q r s : 𝕜} (hpq : p ≠ q) (hdist : dist p q = dist r s) :
    ofPair hpq hdist q = s := by
  have hqp : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  rw [apply_eq, ofPair]
  dsimp only
  calc (s - r) / (q - p) * q + (r - (s - r) / (q - p) * p)
      = (s - r) / (q - p) * (q - p) + r := by rw [mul_sub]; abel
    _ = (s - r) + r := by rw [div_mul_cancel₀ _ hqp]
    _ = s := sub_add_cancel s r

/-- Any rigid motion mapping `p` to `r` and `q` to `s` (with `p ≠ q`) equals `ofPair`. -/
theorem eq_ofPair {p q r s : 𝕜} (hpq : p ≠ q) (hdist : dist p q = dist r s)
    {g : RigidMotion 𝕜} (hp : g p = r) (hq : g q = s) :
    g = ofPair hpq hdist := by
  have hqp : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  rw [apply_eq] at hp hq
  have hsub : g.rot * (q - p) = s - r := by
    rw [mul_sub, ← hp, ← hq]
    abel
  have hrot : g.rot = (s - r) / (q - p) := eq_div_of_mul_eq hqp hsub
  have htrans : g.trans = r - g.rot * p := eq_sub_of_add_eq' hp
  ext
  · exact hrot
  · rw [htrans, hrot]
    rfl

/-- Two rigid motions that agree on two distinct points are equal. -/
theorem eq_of_apply_eq {p q : 𝕜} (hpq : p ≠ q) {g h : RigidMotion 𝕜}
    (hp : g p = h p) (hq : g q = h q) : g = h := by
  have hdist : dist p q = dist (h p) (h q) := (h.isometry.dist_eq p q).symm
  exact (eq_ofPair hpq hdist hp hq).trans (eq_ofPair hpq hdist rfl rfl).symm

end RigidMotion

/-- **Proposition 2.3 (Guth–Katz).** Given points `p ≠ q` and `r, s` in `𝕜` with
`dist p q = dist r s`, there is a unique rigid motion sending `p` to `r` and `q` to `s`. -/
theorem existsUnique_motion {p q r s : 𝕜} (hpq : p ≠ q) (hdist : dist p q = dist r s) :
    ∃! g : RigidMotion 𝕜, g p = r ∧ g q = s :=
  ⟨RigidMotion.ofPair hpq hdist,
    ⟨RigidMotion.ofPair_apply_left hpq hdist, RigidMotion.ofPair_apply_right hpq hdist⟩,
    fun _ ⟨hp, hq⟩ ↦ RigidMotion.eq_ofPair hpq hdist hp hq⟩

open scoped Classical in
/-- The rigid motion assigned to a quadruple `(p, q, r, s)` with `p ≠ q` and
`dist p q = dist r s` (defaulting to `1` outside this domain). -/
noncomputable def motionOf : 𝕜 × 𝕜 × 𝕜 × 𝕜 → RigidMotion 𝕜
  | (p, q, r, s) =>
    if h : p ≠ q ∧ dist p q = dist r s then
      RigidMotion.ofPair h.1 h.2
    else
      1

/-- On a valid equidistant quadruple, `motionOf` equals `RigidMotion.ofPair`. -/
theorem motionOf_eq_ofPair {p q r s : 𝕜} (hpq : p ≠ q) (hdist : dist p q = dist r s) :
    motionOf (p, q, r, s) = RigidMotion.ofPair hpq hdist := by
  simp [motionOf, hpq, hdist]

/-- On a valid equidistant quadruple, `motionOf` sends `p` to `r`. -/
theorem motionOf_apply_left {p q r s : 𝕜} (hpq : p ≠ q) (hdist : dist p q = dist r s) :
    motionOf (p, q, r, s) p = r := by
  rw [motionOf_eq_ofPair hpq hdist, RigidMotion.ofPair_apply_left]

/-- On a valid equidistant quadruple, `motionOf` sends `q` to `s`. -/
theorem motionOf_apply_right {p q r s : 𝕜} (hpq : p ≠ q) (hdist : dist p q = dist r s) :
    motionOf (p, q, r, s) q = s := by
  rw [motionOf_eq_ofPair hpq hdist, RigidMotion.ofPair_apply_right]

/-- Characterization of when a rigid motion equals `motionOf (p, q, r, s)`. -/
theorem motionOf_eq_iff {p q r s : 𝕜} (hpq : p ≠ q) (hdist : dist p q = dist r s)
    (g : RigidMotion 𝕜) :
    motionOf (p, q, r, s) = g ↔ g p = r ∧ g q = s := by
  constructor
  · rintro rfl
    exact ⟨motionOf_apply_left hpq hdist, motionOf_apply_right hpq hdist⟩
  · rintro ⟨hp, hq⟩
    rw [motionOf_eq_ofPair hpq hdist]
    exact (RigidMotion.eq_ofPair hpq hdist hp hq).symm

/-- A valid equidistant quadruple maps to a translation if and only if `s - r = q - p`. -/
theorem motionOf_isTranslation_iff {p q r s : 𝕜} (hpq : p ≠ q) (hdist : dist p q = dist r s) :
    (motionOf (p, q, r, s)).IsTranslation ↔ s - r = q - p := by
  rw [motionOf_eq_ofPair hpq hdist, RigidMotion.IsTranslation, RigidMotion.ofPair]
  exact div_eq_one_iff_eq (sub_ne_zero.2 hpq.symm)

end RigidMotion

section Counting

variable {𝕜 : Type*} [NormedDivisionRing 𝕜]

open scoped Classical in
/-- The number of points of `P` whose image under `g` lies in `P`. -/
noncomputable def motionCount (P : Finset 𝕜) (g : RigidMotion 𝕜) : ℕ :=
  {p ∈ P | g p ∈ P}.card

/-- The motion count never exceeds the cardinality of `P`. -/
theorem motionCount_le_card (P : Finset 𝕜) (g : RigidMotion 𝕜) :
    motionCount P g ≤ P.card := by
  classical
  exact Finset.card_filter_le P _

/-- The identity motion carries every point of `P` into `P`. -/
@[simp]
theorem motionCount_one (P : Finset 𝕜) : motionCount P (1 : RigidMotion 𝕜) = P.card := by
  classical
  simp [motionCount]

/-- A rigid motion and its inverse have the same point count on `P`. -/
@[simp]
theorem motionCount_inv (P : Finset 𝕜) (g : RigidMotion 𝕜) :
    motionCount P g⁻¹ = motionCount P g := by
  classical
  unfold motionCount
  refine Finset.card_bij (fun p _ ↦ g⁻¹ p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro p₁ _ p₂ _ h
    exact g⁻¹.isometry.injective h
  · intro q hq
    simp only [Finset.mem_filter] at hq
    exact ⟨g q, Finset.mem_filter.2 ⟨hq.2, by simpa using hq.1⟩, by simp⟩

/-- The set of rigid motions carrying at least `k` points of `P` into `P`. -/
def richMotions (P : Finset 𝕜) (k : ℕ) : Set (RigidMotion 𝕜) :=
  {g | k ≤ motionCount P g}

/-- Membership in `richMotions P k`. -/
@[simp]
theorem mem_richMotions {P : Finset 𝕜} {k : ℕ} {g : RigidMotion 𝕜} :
    g ∈ richMotions P k ↔ k ≤ motionCount P g := Iff.rfl

/-- Rich motions are antitone in the threshold `k`. -/
theorem richMotions_anti (P : Finset 𝕜) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    richMotions P k₂ ⊆ richMotions P k₁ :=
  fun _ hg ↦ h.trans hg

/-- There are no rigid motions carrying strictly more than `#P` points of `P` into `P`. -/
theorem richMotions_eq_empty_of_card_lt {P : Finset 𝕜} {k : ℕ} (hk : P.card < k) :
    richMotions P k = ∅ := by
  ext g
  simp only [mem_richMotions, Set.mem_empty_iff_false, iff_false, not_le]
  exact (motionCount_le_card P g).trans_lt hk

open scoped Classical in
/-- The fiber of `motionOf` above `g` consists of the quadruples in `P.distanceQuadruples`
whose first two entries are mapped to the last two by `g`. -/
theorem filter_motionOf_eq (P : Finset 𝕜) (g : RigidMotion 𝕜) :
    {x ∈ P.distanceQuadruples | motionOf x = g} =
      {x ∈ P.distanceQuadruples | g x.1 = x.2.2.1 ∧ g x.2.1 = x.2.2.2} := by
  refine Finset.filter_congr fun x hx ↦ ?_
  rcases x with ⟨p, q, r, s⟩
  rw [Finset.mem_distanceQuadruples] at hx
  exact motionOf_eq_iff hx.2.2.2.2.1 hx.2.2.2.2.2 g

open scoped Classical in
/-- **Lemma 2.4 (Guth–Katz).** For any rigid motion `g`, exactly `m * (m - 1)` equal-distance
quadruples of `P` are mapped to `g` by `motionOf`, where `m = motionCount P g`. -/
theorem card_fiber_motionOf (P : Finset 𝕜) (g : RigidMotion 𝕜) :
    {x ∈ P.distanceQuadruples | motionOf x = g}.card =
      motionCount P g * (motionCount P g - 1) := by
  let S : Finset 𝕜 := {p ∈ P | g p ∈ P}
  have hcard : {x ∈ P.distanceQuadruples | motionOf x = g}.card = S.offDiag.card := by
    symm
    refine Finset.card_bij (fun x _ ↦ (x.1, x.2, g x.1, g x.2)) ?_ ?_ ?_
    · intro ⟨p, q⟩ hpq
      simp only [Finset.mem_offDiag, Finset.mem_filter, S] at hpq
      have hdist : dist p q = dist (g p) (g q) := (g.isometry.dist_eq p q).symm
      rw [Finset.mem_filter, Finset.mem_distanceQuadruples]
      exact ⟨⟨hpq.1.1, hpq.2.1.1, hpq.1.2, hpq.2.1.2, hpq.2.2, hdist⟩,
        (motionOf_eq_iff hpq.2.2 hdist g).2 ⟨rfl, rfl⟩⟩
    · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    · intro ⟨p, q, r, s⟩ hx
      rw [Finset.mem_filter, Finset.mem_distanceQuadruples] at hx
      obtain ⟨⟨hp, hq, hr, hs, hpq, hdist⟩, hmot⟩ := hx
      obtain ⟨hgp, hgq⟩ := (motionOf_eq_iff hpq hdist g).1 hmot
      refine ⟨(p, q), ?_, by simp [hgp, hgq]⟩
      simp only [Finset.mem_offDiag, Finset.mem_filter, S]
      exact ⟨⟨hp, hgp.symm ▸ hr⟩, ⟨hq, hgq.symm ▸ hs⟩, hpq⟩
  rw [hcard, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rfl

open scoped Classical in
/-- Direct form of Lemma 2.4: for a rigid motion `g` with `m = motionCount P g`, exactly
`m * (m - 1)` quadruples `(p, q, r, s) ∈ P.distanceQuadruples` satisfy `g p = r ∧ g q = s`. -/
theorem card_fiber_motion (P : Finset 𝕜) (g : RigidMotion 𝕜) :
    {x ∈ P.distanceQuadruples | g x.1 = x.2.2.1 ∧ g x.2.1 = x.2.2.2}.card =
      motionCount P g * (motionCount P g - 1) := by
  rw [← filter_motionOf_eq, card_fiber_motionOf]

open scoped Classical in
/-- The motions carrying at least two points of `P` into `P` are precisely the images of
`P.distanceQuadruples` under `motionOf`. -/
theorem richMotions_two_eq_image (P : Finset 𝕜) :
    richMotions P 2 = (P.distanceQuadruples.image motionOf : Set (RigidMotion 𝕜)) := by
  ext g
  simp only [mem_richMotions, Finset.mem_coe, Finset.mem_image]
  constructor
  · intro hg
    have hpos : 0 < {x ∈ P.distanceQuadruples | motionOf x = g}.card := by
      rw [card_fiber_motionOf]
      exact Nat.mul_pos (by omega) (by omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hx
    exact ⟨x, hx.1, hx.2⟩
  · rintro ⟨x, hx, rfl⟩
    have hpos : 0 < motionCount P (motionOf x) * (motionCount P (motionOf x) - 1) := by
      rw [← card_fiber_motionOf]
      exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
    have h1 : 0 < motionCount P (motionOf x) - 1 := Nat.pos_of_mul_pos_left hpos
    omega

/-- For every `k ≥ 2`, the set `richMotions P k` is finite. -/
theorem finite_richMotions (P : Finset 𝕜) {k : ℕ} (hk : 2 ≤ k) :
    (richMotions P k).Finite := by
  classical
  have h2 : (richMotions P 2).Finite := by
    rw [richMotions_two_eq_image]
    exact Finset.finite_toSet _
  exact h2.subset (richMotions_anti P hk)

/-- For `k ≥ 2`, the number of `k`-rich motions does not exceed `#P.distanceQuadruples`. -/
theorem ncard_richMotions_le_card_distanceQuadruples (P : Finset 𝕜) {k : ℕ} (hk : 2 ≤ k) :
    (richMotions P k).ncard ≤ P.distanceQuadruples.card := by
  classical
  calc (richMotions P k).ncard
      ≤ (richMotions P 2).ncard :=
        Set.ncard_le_ncard (richMotions_anti P hk) (finite_richMotions P le_rfl)
    _ = (P.distanceQuadruples.image motionOf).card := by
        rw [richMotions_two_eq_image, Set.ncard_coe_finset]
    _ ≤ P.distanceQuadruples.card := Finset.card_image_le

/-- The identity `∑ k ∈ Finset.Icc 2 m, (2 * k - 2) = m * (m - 1)`. -/
private theorem sum_Icc_two_mul_sub_two (m : ℕ) :
    ∑ k ∈ Finset.Icc 2 m, (2 * k - 2) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ r =>
      have hsub : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : r + 2 ∉ Finset.Icc 2 (r + 1) := by simp
      rw [hsub, Finset.sum_insert hnotmem, ih]
      have h1 : 2 * (r + 2) - 2 = 2 * (r + 1) := by omega
      have h2 : r + 1 + 1 - 1 = r + 1 := by omega
      have h3 : r + 1 - 1 = r := by omega
      rw [h1, h2, h3]
      ring

private theorem ncard_inter_richMotions_eq_card_filter (P : Finset 𝕜)
    (S : Set (RigidMotion 𝕜)) {k : ℕ} (hk : 2 ≤ k) :
    open scoped Classical in
    (S ∩ richMotions P k).ncard =
      {g ∈ P.distanceQuadruples.image motionOf | g ∈ S ∧ k ≤ motionCount P g}.card := by
  classical
  have hset : S ∩ richMotions P k =
      (({g ∈ P.distanceQuadruples.image motionOf | g ∈ S ∧ k ≤ motionCount P g} :
        Finset (RigidMotion 𝕜)) : Set (RigidMotion 𝕜)) := by
    ext g
    simp only [Set.mem_inter_iff, mem_richMotions, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨hgS, hgk⟩
      have hg2 : g ∈ P.distanceQuadruples.image motionOf := by
        have : g ∈ richMotions P 2 := richMotions_anti P hk hgk
        simpa [richMotions_two_eq_image] using this
      exact ⟨hg2, hgS, hgk⟩
    · rintro ⟨-, hgS, hgk⟩
      exact ⟨hgS, hgk⟩
  rw [hset, Set.ncard_coe_finset]

open scoped Classical in
/-- Double-counting identity restricted to rigid motions in a subset `S`: the equal-distance
quadruples of `P` whose motion lies in `S` are counted by
`∑ k ∈ Finset.Icc 2 P.card, (2 * k - 2) * (S ∩ richMotions P k).ncard`. -/
theorem card_distanceQuadruples_filter_eq_sum (P : Finset 𝕜) (S : Set (RigidMotion 𝕜)) :
    {x ∈ P.distanceQuadruples | motionOf x ∈ S}.card =
      ∑ k ∈ Finset.Icc 2 P.card, (2 * k - 2) * (S ∩ richMotions P k).ncard := by
  let M : Finset (RigidMotion 𝕜) := {g ∈ P.distanceQuadruples.image motionOf | g ∈ S}
  have hmaps : ∀ x ∈ {x ∈ P.distanceQuadruples | motionOf x ∈ S}, motionOf x ∈ M := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem motionOf hx.1, hx.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ g ∈ M,
      {x ∈ {x ∈ P.distanceQuadruples | motionOf x ∈ S} | motionOf x = g}.card =
        ∑ k ∈ Finset.Icc 2 P.card, if k ≤ motionCount P g then 2 * k - 2 else 0 := by
    intro g hg
    have hgS : g ∈ S := (Finset.mem_filter.1 hg).2
    have hfilt : {x ∈ {x ∈ P.distanceQuadruples | motionOf x ∈ S} | motionOf x = g} =
        {x ∈ P.distanceQuadruples | motionOf x = g} := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hx, _⟩, hgx⟩ ↦ ⟨hx, hgx⟩, fun ⟨hx, hgx⟩ ↦ ⟨⟨hx, hgx ▸ hgS⟩, hgx⟩⟩
    rw [hfilt, card_fiber_motionOf, ← sum_Icc_two_mul_sub_two, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hle : motionCount P g ≤ P.card := motionCount_le_card P g
    omega
  rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [ncard_inter_richMotions_eq_card_filter P S (Finset.mem_Icc.1 hk).1]
  refine congrArg Finset.card (Finset.ext fun g ↦ ?_)
  simp [M, and_assoc]

/-- **Proposition 2.5 (Guth–Katz).** The number of equal-distance quadruples of `P` equals
`∑ k ∈ Finset.Icc 2 P.card, (2 * k - 2) * (richMotions P k).ncard`. -/
theorem card_distanceQuadruples_eq_sum (P : Finset 𝕜) :
    P.distanceQuadruples.card =
      ∑ k ∈ Finset.Icc 2 P.card, (2 * k - 2) * (richMotions P k).ncard := by
  classical
  simpa using card_distanceQuadruples_filter_eq_sum P Set.univ

open scoped Classical in
/-- **Lemma 2.12 (Guth–Katz).** At most `(#P) ^ 3` equal-distance quadruples of `P` map to a
translation. -/
theorem card_translation_quadruples_le (P : Finset 𝕜) :
    {x ∈ P.distanceQuadruples | (motionOf x).IsTranslation}.card ≤ P.card ^ 3 := by
  let T : Finset (𝕜 × 𝕜 × 𝕜 × 𝕜) := {x ∈ P.distanceQuadruples | (motionOf x).IsTranslation}
  let proj : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜 × 𝕜 × 𝕜 := fun x ↦ (x.1, x.2.1, x.2.2.1)
  have hmaps : ∀ x ∈ T, proj x ∈ P ×ˢ P ×ˢ P := by
    intro ⟨p, q, r, s⟩ hx
    rw [Finset.mem_filter, Finset.mem_distanceQuadruples] at hx
    exact Finset.mem_product.2 ⟨hx.1.1, Finset.mem_product.2 ⟨hx.1.2.1, hx.1.2.2.1⟩⟩
  have hinj : Set.InjOn proj (T : Set (𝕜 × 𝕜 × 𝕜 × 𝕜)) := by
    rintro ⟨p₁, q₁, r₁, s₁⟩ hx₁ ⟨p₂, q₂, r₂, s₂⟩ hx₂ hEq
    simp only [proj, Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_distanceQuadruples, T] at hx₁ hx₂
    have hs₁ : s₁ - r₁ = q₁ - p₁ :=
      (motionOf_isTranslation_iff hx₁.1.2.2.2.2.1 hx₁.1.2.2.2.2.2).1 hx₁.2
    have hs₂ : s₂ - r₁ = q₁ - p₁ :=
      (motionOf_isTranslation_iff hx₂.1.2.2.2.2.1 hx₂.1.2.2.2.2.2).1 hx₂.2
    have hs : s₁ = s₂ := sub_left_injective (hs₁.trans hs₂.symm)
    rw [hs]
  calc T.card
      ≤ (P ×ˢ P ×ˢ P).card := Finset.card_le_card_of_injOn proj hmaps hinj
    _ = P.card ^ 3 := by simp [pow_succ, mul_assoc]

/-- Elekes–Sharir splitting: the equal-distance quadruples of `P` number at most `(#P) ^ 3` plus
the weighted sum over non-translation rich motions. -/
theorem card_distanceQuadruples_le_cube_add_sum (P : Finset 𝕜) :
    P.distanceQuadruples.card ≤
      P.card ^ 3 +
        ∑ k ∈ Finset.Icc 2 P.card,
          (2 * k - 2) * ({g ∈ richMotions P k | ¬ g.IsTranslation}).ncard := by
  classical
  have hsplit : P.distanceQuadruples.card =
      {x ∈ P.distanceQuadruples | (motionOf x).IsTranslation}.card +
        {x ∈ P.distanceQuadruples | ¬ (motionOf x).IsTranslation}.card :=
    (Finset.card_filter_add_card_filter_not (s := P.distanceQuadruples)
      (p := fun x ↦ (motionOf x).IsTranslation)).symm
  rw [hsplit]
  refine Nat.add_le_add (card_translation_quadruples_le P) ?_
  have hrot := card_distanceQuadruples_filter_eq_sum P {g : RigidMotion 𝕜 | ¬ g.IsTranslation}
  have hcard : {x ∈ P.distanceQuadruples | ¬ (motionOf x).IsTranslation}.card =
      ∑ k ∈ Finset.Icc 2 P.card,
        (2 * k - 2) * ({g : RigidMotion 𝕜 | ¬ g.IsTranslation} ∩ richMotions P k).ncard := by
    rw [← hrot]
    congr 1
    ext x
    simp
  rw [hcard]
  refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  congr 2
  ext g
  simp [and_comm]

end Counting

section ComplexSharpness

/-- Cayley map `t ↦ (t + i) / (t - i)` from `ℝ` into the unit circle of `ℂ`. -/
private noncomputable def cayleyUnit (t : ℝ) : ℂ :=
  ((t : ℂ) + Complex.I) / ((t : ℂ) - Complex.I)

private theorem cayleyUnit_denom_ne_zero (t : ℝ) : (t : ℂ) - Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him

private theorem norm_cayleyUnit (t : ℝ) : ‖cayleyUnit t‖ = 1 := by
  have hconj : (t : ℂ) - Complex.I = starRingEnd ℂ ((t : ℂ) + Complex.I) := by
    simp [sub_eq_add_neg]
  have hne : ‖(t : ℂ) + Complex.I‖ ≠ 0 := by
    rw [← Complex.norm_conj, ← hconj]
    exact norm_ne_zero_iff.2 (cayleyUnit_denom_ne_zero t)
  rw [cayleyUnit, norm_div, hconj, Complex.norm_conj, div_self hne]

private theorem cayleyUnit_injective : Function.Injective cayleyUnit := by
  intro s t hst
  have hs := cayleyUnit_denom_ne_zero s
  have ht := cayleyUnit_denom_ne_zero t
  rw [cayleyUnit, cayleyUnit, div_eq_div_iff hs ht] at hst
  have hdiff : 2 * Complex.I * ((t : ℂ) - (s : ℂ)) = 0 := by
    linear_combination hst
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hts : (t : ℂ) - (s : ℂ) = 0 := (mul_eq_zero.1 hdiff).resolve_left h2i
  exact (Complex.ofReal_inj.1 (sub_eq_zero.1 hts)).symm

/-- Over `ℂ`, every nonempty finite set `P` admits infinitely many rigid motions carrying at
least one point of `P` into `P` (every rotation about a point `p ∈ P` qualifies). This shows
the hypothesis `2 ≤ k` in `finite_richMotions` is sharp. -/
theorem infinite_richMotions_one {P : Finset ℂ} (hP : P.Nonempty) :
    (richMotions P 1).Infinite := by
  obtain ⟨p, hp⟩ := hP
  let f : ℝ → RigidMotion ℂ :=
    fun t ↦ ⟨cayleyUnit t, p - cayleyUnit t * p, norm_cayleyUnit t⟩
  have hf_inj : Function.Injective f := fun s t hst ↦
    cayleyUnit_injective (congrArg RigidMotion.rot hst)
  have hf_mem : Set.range f ⊆ richMotions P 1 := by
    rintro _ ⟨t, rfl⟩
    rw [mem_richMotions]
    classical
    have hfp : f t p = p := by simp [f]
    exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, hfp.symm ▸ hp⟩⟩
  exact (Set.infinite_range_of_injective hf_inj).mono hf_mem

/-- Sharpness check for `existsUnique_motion`: dropping `p ≠ q` destroys uniqueness, because
both `z ↦ z` and `z ↦ -z` fix `0`. -/
example : ¬ ∃! g : RigidMotion ℂ, g 0 = 0 ∧ g 0 = 0 := by
  rintro ⟨g, -, huniq⟩
  have h1 : (1 : RigidMotion ℂ) = g := huniq 1 ⟨by simp, by simp⟩
  let neg : RigidMotion ℂ := ⟨-1, 0, by simp⟩
  have h2 : neg = g := huniq neg ⟨by simp [neg], by simp [neg]⟩
  have hrot : (1 : ℂ) = -1 := congrArg RigidMotion.rot (h1.trans h2.symm)
  norm_num at hrot

/-- Sharpness check for `existsUnique_motion`: dropping `dist p q = dist r s` destroys
existence, since rigid motions are isometries. -/
example : ¬ ∃ g : RigidMotion ℂ, g 0 = 0 ∧ g 1 = 2 := by
  rintro ⟨g, h0, h1⟩
  have hd : dist (g 0) (g 1) = dist (0 : ℂ) 1 := g.isometry.dist_eq 0 1
  rw [h0, h1] at hd
  norm_num at hd

/-- Sharpness check for `finite_richMotions`: at `k = 1`, `richMotions {0} 1` is infinite. -/
example : ¬ (richMotions ({(0 : ℂ)} : Finset ℂ) 1).Finite :=
  infinite_richMotions_one (Finset.singleton_nonempty 0)

private theorem richMotions_pair_zero_one :
    richMotions ({(0 : ℂ), 1} : Finset ℂ) 2 = {1, ⟨-1, 1, by simp⟩} := by
  let P : Finset ℂ := {0, 1}
  let refl : RigidMotion ℂ := ⟨-1, 1, by simp⟩
  have h01 : (0 : ℂ) ≠ 1 := zero_ne_one
  ext g
  simp only [mem_richMotions, Set.mem_insert_iff, Set.mem_singleton_iff]
  classical
  constructor
  · intro hg
    have hsub : {p ∈ P | g p ∈ P} = P :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ P)
        (by simpa [motionCount, P, h01] using hg)
    have h0m : (0 : ℂ) ∈ {p ∈ P | g p ∈ P} := by rw [hsub]; simp [P]
    have h1m : (1 : ℂ) ∈ {p ∈ P | g p ∈ P} := by rw [hsub]; simp [P]
    have hg0 : g 0 ∈ P := (Finset.mem_filter.1 h0m).2
    have hg1 : g 1 ∈ P := (Finset.mem_filter.1 h1m).2
    have hne : g 0 ≠ g 1 := fun h ↦ h01 (g.isometry.injective h)
    simp only [Finset.mem_insert, Finset.mem_singleton, P] at hg0 hg1
    rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1
    · exact (hne (h0.trans h1.symm)).elim
    · exact Or.inl (RigidMotion.eq_of_apply_eq h01 (by simpa using h0) (by simpa using h1))
    · exact Or.inr (RigidMotion.eq_of_apply_eq h01 (by simpa [refl] using h0)
        (by simpa [refl] using h1))
    · exact (hne (h0.trans h1.symm)).elim
  · rintro (rfl | rfl)
    · simp [h01]
    · have hfilt : {p ∈ P | refl p ∈ P} = P := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, P, refl]
        exact ⟨And.left, fun hp ↦ hp.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩
      rw [motionCount, hfilt, Finset.card_pair h01]

/-- Concrete check for `P = {0, 1}` in `ℂ`: the two rich motions of count `2` are the identity
and `z ↦ 1 - z`, and `P` has `4` equal-distance quadruples. -/
example :
    let P : Finset ℂ := {0, 1}
    (richMotions P 2).ncard = 2 ∧ P.distanceQuadruples.card = 4 := by
  intro P
  have hne : (1 : RigidMotion ℂ) ≠ ⟨-1, 1, by simp⟩ := fun h ↦ by
    have hrot : (1 : ℂ) = -1 := congrArg RigidMotion.rot h
    norm_num at hrot
  have hncard : (richMotions P 2).ncard = 2 := by
    rw [richMotions_pair_zero_one, Set.ncard_pair hne]
  have hquad : P.distanceQuadruples.card = 4 := by
    rw [card_distanceQuadruples_eq_sum, Finset.card_pair (zero_ne_one (α := ℂ))]
    simp [hncard]
  exact ⟨hncard, hquad⟩

end ComplexSharpness

end TauCeti
