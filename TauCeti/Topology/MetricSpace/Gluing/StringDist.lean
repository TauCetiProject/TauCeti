/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.MetricSpace.Intrinsic.Basic

/-!
# The string pseudometric of a glued space

Let `p : (Σ i, C i) → X` be a map from a disjoint union of cells, usually the quotient map of a
gluing, and let `d i` be a distance on each cell `C i`. A *string* from `x` to `y` is a finite
sequence of pairs of points `(aₖ, bₖ)`, each pair in one cell, with `p a₁ = x`, `p bₖ = p aₖ₊₁`
and `p bₘ = y`. The *string pseudometric* `d(x, y)` is the infimum over the strings from `x` to
`y` of the total length `∑ₖ d (aₖ, bₖ)`, and `∞` when there is no string. It is the extended
pseudometric that polyhedral and cubical complexes carry. Distinct points may be at distance `0`;
separating them needs further hypotheses on the cells and the gluing.

It is the largest function on `X × X` that vanishes on the diagonal, satisfies the triangle
inequality and does not increase the distances of the cells (`TauCeti.le_stringDist`). If any two
points of a cell at finite distance are joined by a segment of the cell, the glued space is a length
space (`TauCeti.isLengthSpace_of_edist_eq_stringDist`).

Mathlib's `PseudoMetricSpace.ofPreNNDist` is the corresponding construction from one finite
symmetric function on `X × X`. Here the distances are given on the cells, and points may be at
distance `∞`.

## Main definitions

* `TauCeti.IsString p l x y`: the list `l` of pairs of points of cells is a string from `x` to `y`.
* `TauCeti.stringLength d l`: the length of a string.
* `TauCeti.stringDist p d`: the string pseudometric, with values in `ℝ≥0∞`.
* `TauCeti.stringPseudoEMetricSpace`: the string pseudometric as an extended pseudometric.

## References

* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer (1999),
  Chapter I.7.
* I. J. Leary, *A metric Kan–Thurston theorem*, J. Topol. 6 (2013), Appendix A.
-/

public section

noncomputable section

open Set
open scoped ENNReal unitInterval

namespace TauCeti

variable {ι : Type*} {C : ι → Type*} {X : Type*}

/-! ### Strings -/

/-- `IsString p l x y` says that the list `l` of pairs `(aₖ, bₖ)` of points, each pair in one cell,
is a string from `x` to `y`: `p a₁ = x`, `p bₖ = p aₖ₊₁` and `p bₘ = y`. The empty list is a string
from every point to itself. -/
def IsString (p : (Σ i, C i) → X) : List (Σ i, C i × C i) → X → X → Prop
  | [], x, y => x = y
  | s :: l, x, y => p ⟨s.1, s.2.1⟩ = x ∧ IsString p l (p ⟨s.1, s.2.2⟩) y

/-- The length of a string for the distances `d i` on the cells: the sum of the distances between
the two points of each of its pairs. -/
def stringLength (d : ∀ i, C i → C i → ℝ≥0∞) (l : List (Σ i, C i × C i)) : ℝ≥0∞ :=
  (l.map fun s ↦ d s.1 s.2.1 s.2.2).sum

/-- The string pseudometric of the map `p` from a disjoint union of cells with distances `d i`: the
infimum of the lengths of the strings from `x` to `y`, and `∞` when there is none. -/
def stringDist (p : (Σ i, C i) → X) (d : ∀ i, C i → C i → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  ⨅ (l : List (Σ i, C i × C i)) (_ : IsString p l x y), stringLength d l

variable {p : (Σ i, C i) → X} {d d' : ∀ i, C i → C i → ℝ≥0∞} {x y z : X}
  {l l' : List (Σ i, C i × C i)}

theorem stringLength_def (d : ∀ i, C i → C i → ℝ≥0∞) (l : List (Σ i, C i × C i)) :
    stringLength d l = (l.map fun s ↦ d s.1 s.2.1 s.2.2).sum := (rfl)

theorem stringDist_def (p : (Σ i, C i) → X) (d : ∀ i, C i → C i → ℝ≥0∞) (x y : X) :
    stringDist p d x y =
      ⨅ (l : List (Σ i, C i × C i)) (_ : IsString p l x y), stringLength d l := (rfl)

@[simp]
theorem isString_nil : IsString p [] x y ↔ x = y := Iff.rfl

@[simp]
theorem isString_cons {s : Σ i, C i × C i} :
    IsString p (s :: l) x y ↔ p ⟨s.1, s.2.1⟩ = x ∧ IsString p l (p ⟨s.1, s.2.2⟩) y := Iff.rfl

/-- A string for a concatenation of lists is a string for the first list followed by a string for
the second. -/
theorem isString_append :
    IsString p (l ++ l') x y ↔ ∃ z, IsString p l x z ∧ IsString p l' z y := by
  induction l generalizing x with
  | nil => simp
  | cons s l ih => simp [ih, and_assoc]

/-- Reversing a string from `x` to `y`, and exchanging the two points of each pair, gives a string
from `y` to `x`. -/
theorem IsString.reverse (h : IsString p l x y) :
    IsString p (l.map fun s ↦ (⟨s.1, s.2.swap⟩ : Σ i, C i × C i)).reverse y x := by
  induction l generalizing x with
  | nil => simpa using h.symm
  | cons s l ih =>
    obtain ⟨rfl, hl⟩ := isString_cons.1 h
    simpa [isString_append] using ih hl

@[simp]
theorem stringLength_nil : stringLength d [] = 0 := by simp [stringLength]

@[simp]
theorem stringLength_cons (s : Σ i, C i × C i) :
    stringLength d (s :: l) = d s.1 s.2.1 s.2.2 + stringLength d l := by simp [stringLength]

@[simp]
theorem stringLength_append :
    stringLength d (l ++ l') = stringLength d l + stringLength d l' := by simp [stringLength]

/-- For symmetric distances on the cells, a reversed string is as long as the string. -/
theorem stringLength_reverse (hd : ∀ i a b, d i a b = d i b a) :
    stringLength d (l.map fun s ↦ (⟨s.1, s.2.swap⟩ : Σ i, C i × C i)).reverse =
      stringLength d l := by
  simp only [stringLength, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ ↦ hd s.1 s.2.2 s.2.1

/-! ### The string pseudometric -/

/-- The string pseudometric is at most the length of any string. -/
theorem IsString.stringDist_le (h : IsString p l x y) : stringDist p d x y ≤ stringLength d l :=
  iInf₂_le l h

/-- A strict bound on the string pseudometric is witnessed by a string. -/
theorem stringDist_lt_iff {c : ℝ≥0∞} :
    stringDist p d x y < c ↔ ∃ l, IsString p l x y ∧ stringLength d l < c := by
  simp [stringDist, iInf_lt_iff]

/-- For finite distances on the cells, two points are at finite distance exactly when a string joins
them. -/
theorem stringDist_ne_top_iff (hd : ∀ i a b, d i a b ≠ ∞) :
    stringDist p d x y ≠ ∞ ↔ ∃ l, IsString p l x y := by
  have hl (l : List (Σ i, C i × C i)) : stringLength d l < ∞ := by
    induction l with
    | nil => simp
    | cons s l ih => simpa [ih] using (hd s.1 s.2.1 s.2.2).lt_top
  simp [← lt_top_iff_ne_top, stringDist_lt_iff, hl]

@[simp]
theorem stringDist_self (x : X) : stringDist p d x x = 0 :=
  nonpos_iff_eq_zero.1 <| (isString_nil.2 rfl).stringDist_le.trans_eq stringLength_nil

/-- The map from the cells does not increase distances. -/
theorem stringDist_apply_le (i : ι) (a b : C i) :
    stringDist p d (p ⟨i, a⟩) (p ⟨i, b⟩) ≤ d i a b := by
  have h : IsString p [⟨i, a, b⟩] (p ⟨i, a⟩) (p ⟨i, b⟩) := by simp
  simpa using h.stringDist_le (d := d)

theorem stringDist_triangle (x y z : X) :
    stringDist p d x z ≤ stringDist p d x y + stringDist p d y z := by
  simp only [stringDist, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun l' hl' ↦ le_iInf₂ fun l hl ↦ ?_
  exact
    (isString_append.2 ⟨y, hl, hl'⟩).stringDist_le.trans_eq stringLength_append

/-- The string pseudometric is symmetric when the distances on the cells are. -/
theorem stringDist_comm (hd : ∀ i a b, d i a b = d i b a) (x y : X) :
    stringDist p d x y = stringDist p d y x := by
  have key (x y : X) : stringDist p d y x ≤ stringDist p d x y :=
    le_iInf₂ fun l hl ↦ hl.reverse.stringDist_le.trans_eq (stringLength_reverse hd)
  exact (key y x).antisymm (key x y)

/-- The string pseudometric is the largest function that vanishes on the diagonal, satisfies the
triangle inequality and is at most `d i` on each cell. -/
theorem le_stringDist {ρ : X → X → ℝ≥0∞} (hself : ∀ x, ρ x x = 0)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hle : ∀ i a b, ρ (p ⟨i, a⟩) (p ⟨i, b⟩) ≤ d i a b) (x y : X) :
    ρ x y ≤ stringDist p d x y := by
  refine le_iInf₂ fun l hl ↦ ?_
  induction l generalizing x with
  | nil => simp [isString_nil.1 hl, hself]
  | cons s l ih =>
    obtain ⟨rfl, hl'⟩ := isString_cons.1 hl
    rw [stringLength_cons]
    exact (htri _ _ _).trans (add_le_add (hle _ _ _) (ih _ hl'))

/-- A comparison of the distances on the cells passes to the string pseudometrics. The factor `c`
must be nonzero, since `0 * ∞ = 0` while points joined by no string are at distance `∞`, and
finite, since `∞ * 0 = 0` while points at distance `0` may be joined by no string of length `0`. -/
theorem stringDist_le_mul_stringDist {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (h : ∀ i a b, d i a b ≤ c * d' i a b) (x y : X) :
    stringDist p d x y ≤ c * stringDist p d' x y := by
  rw [← ENNReal.div_le_iff' hc hc']
  refine le_stringDist (ρ := fun x y ↦ stringDist p d x y / c) (by simp)
    (fun x y z ↦ ?_) (fun i a b ↦ ?_) x y
  · rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right (stringDist_triangle x y z) c
  · exact (ENNReal.div_le_iff' hc hc').2 ((stringDist_apply_le i a b).trans (h i a b))

/-- Smaller distances on the cells give a smaller string pseudometric. -/
theorem stringDist_mono (h : ∀ i a b, d i a b ≤ d' i a b) (x y : X) :
    stringDist p d x y ≤ stringDist p d' x y :=
  le_stringDist stringDist_self stringDist_triangle
    (fun i a b ↦ (stringDist_apply_le i a b).trans (h i a b)) x y

/-- If only points of the same cell are glued to each other, a string stays in one cell. -/
theorem IsString.fst_eq (hp : ∀ u v, p u = p v → u.1 = v.1) {i j : ι} {a : C i} {b : C j}
    (h : IsString p l (p ⟨i, a⟩) (p ⟨j, b⟩)) : i = j := by
  induction l generalizing i with
  | nil => exact hp _ _ (isString_nil.1 h)
  | cons s l ih =>
    obtain ⟨hs, h'⟩ := isString_cons.1 h
    exact (hp _ _ hs).symm.trans (ih h')

/-- If only points of the same cell are glued to each other, points of distinct cells are at string
distance `∞`. -/
theorem stringDist_eq_top_of_ne (hp : ∀ u v, p u = p v → u.1 = v.1) {i j : ι} (hij : i ≠ j)
    (a : C i) (b : C j) : stringDist p d (p ⟨i, a⟩) (p ⟨j, b⟩) = ∞ := by
  simp only [stringDist, iInf_eq_top]
  exact fun l hl ↦ absurd (hl.fst_eq hp) hij

/-- If no point of the cell `C i` is glued to another point, the string pseudometric restricts to
the given distance on `C i`. -/
theorem stringDist_apply_eq {i : ι} (hp : ∀ (a : C i) s, p ⟨i, a⟩ = p s → ⟨i, a⟩ = s)
    (hself : ∀ a, d i a a = 0) (htri : ∀ a b c, d i a c ≤ d i a b + d i b c) (a b : C i) :
    stringDist p d (p ⟨i, a⟩) (p ⟨i, b⟩) = d i a b := by
  refine (stringDist_apply_le i a b).antisymm (le_iInf₂ fun l hl ↦ ?_)
  induction l generalizing a with
  | nil =>
    obtain rfl := sigma_mk_injective (hp a _ (isString_nil.1 hl))
    simp [hself]
  | cons s l ih =>
    obtain ⟨j, a', c⟩ := s
    obtain ⟨hs, hl'⟩ := isString_cons.1 hl
    obtain ⟨rfl, hs⟩ := Sigma.mk.inj_iff.1 (hp a _ hs.symm)
    obtain rfl := eq_of_heq hs
    rw [stringLength_cons]
    exact (htri _ c _).trans (add_le_add_right (ih c hl') _)

variable (p d) in
/-- The string pseudometric as an extended pseudometric on the glued space. It is not an instance:
the glued space has its quotient topology, which is finer in general. -/
@[instance_reducible]
def stringPseudoEMetricSpace (hd : ∀ i a b, d i a b = d i b a) : PseudoEMetricSpace X where
  edist := stringDist p d
  edist_self := stringDist_self
  edist_comm := stringDist_comm hd
  edist_triangle := stringDist_triangle

theorem edist_stringPseudoEMetricSpace (hd : ∀ i a b, d i a b = d i b a) (x y : X) :
    (stringPseudoEMetricSpace p d hd).edist x y = stringDist p d x y := (rfl)

/-! ### Length structure -/

/-- Suppose any two points `a` and `b` of a cell at finite distance are joined by a segment in the
cell, a curve parametrised by `[0, 1]` that is Lipschitz with constant `d i a b`. Then the string
pseudometric is a length structure: the segments of the pairs of a string of finite length
concatenate to a path no longer than the string. -/
theorem isLengthSpace_of_edist_eq_stringDist [PseudoEMetricSpace X]
    (hX : ∀ x y : X, edist x y = stringDist p d x y)
    (hseg : ∀ i a b, d i a b ≠ ∞ → ∃ c : I → C i, c 0 = a ∧ c 1 = b ∧
      ∀ s t, d i (c s) (c t) ≤ d i a b * edist s t) :
    IsLengthSpace X := by
  refine isLengthSpace_iff_edist_eq_intrinsicEDist.2 fun x y ↦
    (edist_le_intrinsicEDist x y).antisymm ?_
  rw [hX]
  refine le_stringDist intrinsicEDist_self intrinsicEDist_triangle (fun i a b ↦ ?_) x y
  by_cases hab : d i a b = ∞
  · simp [hab]
  -- The segment from `a` to `b`, as a path of the glued space.
  obtain ⟨c, rfl, rfl, hc⟩ := hseg i a b hab
  have hlip : LipschitzWith (d i (c 0) (c 1)).toNNReal fun t ↦ p ⟨i, c t⟩ := fun s t ↦ by
    rw [ENNReal.coe_toNNReal hab, hX]
    exact (stringDist_apply_le i _ _).trans (hc s t)
  let γ : Path (p ⟨i, c 0⟩) (p ⟨i, c 1⟩) := ⟨⟨_, hlip.continuous⟩, rfl, rfl⟩
  refine γ.intrinsicEDist_le_eVariationOn.trans ?_
  simpa [γ, ENNReal.coe_toNNReal hab] using
    hlip.lipschitzOnWith.eVariationOn_unitInterval_le (s := univ)

end TauCeti
