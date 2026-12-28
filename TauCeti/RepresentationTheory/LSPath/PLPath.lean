/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Chain
public import TauCeti.LinearAlgebra.Ray

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Piecewise-linear paths up to reparametrization

Littelmann's path model works with piecewise-linear paths `π : [0, 1] → V` starting at `π 0 = 0`
in a vector space `V` over an ordered field `𝕜` (the weight space `X ⊗ ℚ` or `X ⊗ ℝ` of a root
datum), identified up to nondecreasing surjective piecewise-linear reparametrization. A finite
presentation of such a path is a subdivision `0 = t₀ ≤ t₁ ≤ ⋯ ≤ tₙ = 1` on whose pieces `π` is
affine; it is recorded by its list of *segments* `[v₁, …, vₙ]`, `vₖ = π tₖ - π tₖ₋₁`. The lengths
`tₖ - tₖ₋₁` are not recorded, since a reparametrization can change them at will. Two elementary
moves change a presentation but are meant not to change the path it presents:

* a *merge* `[…, v, w, …] ↦ […, v + w, …]` of two adjacent segments pointing in the same
  direction (`SameRay 𝕜 v w`), whose inverse subdivides a segment;
* the removal `[…, 0, …] ↦ […, …]` of a stationary segment.

This file develops these presentations and their normal form. The algorithm
`TauCeti.PLPath.normalize` removes the stationary segments and merges adjacent segments pointing
in the same direction, using only the vector-space operations of `V` (so a presentation over `ℚ`
stays over `ℚ`; no Euclidean arc length is involved). Its output is reduced, and two segment lists
have the same normal form exactly when they are related by the elementary moves. The type
`TauCeti.PLPath 𝕜 V` models paths by reduced segment lists, with Littelmann's concatenation
`π₁ * π₂` as a monoid structure, the endpoint `π 1`, and the reversed path `t ↦ π (1 - t) - π 1`.

This file works with segment lists only. The parametrized paths `𝕜 → V` of presentations with
durations (running over `[0, duration p]`), and the theorem that two presentations are
reparametrizations of a common one exactly when their normal forms agree, are in
`TauCeti/RepresentationTheory/LSPath/Reparametrization.lean`.

## Main definitions

* `TauCeti.PLPath.normalize`: the normal form of a segment list, computed by
  `TauCeti.PLPath.consMerge`.
* `TauCeti.PLPath.IsReduced`: a segment list with no stationary segment and no two adjacent
  segments pointing in the same direction.
* `TauCeti.PLPath.Move`: the elementary moves between segment lists.
* `TauCeti.PLPath`: the model of piecewise-linear paths up to reparametrization by reduced
  segment lists.
* `TauCeti.PLPath.ofSegments`: the path presented by a segment list.
* `TauCeti.PLPath.endpoint`, `TauCeti.PLPath.reverse`, `TauCeti.PLPath.straight`: the endpoint,
  the reversed path and the straight path `t ↦ t • v`.
* `TauCeti.PLPath.map`, `TauCeti.PLPath.mapSemilinear`: the linear image of a path, and the
  semilinear image along a monotone scalar homomorphism.

## Main results

* `TauCeti.PLPath.normalize_eq_self_iff`: a segment list is its own normal form exactly when it is
  reduced.
* `TauCeti.PLPath.normalize_eq_normalize_iff`, `TauCeti.PLPath.ofSegments_eq_ofSegments_iff`: two
  segment lists have the same normal form, that is define the same `TauCeti.PLPath`, exactly when
  they are related by the elementary moves.
* `TauCeti.PLPath.ofSegments_append`: concatenation of presentations presents the product.
* `TauCeti.PLPath.endpoint_mul`, `TauCeti.PLPath.reverse_mul`, `TauCeti.PLPath.reverse_reverse`:
  the endpoint is additive and reversal is an involutive anti-automorphism.
* `TauCeti.PLPath.straight_add`: a straight path along `v + w`, for `v` and `w` in the same ray,
  is the concatenation of the straight paths along `v` and along `w`.
* `TauCeti.PLPath.straight_smul_mul_straight_smul`, `TauCeti.PLPath.ofSegments_smul_cons_smul_cons`:
  subdividing a straight path, or a segment of a segment list, along a ray.
* `TauCeti.PLPath.ofSegments_append_cut_eq`: cutting a segment at a fraction `θ ∈ [0, 1]`, in the
  middle of a segment list, does not change the presented path.
* `TauCeti.PLPath.ofSegments_div_smul_cons_sub_div_smul_cons`: subdividing a segment of a segment
  list at a fraction `d / e` with `0 ≤ d ≤ e`.
* `TauCeti.PLPath.ofSegments_ofFn_smul_comp_of_monotone`: regrouping segments along a monotone
  map does not change the presented path.
* `TauCeti.PLPath.map_injective`, `TauCeti.PLPath.map_smul_id_injective`: injective linear maps
  (in particular nonzero scalar dilations) commute with normalization and act injectively on
  piecewise-linear paths.

## References

* P. Littelmann, *A Littlewood-Richardson rule for symmetrizable Kac-Moody algebras*, Invent.
  Math. 116 (1994), §1.
* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  §1.
-/

public section

namespace TauCeti

universe u v

namespace PLPath

open Relation

variable (𝕜 : Type u) {V : Type v} [Field 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V]

/-! ### The normalization algorithm -/

open scoped Classical in
/-- Prepend the segment `v` to the segment list `l`, merging it into the first segment of `l` when
the two point in the same direction, and dropping it when `v = 0` and `l` is empty. This is the
single step of `TauCeti.PLPath.normalize`. -/
noncomputable def consMerge (v : V) : List V → List V
  | [] => if v = 0 then [] else [v]
  | w :: l => if SameRay 𝕜 v w then (v + w) :: l else v :: w :: l

/-- The normal form of a segment list: the stationary segments are removed and adjacent segments
pointing in the same direction are merged, by prepending the segments one at a time with
`TauCeti.PLPath.consMerge`. -/
noncomputable def normalize (l : List V) : List V :=
  l.foldr (consMerge 𝕜) []

/-- A segment list is *reduced* if it has no stationary (zero) segment and no two adjacent segments
point in the same direction. Reduced lists are the normal forms of
`TauCeti.PLPath.normalize`. -/
structure IsReduced (l : List V) : Prop where
  /-- No segment is stationary. -/
  ne_zero : ∀ v ∈ l, v ≠ 0
  /-- No two adjacent segments point in the same direction. -/
  isChain : l.IsChain fun v w ↦ ¬ SameRay 𝕜 v w

/-- The elementary moves between segment lists, which change the presentation of a path but are
meant not to change the path: merging two adjacent segments in the same ray (the inverse of
subdividing a segment), and removing a stationary segment. -/
inductive Move : List V → List V → Prop
  /-- Merge two adjacent segments pointing in the same direction. -/
  | merge (l₁ l₂ : List V) {v w : V} :
      SameRay 𝕜 v w → Move (l₁ ++ v :: w :: l₂) (l₁ ++ (v + w) :: l₂)
  /-- Remove a stationary segment. -/
  | erase_zero (l₁ l₂ : List V) : Move (l₁ ++ 0 :: l₂) (l₁ ++ l₂)

variable {𝕜} {v w : V} {l l₁ l₂ : List V}

@[simp]
theorem consMerge_zero (l : List V) : consMerge 𝕜 0 l = l := by
  cases l <;> simp [consMerge, SameRay.zero_left]

theorem consMerge_nil_of_ne_zero (hv : v ≠ 0) : consMerge 𝕜 v [] = [v] := by
  simp [consMerge, hv]

theorem consMerge_cons_of_sameRay (h : SameRay 𝕜 v w) : consMerge 𝕜 v (w :: l) = (v + w) :: l := by
  simp [consMerge, h]

theorem consMerge_cons_of_not_sameRay (h : ¬ SameRay 𝕜 v w) :
    consMerge 𝕜 v (w :: l) = v :: w :: l := by
  simp [consMerge, h]

/-- Prepending two segments in the same ray one after the other is the same as prepending their
sum. -/
theorem consMerge_consMerge (h : SameRay 𝕜 v w) (l : List V) :
    consMerge 𝕜 v (consMerge 𝕜 w l) = consMerge 𝕜 (v + w) l := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  cases l with
  | nil => simp [consMerge_nil_of_ne_zero, hw, h.add_ne_zero hv, consMerge_cons_of_sameRay h]
  | cons u l =>
    by_cases hwu : SameRay 𝕜 w u
    · rw [consMerge_cons_of_sameRay hwu,
        consMerge_cons_of_sameRay (h.trans_of_ne_zero (SameRay.rfl.add_right hwu) hw),
        consMerge_cons_of_sameRay ((h.sameRay_add_left_iff hw).2 hwu), add_assoc]
    · rw [consMerge_cons_of_not_sameRay hwu, consMerge_cons_of_sameRay h,
        consMerge_cons_of_not_sameRay (mt (h.sameRay_add_left_iff hw).1 hwu)]

private theorem foldr_consMerge_consMerge (v : V) (m r : List V) :
    (consMerge 𝕜 v m).foldr (consMerge 𝕜) r = consMerge 𝕜 v (m.foldr (consMerge 𝕜) r) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  cases m with
  | nil => simp [consMerge_nil_of_ne_zero hv]
  | cons w m =>
    by_cases h : SameRay 𝕜 v w
    · simp [consMerge_cons_of_sameRay h, consMerge_consMerge h]
    · simp [consMerge_cons_of_not_sameRay h]

private theorem foldr_consMerge_normalize (l r : List V) :
    (normalize 𝕜 l).foldr (consMerge 𝕜) r = l.foldr (consMerge 𝕜) r := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [normalize, ← ih, foldr_consMerge_consMerge]

@[simp]
theorem normalize_nil : normalize 𝕜 ([] : List V) = [] :=
  (rfl)

@[simp]
theorem normalize_cons (v : V) (l : List V) :
    normalize 𝕜 (v :: l) = consMerge 𝕜 v (normalize 𝕜 l) :=
  (rfl)

theorem normalize_append (l₁ l₂ : List V) :
    normalize 𝕜 (l₁ ++ l₂) = l₁.foldr (consMerge 𝕜) (normalize 𝕜 l₂) :=
  List.foldr_append

@[simp]
theorem normalize_normalize (l : List V) : normalize 𝕜 (normalize 𝕜 l) = normalize 𝕜 l :=
  foldr_consMerge_normalize l []

@[simp]
theorem normalize_normalize_append (l₁ l₂ : List V) :
    normalize 𝕜 (normalize 𝕜 l₁ ++ l₂) = normalize 𝕜 (l₁ ++ l₂) := by
  rw [normalize_append, normalize_append, foldr_consMerge_normalize]

@[simp]
theorem normalize_append_normalize (l₁ l₂ : List V) :
    normalize 𝕜 (l₁ ++ normalize 𝕜 l₂) = normalize 𝕜 (l₁ ++ l₂) := by
  rw [normalize_append, normalize_append, normalize_normalize]

/-- Prepending a segment with `TauCeti.PLPath.consMerge` adds it to the endpoint. -/
@[simp]
theorem sum_consMerge (v : V) (l : List V) : (consMerge 𝕜 v l).sum = v + l.sum := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  cases l with
  | nil => simp [consMerge_nil_of_ne_zero hv]
  | cons w m =>
    by_cases hvw : SameRay 𝕜 v w
    · simp [consMerge_cons_of_sameRay hvw, add_assoc]
    · simp [consMerge_cons_of_not_sameRay hvw]

/-- Normalization preserves the endpoint `v₁ + ⋯ + vₙ` of a presentation. -/
@[simp]
theorem sum_normalize (l : List V) : (normalize 𝕜 l).sum = l.sum := by
  induction l <;> simp [*]

@[simp]
theorem consMerge_eq_nil_iff : consMerge 𝕜 v l = [] ↔ v = 0 ∧ l = [] := by
  cases l with
  | nil => by_cases hv : v = 0 <;> simp [consMerge, hv]
  | cons w m => by_cases hvw : SameRay 𝕜 v w <;> simp [consMerge, hvw]

/-- The normal form of a segment list is empty exactly when every segment is stationary. -/
@[simp]
theorem normalize_eq_nil_iff : normalize 𝕜 l = [] ↔ ∀ v ∈ l, v = 0 := by
  induction l <;> simp [*]

/-! ### Reduced segment lists -/

@[simp]
theorem isReduced_nil : IsReduced 𝕜 ([] : List V) :=
  ⟨by simp, .nil⟩

theorem isReduced_cons_iff :
    IsReduced 𝕜 (v :: l) ↔ v ≠ 0 ∧ (∀ w ∈ l.head?, ¬ SameRay 𝕜 v w) ∧ IsReduced 𝕜 l := by
  constructor
  · rintro ⟨h0, hc⟩
    rw [List.isChain_cons] at hc
    exact ⟨h0 v (by simp), hc.1, fun u hu ↦ h0 u (by simp [hu]), hc.2⟩
  · rintro ⟨hv, hh, h0, hc⟩
    refine ⟨?_, List.isChain_cons.2 ⟨hh, hc⟩⟩
    simpa [hv] using h0

theorem IsReduced.consMerge (h : IsReduced 𝕜 l) (v : V) : IsReduced 𝕜 (consMerge 𝕜 v l) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa
  cases l with
  | nil => simpa [consMerge_nil_of_ne_zero hv, isReduced_cons_iff]
  | cons w m =>
    obtain ⟨hw, hwm, hm⟩ := isReduced_cons_iff.1 h
    by_cases hvw : SameRay 𝕜 v w
    · rw [consMerge_cons_of_sameRay hvw, isReduced_cons_iff]
      exact ⟨hvw.add_ne_zero hv, fun u hu h' ↦ hwm u hu ((hvw.sameRay_add_left_iff hw).1 h'), hm⟩
    · rw [consMerge_cons_of_not_sameRay hvw, isReduced_cons_iff]
      exact ⟨hv, by simpa using hvw, h⟩

theorem isReduced_normalize (l : List V) : IsReduced 𝕜 (normalize 𝕜 l) := by
  induction l with
  | nil => exact isReduced_nil
  | cons v l ih => exact ih.consMerge v

/-- Normalization only merges segments in the same ray and drops stationary ones. So if a set `T`
contains `v + w` for all `v, w ∈ T` in the same ray, and contains every nonstationary segment of
`l`, then it contains every segment of `normalize 𝕜 l`. -/
theorem mem_of_mem_normalize {T : Set V} (hT : ∀ v ∈ T, ∀ w ∈ T, SameRay 𝕜 v w → v + w ∈ T)
    (hl : ∀ v ∈ l, v ≠ 0 → v ∈ T) {v : V} (hv : v ∈ normalize 𝕜 l) : v ∈ T := by
  induction l generalizing v with
  | nil => simp at hv
  | cons u l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    have ih' := fun w hw ↦ ih hl.2 (v := w) hw
    rw [normalize_cons] at hv
    by_cases hu : u = 0
    · exact ih' v (by simpa [hu, consMerge_zero] using hv)
    rcases hm : normalize 𝕜 l with _ | ⟨w, m⟩
    · rw [hm, consMerge_nil_of_ne_zero hu, List.mem_singleton] at hv
      exact hv ▸ hl.1 hu
    rw [hm] at hv ih'
    by_cases huw : SameRay 𝕜 u w
    · rw [consMerge_cons_of_sameRay huw, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hT u (hl.1 hu) w (ih' w (by simp)) huw
      · exact ih' v (List.mem_cons_of_mem _ hv)
    · rw [consMerge_cons_of_not_sameRay huw, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hl.1 hu
      · exact ih' v hv

theorem IsReduced.normalize_eq (h : IsReduced 𝕜 l) : normalize 𝕜 l = l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨hv, hvl, hl⟩ := isReduced_cons_iff.1 h
    rw [normalize_cons, ih hl]
    cases l with
    | nil => exact consMerge_nil_of_ne_zero hv
    | cons w m => exact consMerge_cons_of_not_sameRay (hvl w rfl)

/-- A segment list is its own normal form exactly when it is reduced. -/
theorem normalize_eq_self_iff : normalize 𝕜 l = l ↔ IsReduced 𝕜 l :=
  ⟨fun h ↦ h ▸ isReduced_normalize l, IsReduced.normalize_eq⟩

/-- Reversing the order of the segments and negating them preserves reducedness. -/
theorem IsReduced.reverse_map_neg (h : IsReduced 𝕜 l) : IsReduced 𝕜 (l.map Neg.neg).reverse := by
  refine ⟨?_, ?_⟩
  · simp only [List.mem_reverse, List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    exact neg_ne_zero.2 (h.ne_zero v hv)
  rw [List.isChain_reverse, List.isChain_map]
  exact h.isChain.imp fun v w hvw h' ↦ hvw (sameRay_neg_iff.1 h').symm

/-! ### Elementary moves -/

theorem Move.cons (h : Move 𝕜 l₁ l₂) (v : V) : Move 𝕜 (v :: l₁) (v :: l₂) := by
  cases h with
  | merge m₁ m₂ hvw => exact .merge (v :: m₁) m₂ hvw
  | erase_zero m₁ m₂ => exact .erase_zero (v :: m₁) m₂

theorem Move.reverse_map_neg (h : Move 𝕜 l₁ l₂) :
    Move 𝕜 (l₁.map Neg.neg).reverse (l₂.map Neg.neg).reverse := by
  cases h with
  | merge m₁ m₂ hvw =>
    have := Move.merge ((m₂.map Neg.neg).reverse) ((m₁.map Neg.neg).reverse)
      (sameRay_neg_iff.2 hvw.symm)
    simpa [add_comm] using this
  | erase_zero m₁ m₂ =>
    simpa using Move.erase_zero ((m₂.map Neg.neg).reverse) ((m₁.map Neg.neg).reverse)

/-- An elementary move does not change the normal form. -/
theorem Move.normalize_eq (h : Move 𝕜 l₁ l₂) : normalize 𝕜 l₁ = normalize 𝕜 l₂ := by
  cases h with
  | merge m₁ m₂ hvw => simp [normalize_append, consMerge_consMerge hvw]
  | erase_zero m₁ m₂ => simp [normalize_append]

/-- Prepending a segment with `TauCeti.PLPath.consMerge` is a sequence of elementary moves. -/
theorem reflTransGen_move_consMerge (v : V) (l : List V) :
    ReflTransGen (Move 𝕜) (v :: l) (consMerge 𝕜 v l) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using ReflTransGen.single (Move.erase_zero [] l)
  cases l with
  | nil => simpa [consMerge_nil_of_ne_zero hv] using ReflTransGen.refl
  | cons w m =>
    by_cases hvw : SameRay 𝕜 v w
    · simpa [consMerge_cons_of_sameRay hvw] using ReflTransGen.single (Move.merge [] m hvw)
    · simpa [consMerge_cons_of_not_sameRay hvw] using ReflTransGen.refl

/-- Every segment list is connected to its normal form by elementary moves. -/
theorem reflTransGen_move_normalize (l : List V) : ReflTransGen (Move 𝕜) l (normalize 𝕜 l) := by
  induction l with
  | nil => exact .refl
  | cons v l ih =>
    exact (ih.lift (v :: ·) fun _ _ h ↦ h.cons v).trans (reflTransGen_move_consMerge v _)

/-- Two segment lists have the same normal form exactly when they are related by elementary
moves: the normal form is a complete invariant for the elementary moves. -/
theorem normalize_eq_normalize_iff :
    normalize 𝕜 l₁ = normalize 𝕜 l₂ ↔ EqvGen (Move 𝕜) l₁ l₂ := by
  constructor
  · intro h
    have h₁ := Relation.reflTransGen_le_eqvGen _ _ _ (reflTransGen_move_normalize (𝕜 := 𝕜) l₁)
    have h₂ := Relation.reflTransGen_le_eqvGen _ _ _ (reflTransGen_move_normalize (𝕜 := 𝕜) l₂)
    exact h₁.trans _ _ _ (h ▸ h₂.symm _ _)
  · intro h
    induction h with
    | rel _ _ h => exact h.normalize_eq
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem normalize_reverse_map_neg (l : List V) :
    normalize 𝕜 (l.map Neg.neg).reverse = ((normalize 𝕜 l).map Neg.neg).reverse := by
  rw [← (isReduced_normalize l).reverse_map_neg.normalize_eq, normalize_eq_normalize_iff]
  exact Relation.reflTransGen_le_eqvGen _ _ _
    ((reflTransGen_move_normalize l).lift _ fun _ _ h ↦ h.reverse_map_neg)

end PLPath

/-- A model of piecewise-linear paths `π : [0, 1] → V` with `π 0 = 0`, up to nondecreasing
surjective piecewise-linear reparametrization, by reduced segment lists: a path is meant to be
recorded by the successive displacements along its maximal straight pieces. See
`TauCeti.PLPath.ofSegments` for the path presented by an arbitrary segment list, and
`TauCeti.PLPath.ofSegments_map_snd_eq_iff_exists_isReparam` for the comparison with parametrized
paths. -/
@[ext]
structure PLPath (𝕜 : Type u) (V : Type v) [Field 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] where
  /-- The segments of the path, in order. -/
  segments : List V
  /-- The segment list is reduced. -/
  isReduced : PLPath.IsReduced 𝕜 segments

namespace PLPath

open Relation

variable (𝕜 : Type u) {V : Type v} [Field 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] {v w : V} {l l₁ l₂ : List V}

/-! ### Paths presented by segment lists -/

/-- The path presented by a segment list: it traverses the segments in order. -/
noncomputable def ofSegments (l : List V) : PLPath 𝕜 V :=
  ⟨normalize 𝕜 l, isReduced_normalize l⟩

/-- The straight path `t ↦ t • v`. -/
noncomputable def straight (v : V) : PLPath 𝕜 V :=
  ofSegments 𝕜 [v]

variable {𝕜}

theorem straight_def (v : V) : straight 𝕜 v = ofSegments 𝕜 [v] :=
  (rfl)

@[simp]
theorem segments_ofSegments (l : List V) : (ofSegments 𝕜 l).segments = normalize 𝕜 l :=
  (rfl)

@[simp]
theorem ofSegments_segments (p : PLPath 𝕜 V) : ofSegments 𝕜 p.segments = p :=
  PLPath.ext p.isReduced.normalize_eq

theorem ofSegments_surjective : Function.Surjective (ofSegments 𝕜 : List V → PLPath 𝕜 V) :=
  fun p ↦ ⟨p.segments, ofSegments_segments p⟩

/-- Two segment lists define the same `TauCeti.PLPath`, that is have the same normal form, exactly
when they are related by elementary moves. -/
theorem ofSegments_eq_ofSegments_iff :
    ofSegments 𝕜 l₁ = ofSegments 𝕜 l₂ ↔ EqvGen (Move 𝕜) l₁ l₂ := by
  rw [PLPath.ext_iff, segments_ofSegments, segments_ofSegments, normalize_eq_normalize_iff]

/-! ### Concatenation -/

/-- The constant path at `0`. -/
instance : One (PLPath 𝕜 V) :=
  ⟨⟨[], isReduced_nil⟩⟩

/-- Littelmann's concatenation `π₁ * π₂`: traverse `π₁`, then the translate of `π₂` by the endpoint
of `π₁`. -/
noncomputable instance : Mul (PLPath 𝕜 V) :=
  ⟨fun p q ↦ ofSegments 𝕜 (p.segments ++ q.segments)⟩

@[simp]
theorem segments_one : (1 : PLPath 𝕜 V).segments = [] :=
  (rfl)

@[simp]
theorem segments_mul (p q : PLPath 𝕜 V) :
    (p * q).segments = normalize 𝕜 (p.segments ++ q.segments) :=
  (rfl)

@[simp]
theorem ofSegments_nil : ofSegments 𝕜 ([] : List V) = 1 :=
  (rfl)

/-- A segment list presents the constant path exactly when every segment is stationary. -/
@[simp]
theorem ofSegments_eq_one_iff : ofSegments 𝕜 l = 1 ↔ ∀ v ∈ l, v = 0 := by
  rw [PLPath.ext_iff, segments_ofSegments, segments_one, normalize_eq_nil_iff]

@[simp]
theorem ofSegments_append (l₁ l₂ : List V) :
    ofSegments 𝕜 (l₁ ++ l₂) = ofSegments 𝕜 l₁ * ofSegments 𝕜 l₂ :=
  PLPath.ext (by simp)

noncomputable instance : Monoid (PLPath 𝕜 V) where
  mul_assoc p q r := PLPath.ext (by simp)
  one_mul p := by
    rw [← ofSegments_nil, ← ofSegments_segments p, ← ofSegments_append, List.nil_append]
  mul_one p := by
    rw [← ofSegments_nil, ← ofSegments_segments p, ← ofSegments_append, List.append_nil]

/-- A path presented by `v :: l` is the straight path along `v` followed by the path presented by
`l`. -/
theorem ofSegments_cons (v : V) (l : List V) :
    ofSegments 𝕜 (v :: l) = straight 𝕜 v * ofSegments 𝕜 l := by
  rw [straight, ← ofSegments_append, List.singleton_append]

/-- A stationary first segment does not change the presented path. -/
@[simp]
theorem ofSegments_zero_cons (l : List V) : ofSegments 𝕜 ((0 : V) :: l) = ofSegments 𝕜 l :=
  PLPath.ext (by rw [segments_ofSegments, segments_ofSegments, normalize_cons, consMerge_zero])

/-- Every path is the concatenation of the straight paths along its segments. -/
theorem prod_map_straight (l : List V) : (l.map (straight 𝕜)).prod = ofSegments 𝕜 l := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.map_cons, List.prod_cons, ih, ofSegments_cons]

/-- Removing the segments a predicate rejects does not change the presented path, provided each
rejected entry gives a stationary segment. -/
theorem ofSegments_map_filter {α : Type*} (g : α → V) {q : α → Bool} (l : List α)
    (hq : ∀ a ∈ l, q a = false → g a = 0) :
    ofSegments 𝕜 ((l.filter q).map g) = ofSegments 𝕜 (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun a' ha' ↦ hq a' (List.mem_cons_of_mem _ ha')
    by_cases ha : q a
    · rw [List.filter_cons_of_pos ha, List.map_cons, List.map_cons, ofSegments_cons, ih',
        ← ofSegments_cons]
    · rw [List.filter_cons_of_neg ha, ih', List.map_cons,
        hq a List.mem_cons_self (by simpa using ha), ofSegments_zero_cons]

/-! ### The endpoint -/

/-- The endpoint `π 1` of a path, the sum of its segments. -/
def endpoint (p : PLPath 𝕜 V) : V :=
  p.segments.sum

theorem endpoint_def (p : PLPath 𝕜 V) : p.endpoint = p.segments.sum :=
  (rfl)

@[simp]
theorem endpoint_ofSegments (l : List V) : (ofSegments 𝕜 l).endpoint = l.sum :=
  sum_normalize l

@[simp]
theorem endpoint_one : (1 : PLPath 𝕜 V).endpoint = 0 :=
  (rfl)

@[simp]
theorem endpoint_mul (p q : PLPath 𝕜 V) : (p * q).endpoint = p.endpoint + q.endpoint := by
  simp [endpoint]

@[simp]
theorem endpoint_pow (p : PLPath 𝕜 V) (n : ℕ) : (p ^ n).endpoint = n • p.endpoint := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, endpoint_mul, ih, succ_nsmul]

/-! ### Reversal -/

/-- The reversed path `t ↦ π (1 - t) - π 1`: its segments are those of `π`, negated and in the
opposite order. -/
def reverse (p : PLPath 𝕜 V) : PLPath 𝕜 V :=
  ⟨(p.segments.map Neg.neg).reverse, p.isReduced.reverse_map_neg⟩

@[simp]
theorem segments_reverse (p : PLPath 𝕜 V) :
    p.reverse.segments = (p.segments.map Neg.neg).reverse :=
  (rfl)

@[simp]
theorem reverse_ofSegments (l : List V) :
    (ofSegments 𝕜 l).reverse = ofSegments 𝕜 (l.map Neg.neg).reverse :=
  PLPath.ext (normalize_reverse_map_neg l).symm

@[simp]
theorem reverse_reverse (p : PLPath 𝕜 V) : p.reverse.reverse = p :=
  PLPath.ext (by simp [List.map_reverse])

theorem reverse_involutive : Function.Involutive (reverse : PLPath 𝕜 V → PLPath 𝕜 V) :=
  reverse_reverse

@[simp]
theorem reverse_one : (1 : PLPath 𝕜 V).reverse = 1 :=
  (rfl)

@[simp]
theorem reverse_mul (p q : PLPath 𝕜 V) : (p * q).reverse = q.reverse * p.reverse :=
  PLPath.ext (by simp [← normalize_reverse_map_neg])

@[simp]
theorem endpoint_reverse (p : PLPath 𝕜 V) : p.reverse.endpoint = -p.endpoint := by
  rw [endpoint, endpoint, segments_reverse, List.sum_neg_reverse]

/-! ### Straight paths -/

theorem segments_straight_of_ne_zero (hv : v ≠ 0) : (straight 𝕜 v).segments = [v] := by
  simp [straight, consMerge_nil_of_ne_zero hv]

@[simp]
theorem straight_zero : straight 𝕜 (0 : V) = 1 :=
  PLPath.ext (by simp [straight])

@[simp]
theorem endpoint_straight (v : V) : (straight 𝕜 v).endpoint = v := by
  simp [straight]

@[simp]
theorem reverse_straight (v : V) : (straight 𝕜 v).reverse = straight 𝕜 (-v) := by
  simp [straight]

/-- Subdivision: the straight path along `v + w`, for `v` and `w` in the same ray, is the straight
path along `v` followed by the straight path along `w`. -/
theorem straight_add (h : SameRay 𝕜 v w) : straight 𝕜 (v + w) = straight 𝕜 v * straight 𝕜 w := by
  rw [straight, straight, straight, ← ofSegments_append, List.singleton_append,
    ofSegments_eq_ofSegments_iff]
  exact .symm _ _ (.rel _ _ (Move.merge [] [] h))

/-- Subdivision along a ray: for `0 ≤ a` and `0 ≤ b`, the straight path along `a • w` followed by
the straight path along `b • w` is the straight path along `(a + b) • w`. -/
theorem straight_smul_mul_straight_smul {a b : 𝕜} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : V) :
    straight 𝕜 (a • w) * straight 𝕜 (b • w) = straight 𝕜 ((a + b) • w) := by
  rw [add_smul, straight_add ((SameRay.sameRay_nonneg_smul_left w ha).nonneg_smul_right hb)]

/-- A straight path along a natural multiple is the concatenation power of the original
straight path. -/
@[simp]
theorem straight_natCast_smul (n : ℕ) (v : V) :
    straight 𝕜 ((n : 𝕜) • v) = straight 𝕜 v ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← straight_smul_mul_straight_smul (Nat.cast_nonneg n) zero_le_one,
      one_smul, ih, pow_succ]

/-- Subdividing a segment along its ray does not change the presented path: for `0 ≤ a` and
`0 ≤ b`, the segments `a • w` and `b • w` present the same path as the single segment
`(a + b) • w`. -/
theorem ofSegments_smul_cons_smul_cons {a b : 𝕜} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : V)
    (l : List V) : ofSegments 𝕜 (a • w :: b • w :: l) = ofSegments 𝕜 ((a + b) • w :: l) := by
  rw [ofSegments_cons, ofSegments_cons, ← mul_assoc, straight_smul_mul_straight_smul ha hb,
    ofSegments_cons]

/-- Cutting a segment `v` of a path at the fraction `θ ∈ [0, 1]`, in the middle of the segments
`a ++ m ++ v :: r`, does not change the path presented by the segments. -/
theorem ofSegments_append_cut_eq {a m r : List V} {v : V} {θ : 𝕜} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ofSegments 𝕜 (a ++ (m ++ [θ • v]) ++ ((1 - θ) • v :: r)) =
      ofSegments 𝕜 (a ++ m ++ v :: r) := by
  have hr : a ++ (m ++ [θ • v]) ++ ((1 - θ) • v :: r) =
      (a ++ m) ++ (θ • v :: (1 - θ) • v :: r) := by
    simp only [List.append_assoc, List.singleton_append]
  rw [hr, ofSegments_append (a ++ m), ofSegments_append (a ++ m),
    ofSegments_smul_cons_smul_cons hθ₀ (sub_nonneg.mpr hθ₁), add_sub_cancel, one_smul]

/-- Subdividing a segment `w` at the fraction `d / e`, for `0 ≤ d ≤ e` and `0 < e`, into the
segments `(d / e) • w` and `((e - d) / e) • w` does not change the presented path. -/
theorem ofSegments_div_smul_cons_sub_div_smul_cons [PosMulReflectLT 𝕜] {d e : 𝕜} (hd : 0 ≤ d)
    (hde : d ≤ e) (he : 0 < e) (w : V) (l : List V) :
    ofSegments 𝕜 ((d / e) • w :: ((e - d) / e) • w :: l) = ofSegments 𝕜 (w :: l) := by
  rw [ofSegments_smul_cons_smul_cons (div_nonneg hd he.le) (div_nonneg (sub_nonneg.2 hde) he.le),
    ← add_div, add_sub_cancel, div_self he.ne', one_smul]

/-- Appending a segment `e • v K` to segments `c k • v k`, `k : Fin n`, all of which vanish after
`K`, adds `e` to the coefficient of `v K`. -/
private theorem ofSegments_ofFn_append_smul {n : ℕ} (v : Fin n → V) {c : Fin n → 𝕜} (hc : 0 ≤ c)
    {K : Fin n} (hK : ∀ k, K < k → c k = 0) {e : 𝕜} (he : 0 ≤ e) :
    ofSegments 𝕜 ((List.ofFn fun k ↦ c k • v k) ++ [e • v K]) =
      ofSegments 𝕜 (List.ofFn fun k ↦ (c k + if k = K then e else 0) • v k) := by
  induction n with
  | zero => exact K.elim0
  | succ n ih =>
    rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append]
    induction K using Fin.lastCases with
    | last =>
      have hne (k : Fin n) : k.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last k).ne
      simp only [hne, ite_true, ite_false, add_zero, List.append_assoc, List.singleton_append]
      rw [ofSegments_append, ofSegments_append, ofSegments_smul_cons_smul_cons (hc _) he]
    | cast K =>
      have hlast : c (Fin.last n) = 0 := hK _ (Fin.castSucc_lt_last K)
      have hne : Fin.last n ≠ K.castSucc := (Fin.castSucc_lt_last K).ne'
      simp only [hlast, hne, ite_false, add_zero, zero_smul, List.append_assoc,
        List.singleton_append, Fin.castSucc_inj]
      rw [ofSegments_append, ofSegments_zero_cons, ← ofSegments_append, ofSegments_append _ [0],
        ofSegments_zero_cons, ofSegments_nil, mul_one]
      exact ih (fun k ↦ v k.castSucc) (fun k ↦ hc _) (fun k hk ↦ hK _ (by simpa using hk))

/-- **Regrouping segments along a monotone map.** For nonnegative coefficients `c` and a monotone
map `σ : Fin m → Fin n`, the segments `c i • v (σ i)` present the same path as the segments
`(∑_{σ i = k} c i) • v k`: consecutive segments along a common vector merge, and the vectors
`v k` that `σ` misses contribute stationary segments. -/
theorem ofSegments_ofFn_smul_comp_of_monotone {m n : ℕ} (v : Fin n → V) {σ : Fin m → Fin n}
    (hσ : Monotone σ) {c : Fin m → 𝕜} (hc : 0 ≤ c) :
    ofSegments 𝕜 (List.ofFn fun i ↦ c i • v (σ i)) =
      ofSegments 𝕜 (List.ofFn fun k ↦ (∑ i, if σ i = k then c i else 0) • v k) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, Finset.univ_eq_empty, Finset.sum_empty, zero_smul]
    rw [ofSegments_nil, eq_comm, ofSegments_eq_one_iff]
    simp
  | succ m ih =>
    have h := ih (σ := fun i ↦ σ i.castSucc) (hσ.comp Fin.strictMono_castSucc.monotone)
      (c := fun i ↦ c i.castSucc) (fun i ↦ hc _)
    rw [List.ofFn_succ', List.concat_eq_append, ofSegments_append, h, ← ofSegments_append,
      ofSegments_ofFn_append_smul v (fun k ↦ Finset.sum_nonneg fun i _ ↦ by
        split_ifs; exacts [hc _, le_rfl]) (fun k hk ↦ Finset.sum_eq_zero fun i _ ↦ by
          simp [((hσ (Fin.castSucc_lt_last i).le).trans_lt hk).ne]) (hc _)]
    simp only [Fin.sum_univ_castSucc, eq_comm (a := σ (Fin.last m))]

/-! ### Semilinear images -/

section SemilinearImages

variable {𝕜' W : Type*} [Field 𝕜'] [PartialOrder 𝕜'] [IsStrictOrderedRing 𝕜']
  [AddCommGroup W] [Module 𝕜' W] {σ : 𝕜 →+* 𝕜'}

/-- Semilinear images along a monotone ring homomorphism preserve elementary path moves. -/
theorem Move.mapSemilinear {l m : List V} (h : Move 𝕜 l m) (g : V →ₛₗ[σ] W) (hσ : Monotone σ) :
    Move 𝕜' (l.map g) (m.map g) := by
  cases h with
  | @merge l m v w hvw => simpa using Move.merge (l.map g) (m.map g) (hvw.mapSemilinear g hσ)
  | erase_zero l m => simpa using Move.erase_zero (l.map g) (m.map g)

/-- Normalizing before taking a semilinear image along a monotone ring hom does not change the path.
-/
theorem ofSegments_map_normalize_semilinear (g : V →ₛₗ[σ] W) (hσ : Monotone σ) (l : List V) :
    ofSegments 𝕜' ((normalize 𝕜 l).map g) = ofSegments 𝕜' (l.map g) :=
  ofSegments_eq_ofSegments_iff.mpr ((Relation.reflTransGen_le_eqvGen _ _ _
    ((reflTransGen_move_normalize l).lift _ fun _ _ h ↦ h.mapSemilinear g hσ)).symm _ _)

/-- The semilinear image of a piecewise-linear path along `g : V →ₛₗ[σ] W` for a monotone scalar
homomorphism `σ`, defined by mapping its normalized segments and presentation-independent by
`TauCeti.PLPath.mapSemilinear_ofSegments`. -/
noncomputable def mapSemilinear (p : PLPath 𝕜 V) (g : V →ₛₗ[σ] W) (_hσ : Monotone σ) :
    PLPath 𝕜' W :=
  ofSegments 𝕜' (p.segments.map g)

/-- Definitional unfolding of `PLPath.mapSemilinear`. -/
theorem mapSemilinear_def (p : PLPath 𝕜 V) (g : V →ₛₗ[σ] W) (hσ : Monotone σ) :
    p.mapSemilinear g hσ = ofSegments 𝕜' (p.segments.map g) := (rfl)

/-- A semilinear image along a monotone ring hom can be computed on any segment presentation. -/
@[simp]
theorem mapSemilinear_ofSegments (l : List V) (g : V →ₛₗ[σ] W) (hσ : Monotone σ) :
    (ofSegments 𝕜 l).mapSemilinear g hσ = ofSegments 𝕜' (l.map g) := by
  simp only [mapSemilinear, segments_ofSegments, ofSegments_map_normalize_semilinear g hσ]

@[simp]
theorem mapSemilinear_one (g : V →ₛₗ[σ] W) (hσ : Monotone σ) :
    (1 : PLPath 𝕜 V).mapSemilinear g hσ = 1 := by simp [mapSemilinear]

@[simp]
theorem mapSemilinear_straight (v : V) (g : V →ₛₗ[σ] W) (hσ : Monotone σ) :
    (straight 𝕜 v).mapSemilinear g hσ = straight 𝕜' (g v) := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [mapSemilinear_def, segments_straight_of_ne_zero hv, List.map_singleton, straight_def]

/-- Semilinear images along a monotone ring homomorphism preserve concatenation. -/
@[simp]
theorem mapSemilinear_mul (p q : PLPath 𝕜 V) (g : V →ₛₗ[σ] W) (hσ : Monotone σ) :
    (p * q).mapSemilinear g hσ = p.mapSemilinear g hσ * q.mapSemilinear g hσ := by
  simp [mapSemilinear, ofSegments_map_normalize_semilinear g hσ, List.map_append]

/-- The endpoint of a semilinear image of a path is the image of its endpoint under the
semilinear map. -/
@[simp]
theorem endpoint_mapSemilinear (p : PLPath 𝕜 V) (g : V →ₛₗ[σ] W) (hσ : Monotone σ) :
    (p.mapSemilinear g hσ).endpoint = g p.endpoint := by
  simp [mapSemilinear, endpoint_def, map_list_sum]

/-- Taking a semilinear image commutes with path reversal. -/
@[simp]
theorem mapSemilinear_reverse (p : PLPath 𝕜 V) (g : V →ₛₗ[σ] W) (hσ : Monotone σ) :
    p.reverse.mapSemilinear g hσ = (p.mapSemilinear g hσ).reverse := by
  simp [mapSemilinear, segments_reverse, List.map_reverse, List.map_map, reverse_ofSegments,
    Function.comp_def]

/-- Composition of semilinear images along monotone scalar homomorphisms. -/
@[simp]
theorem mapSemilinear_mapSemilinear {𝕜'' U : Type*} [Field 𝕜''] [PartialOrder 𝕜'']
    [IsStrictOrderedRing 𝕜''] [AddCommGroup U] [Module 𝕜'' U] {τ : 𝕜' →+* 𝕜''} {ρ : 𝕜 →+* 𝕜''}
    [RingHomCompTriple σ τ ρ] (p : PLPath 𝕜 V) (g : V →ₛₗ[σ] W) (hσ : Monotone σ)
    (h : W →ₛₗ[τ] U) (hτ : Monotone τ) :
    (p.mapSemilinear g hσ).mapSemilinear h hτ =
      p.mapSemilinear (h.comp g) fun _ _ hab ↦ by
        simpa only [← RingHomCompTriple.comp_apply (σ₁₂ := σ) (σ₂₃ := τ) (σ₁₃ := ρ)] using
          hτ (hσ hab) := by
  simp [mapSemilinear, ofSegments_map_normalize_semilinear h hτ, List.map_map]

end SemilinearImages

/-! ### Linear images -/

section Images

variable {W U : Type*} [AddCommGroup W] [Module 𝕜 W] [AddCommGroup U] [Module 𝕜 U]

/-- Taking a linear image preserves elementary path moves, including when segments collapse. -/
theorem Move.map {l m : List V} (h : Move 𝕜 l m) (g : V →ₗ[𝕜] W) :
    Move 𝕜 (l.map g) (m.map g) :=
  h.mapSemilinear g monotone_id

/-- Normalizing a presentation before taking its linear image does not change the path. -/
theorem ofSegments_map_normalize (g : V →ₗ[𝕜] W) (l : List V) :
    ofSegments 𝕜 ((normalize 𝕜 l).map g) = ofSegments 𝕜 (l.map g) :=
  ofSegments_map_normalize_semilinear g monotone_id l

/-- The linear image of a piecewise-linear path, with any collapsed segments removed. -/
noncomputable def map (p : PLPath 𝕜 V) (g : V →ₗ[𝕜] W) : PLPath 𝕜 W :=
  p.mapSemilinear g monotone_id

theorem map_def (p : PLPath 𝕜 V) (g : V →ₗ[𝕜] W) : p.map g = ofSegments 𝕜 (p.segments.map g) :=
  (rfl)

/-- For a `𝕜`-linear map, `mapSemilinear` coincides with `PLPath.map`. -/
@[simp]
theorem mapSemilinear_eq_map (p : PLPath 𝕜 V) (g : V →ₗ[𝕜] W)
    (hσ : Monotone (RingHom.id 𝕜) := monotone_id) :
    p.mapSemilinear g hσ = p.map g := (rfl)

/-- A linear image can be computed on any segment presentation. -/
@[simp]
theorem map_ofSegments (l : List V) (g : V →ₗ[𝕜] W) :
    (ofSegments 𝕜 l).map g = ofSegments 𝕜 (l.map g) :=
  mapSemilinear_ofSegments l g monotone_id

@[simp]
theorem map_id (p : PLPath 𝕜 V) : p.map (LinearMap.id : V →ₗ[𝕜] V) = p := by
  simp [map_def]

/-- Linear images respect composition. -/
@[simp]
theorem map_map (p : PLPath 𝕜 V) (g : V →ₗ[𝕜] W) (h : W →ₗ[𝕜] U) :
    (p.map g).map h = p.map (h.comp g) :=
  mapSemilinear_mapSemilinear p g monotone_id h monotone_id

@[simp]
theorem map_one (g : V →ₗ[𝕜] W) : (1 : PLPath 𝕜 V).map g = 1 :=
  mapSemilinear_one g monotone_id

/-- Linear images preserve concatenation. -/
@[simp]
theorem map_mul (p q : PLPath 𝕜 V) (g : V →ₗ[𝕜] W) :
    (p * q).map g = p.map g * q.map g :=
  mapSemilinear_mul p q g monotone_id

@[simp]
theorem map_straight (v : V) (g : V →ₗ[𝕜] W) :
    (straight 𝕜 v).map g = straight 𝕜 (g v) :=
  mapSemilinear_straight v g monotone_id

@[simp]
theorem endpoint_map (p : PLPath 𝕜 V) (g : V →ₗ[𝕜] W) :
    (p.map g).endpoint = g p.endpoint :=
  endpoint_mapSemilinear p g monotone_id

/-- Linear images commute with reversal. -/
@[simp]
theorem map_reverse (p : PLPath 𝕜 V) (g : V →ₗ[𝕜] W) :
    p.reverse.map g = (p.map g).reverse :=
  mapSemilinear_reverse p g monotone_id

/-- Mapping by the zero linear map collapses every piecewise-linear path to the constant path
`1`. -/
@[simp]
theorem map_zero_linearMap (p : PLPath 𝕜 V) : p.map (0 : V →ₗ[𝕜] W) = 1 := by
  obtain ⟨l, rfl⟩ := ofSegments_surjective p
  apply PLPath.ext
  simp [segments_ofSegments, normalize_eq_nil_iff]

/-- An injective linear map commutes with the single normalization step `consMerge`, since it
preserves and reflects both zero segments and collinear rays. -/
theorem consMerge_map_of_injective {g : V →ₗ[𝕜] W} (hg : Function.Injective g)
    (v : V) (l : List V) :
    consMerge 𝕜 (g v) (l.map g) = (consMerge 𝕜 v l).map g := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hgv : g v ≠ 0 := by simpa [map_zero] using hg.ne hv
  cases l with
  | nil => simp [consMerge_nil_of_ne_zero hv, consMerge_nil_of_ne_zero hgv]
  | cons w l =>
    by_cases hvw : SameRay 𝕜 v w
    · rw [List.map_cons, consMerge_cons_of_sameRay (hg.sameRay_map_iff.mpr hvw),
        consMerge_cons_of_sameRay hvw, List.map_cons, map_add]
    · rw [List.map_cons, consMerge_cons_of_not_sameRay (mt hg.sameRay_map_iff.mp hvw),
        consMerge_cons_of_not_sameRay hvw, List.map_cons, List.map_cons]

/-- Segment normalization commutes with any injective linear map. -/
theorem normalize_map_of_injective {g : V →ₗ[𝕜] W} (hg : Function.Injective g) (l : List V) :
    normalize 𝕜 (l.map g) = (normalize 𝕜 l).map g := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, normalize_cons, normalize_cons, ih, consMerge_map_of_injective hg]

/-- An injective linear map preserves the reduced segment list of a path without further merging or
erasure. -/
theorem segments_map_of_injective {g : V →ₗ[𝕜] W} (hg : Function.Injective g) (p : PLPath 𝕜 V) :
    (p.map g).segments = p.segments.map g := by
  rw [map_def, segments_ofSegments, normalize_map_of_injective hg, p.isReduced.normalize_eq]

/-- An injective linear map acts injectively on piecewise-linear paths. -/
theorem map_injective {g : V →ₗ[𝕜] W} (hg : Function.Injective g) :
    Function.Injective (fun p : PLPath 𝕜 V ↦ p.map g) := by
  intro p q (h : p.map g = q.map g)
  apply PLPath.ext
  apply List.map_injective_iff.mpr hg
  rw [← segments_map_of_injective hg, ← segments_map_of_injective hg, h]

/-- Nonzero scalar dilation acts injectively on piecewise-linear paths. -/
theorem map_smul_id_injective {a : 𝕜} (ha : a ≠ 0) :
    Function.Injective (fun p : PLPath 𝕜 V ↦ p.map (a • LinearMap.id)) :=
  map_injective fun _ _ h ↦ smul_right_injective V ha h

end Images

end PLPath

end TauCeti
