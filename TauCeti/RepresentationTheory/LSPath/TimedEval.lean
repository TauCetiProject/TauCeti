/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LSPath.CappedReflection
public import TauCeti.RepresentationTheory.LSPath.Reparametrization
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.Group.MinMax

/-!
# The root operators as operators on functions

A `TauCeti.PLPath` is a path up to reparametrization, so it has no value at a time. A path in
`𝕜 × V` all of whose segments have positive first coordinate is the graph of a parametrized path in
`V`, with the first coordinate as the time. We call such a path *forward*
(`TauCeti.PLPath.IsForward`), and write `TauCeti.PLPath.evalAt p t` for its value in `V` at time
`t`.

Let `F` be a linear form on `V` and let `x` be a vector of `V`. Littelmann's lowering operator for
the form `(t, v) ↦ F v` and the vector `(0, x)` keeps the time coordinate. On a forward path `π` it
is given by the formula `f π (t) = π (t) - min 1 (S (t) - m) • x`, where `S (t)` is the minimum of
the height `F ∘ π` on the times from `t` on and `m` is its minimum on all times
(`TauCeti.PLPath.evalAt_of_lower_eq_some`). It follows that lowering is continuous: if two forward
paths of the same duration are uniformly close, then so are their images
(`TauCeti.PLPath.abs_evalAt_sub_le_of_lower_eq_some`).

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995), §1.
-/

public section

namespace TauCeti.PLPath

open Module

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V]

/-! ### Values of forward paths -/

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Module 𝕜 V] in
private theorem snd_sum (l : List (𝕜 × V)) : l.sum.2 = (l.map Prod.snd).sum :=
  map_list_sum (AddMonoidHom.snd 𝕜 V) l

/-- A path in `𝕜 × V` is *forward* if every segment has positive first coordinate. It is then the
graph of a parametrized path in `V`. -/
def IsForward (p : PLPath 𝕜 (𝕜 × V)) : Prop :=
  IsTimed p.segments

/-- The value at time `t` of a path in `𝕜 × V`, read as the graph of a parametrized path in `V`. -/
def evalAt (p : PLPath 𝕜 (𝕜 × V)) (t : 𝕜) : V :=
  evalTimed p.segments t

theorem isForward_iff {p : PLPath 𝕜 (𝕜 × V)} : p.IsForward ↔ ∀ x ∈ p.segments, 0 < x.1 :=
  isTimed_iff

private theorem isTimed_consMerge {v : 𝕜 × V} {l : List (𝕜 × V)} (hv : 0 < v.1 ∨ v = 0)
    (hl : IsTimed l) : IsTimed (consMerge 𝕜 v l) := by
  rcases hv with hv | rfl
  · have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    cases l with
    | nil => simp [consMerge_nil_of_ne_zero hv0, hv]
    | cons w l =>
      obtain ⟨hw, hl⟩ := isTimed_cons.1 hl
      by_cases h : SameRay 𝕜 v w
      · rw [consMerge_cons_of_sameRay h]
        exact isTimed_cons.2 ⟨add_pos hv hw, hl⟩
      · rw [consMerge_cons_of_not_sameRay h]
        exact isTimed_cons.2 ⟨hv, isTimed_cons.2 ⟨hw, hl⟩⟩
  · rwa [consMerge_zero]

omit [IsStrictOrderedRing 𝕜] in
/-- A segment of nonpositive duration contributes nothing. -/
private theorem evalTimed_cons_of_duration_nonpos {v : 𝕜 × V} (hv : v.1 ≤ 0) (l : List (𝕜 × V))
    (t : 𝕜) : evalTimed (v :: l) t = evalTimed l (t - v.1) := by
  obtain ⟨d, v⟩ := v
  rw [evalTimed_cons, max_eq_left ((min_le_right _ _).trans hv), zero_div, zero_smul, zero_add]

private theorem evalTimed_consMerge (v : 𝕜 × V) (l : List (𝕜 × V)) (t : 𝕜) :
    evalTimed (consMerge 𝕜 v l) t = evalTimed (v :: l) t := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [consMerge_zero]
    simp [← Prod.mk_zero_zero]
  cases l with
  | nil => rw [consMerge_nil_of_ne_zero hv0]
  | cons w l =>
    by_cases h : SameRay 𝕜 v w
    · rw [consMerge_cons_of_sameRay h]
      obtain ⟨a, b, ha0, hb0, -, ha, hb⟩ := h.exists_eq_smul_add
      have ha1 : v.1 = a * (v.1 + w.1) := congrArg Prod.fst ha
      have hb1 : w.1 = b * (v.1 + w.1) := congrArg Prod.fst hb
      rcases lt_or_ge 0 (v.1 + w.1) with hs | hs
      · have ha2 : v.2 = a • (v.2 + w.2) := congrArg Prod.snd ha
        have hb2 : w.2 = b • (v.2 + w.2) := congrArg Prod.snd hb
        exact evalTimed_cons_eq_evalTimed_cons_cons (ha1 ▸ mul_nonneg ha0 hs.le)
          (hb1 ▸ mul_nonneg hb0 hs.le) rfl
          (by rwa [eq_div_of_mul_eq hs.ne' ha1.symm] at ha2)
          (by rwa [eq_div_of_mul_eq hs.ne' hb1.symm] at hb2) l t
      · have hv : v.1 ≤ 0 := by rw [ha1]; exact mul_nonpos_of_nonneg_of_nonpos ha0 hs
        have hw : w.1 ≤ 0 := by rw [hb1]; exact mul_nonpos_of_nonneg_of_nonpos hb0 hs
        rw [evalTimed_cons_of_duration_nonpos hs, evalTimed_cons_of_duration_nonpos hv,
          evalTimed_cons_of_duration_nonpos hw, Prod.fst_add, sub_sub]
    · rw [consMerge_cons_of_not_sameRay h]

/-- A list of segments that have positive duration or vanish presents a forward path. -/
theorem isForward_ofSegments {l : List (𝕜 × V)} (hl : ∀ x ∈ l, 0 < x.1 ∨ x = 0) :
    (ofSegments 𝕜 l).IsForward := by
  rw [IsForward, segments_ofSegments]
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.forall_mem_cons.1 hl
    rw [normalize_cons]
    exact isTimed_consMerge hv (ih hl)

/-- The values of a path in `𝕜 × V` may be computed on any presentation. -/
theorem evalAt_ofSegments (l : List (𝕜 × V)) (t : 𝕜) :
    (ofSegments 𝕜 l).evalAt t = evalTimed l t := by
  rw [evalAt, segments_ofSegments]
  induction l generalizing t with
  | nil => simp
  | cons v l ih => rw [normalize_cons, evalTimed_consMerge, evalTimed_cons, evalTimed_cons, ih]

@[simp]
theorem isForward_one : (1 : PLPath 𝕜 (𝕜 × V)).IsForward := by
  simp [IsForward]

@[simp]
theorem evalAt_one (t : 𝕜) : (1 : PLPath 𝕜 (𝕜 × V)).evalAt t = 0 := by
  simp [evalAt]

theorem isForward_straight {d : 𝕜} (hd : 0 < d) (v : V) : (straight 𝕜 (d, v)).IsForward := by
  rw [straight_def]
  exact isForward_ofSegments (by simp [hd])

theorem evalAt_straight (d : 𝕜) (v : V) (t : 𝕜) :
    (straight 𝕜 (d, v)).evalAt t = (max 0 (min t d) / d) • v := by
  rw [straight_def, evalAt_ofSegments]
  simp

variable {p q p₁ p₂ q₁ q₂ : PLPath 𝕜 (𝕜 × V)} {t : 𝕜}

theorem IsForward.mul (hp : p.IsForward) (hq : q.IsForward) : (p * q).IsForward := by
  rw [← ofSegments_segments p, ← ofSegments_segments q, ← ofSegments_append]
  exact isForward_ofSegments fun x hx =>
    Or.inl ((List.mem_append.1 hx).elim (isForward_iff.1 hp x) (isForward_iff.1 hq x))

theorem IsForward.pow (hp : p.IsForward) (n : ℕ) : (p ^ n).IsForward := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- A concatenation runs through the first path and then, from its final time on, through the
second. -/
theorem evalAt_mul (p q : PLPath 𝕜 (𝕜 × V)) (t : 𝕜) :
    (p * q).evalAt t = p.evalAt t + q.evalAt (t - p.endpoint.1) := by
  conv_lhs => rw [← ofSegments_segments p, ← ofSegments_segments q, ← ofSegments_append]
  rw [evalAt_ofSegments, evalTimed_append, duration_eq_fst_sum, ← endpoint_def]
  rfl

theorem IsForward.endpoint_fst_nonneg (hp : p.IsForward) : 0 ≤ p.endpoint.1 := by
  rw [endpoint_def, ← duration_eq_fst_sum]
  exact duration_nonneg hp.nonneg

theorem IsForward.evalAt_of_nonpos (hp : p.IsForward) (ht : t ≤ 0) : p.evalAt t = 0 :=
  evalTimed_of_nonpos hp.nonneg ht

theorem IsForward.evalAt_of_le (hp : p.IsForward) (ht : p.endpoint.1 ≤ t) :
    p.evalAt t = p.endpoint.2 := by
  rw [endpoint_def, ← duration_eq_fst_sum] at ht
  rw [evalAt, evalTimed_of_duration_le hp ht, endpoint_def, snd_sum]

/-- A forward path is constant before time `0` and after its final time. -/
theorem IsForward.evalAt_clamp (hp : p.IsForward) (t : 𝕜) :
    p.evalAt (max 0 (min t p.endpoint.1)) = p.evalAt t := by
  have h0 := hp.endpoint_fst_nonneg
  rcases le_total t 0 with h | h
  · rw [max_eq_left ((min_le_left _ _).trans h), hp.evalAt_of_nonpos le_rfl, hp.evalAt_of_nonpos h]
  · rcases le_total t p.endpoint.1 with h' | h'
    · rw [min_eq_left h', max_eq_right h]
    · rw [min_eq_right h', max_eq_right h0, hp.evalAt_of_le le_rfl, hp.evalAt_of_le h']

private theorem exists_cut {l : List (𝕜 × V)} (hl : IsTimed l) (h0 : 0 ≤ t) (ht : t ≤ l.sum.1) :
    ∃ l₁ l₂ : List (𝕜 × V), IsTimed l₁ ∧ IsTimed l₂ ∧
      ofSegments 𝕜 (l₁ ++ l₂) = ofSegments 𝕜 l ∧ l₁.sum = (t, evalTimed l t) := by
  induction l generalizing t with
  | nil =>
    obtain rfl : t = 0 := le_antisymm (by simpa using ht) h0
    exact ⟨[], [], by simp, by simp, by simp, by simp; rfl⟩
  | cons x l ih =>
    obtain ⟨d, v⟩ := x
    obtain ⟨hd, hl⟩ := isTimed_cons.1 hl
    dsimp only at hd
    rcases le_or_gt d t with h | h
    · obtain ⟨l₁, l₂, h₁, h₂, h₃, h₄⟩ := ih hl (sub_nonneg.2 h)
        (by simp only [List.sum_cons, Prod.fst_add] at ht; linarith)
      refine ⟨(d, v) :: l₁, l₂, isTimed_cons.2 ⟨hd, h₁⟩, h₂, ?_, ?_⟩
      · rw [List.cons_append, ofSegments_cons, ofSegments_cons, h₃]
      · rw [List.sum_cons, h₄, evalTimed_cons_of_le hd h]
        simp
    · rcases h0.eq_or_lt with rfl | h0
      · exact ⟨[], (d, v) :: l, isTimed_nil, isTimed_cons.2 ⟨hd, hl⟩, by simp, by
          rw [evalTimed_zero (IsTimed.nonneg (isTimed_cons.2 ⟨hd, hl⟩)), List.sum_nil]
          rfl⟩
      · refine ⟨[(t, (t / d) • v)], (d - t, ((d - t) / d) • v) :: l, by simpa using h0,
          isTimed_cons.2 ⟨sub_pos.2 h, hl⟩, ?_, ?_⟩
        · have h₁ : (t, (t / d) • v) = (t / d) • (d, v) := by
            simp [Prod.smul_mk, div_mul_cancel₀ _ hd.ne']
          have h₂ : (d - t, ((d - t) / d) • v) = ((d - t) / d) • (d, v) := by
            simp [Prod.smul_mk, div_mul_cancel₀ _ hd.ne']
          rw [List.singleton_append, h₁, h₂,
            ofSegments_smul_cons_smul_cons (div_nonneg h0.le hd.le)
              (div_nonneg (sub_nonneg.2 h.le) hd.le), ← add_div, add_sub_cancel, div_self hd.ne',
            one_smul]
        · rw [evalTimed_cons, evalTimed_of_nonpos hl.nonneg (sub_nonpos.2 h.le), min_eq_left h.le,
            max_eq_right h0.le]
          simp

/-- A forward path may be cut at any time. -/
theorem IsForward.exists_mul_eq (hp : p.IsForward) (h0 : 0 ≤ t) (ht : t ≤ p.endpoint.1) :
    ∃ p₁ p₂ : PLPath 𝕜 (𝕜 × V), p₁.IsForward ∧ p₂.IsForward ∧ p₁ * p₂ = p ∧
      p₁.endpoint = (t, p.evalAt t) := by
  obtain ⟨l₁, l₂, h₁, h₂, h₃, h₄⟩ := exists_cut hp h0 (by rwa [endpoint_def] at ht)
  exact ⟨ofSegments 𝕜 l₁, ofSegments 𝕜 l₂,
    isForward_ofSegments fun x hx => Or.inl (isTimed_iff.1 h₁ x hx),
    isForward_ofSegments fun x hx => Or.inl (isTimed_iff.1 h₂ x hx),
    by rw [← ofSegments_append, h₃, ofSegments_segments], by rw [endpoint_ofSegments, h₄, evalAt]⟩

/-- Forward paths with the same values project to the same path in `V`. -/
theorem IsForward.map_snd_eq (hp : p.IsForward) (hq : q.IsForward)
    (h : ∀ t, p.evalAt t = q.evalAt t) :
    p.map (LinearMap.snd 𝕜 𝕜 V) = q.map (LinearMap.snd 𝕜 𝕜 V) := by
  rw [map_def, map_def]
  exact ofSegments_map_snd_eq_of_evalTimed_eq hp hq h

private theorem evalTimed_map_fst {l : List (𝕜 × V)} (hl : IsTimed l) (t : 𝕜) :
    evalTimed (l.map fun x => (x.1, x)) t = (max 0 (min t (duration l)), evalTimed l t) := by
  induction l generalizing t with
  | nil => simp; rfl
  | cons x l ih =>
    obtain ⟨d, v⟩ := x
    obtain ⟨hd, hl⟩ := isTimed_cons.1 hl
    dsimp only at hd
    rw [List.map_cons, evalTimed_cons, ih hl, evalTimed_cons, duration_cons, Prod.smul_mk,
      Prod.mk_add_mk, smul_eq_mul, div_mul_cancel₀ _ hd.ne',
      max_zero_min_add hd.le (duration_nonneg hl.nonneg)]

/-- A forward path is determined by its values and its final time. -/
theorem IsForward.ext (hp : p.IsForward) (hq : q.IsForward) (he : p.endpoint.1 = q.endpoint.1)
    (h : ∀ t, p.evalAt t = q.evalAt t) : p = q := by
  have key {p : PLPath 𝕜 (𝕜 × V)} (hp : p.IsForward) :
      IsTimed (p.segments.map fun x => (x.1, x)) := isTimed_iff.2 (by
    simpa only [List.forall_mem_map] using isForward_iff.1 hp)
  rw [endpoint_def, endpoint_def, ← duration_eq_fst_sum, ← duration_eq_fst_sum] at he
  have := ofSegments_map_snd_eq_of_evalTimed_eq (key hp) (key hq) fun t => by
    rw [evalTimed_map_fst hp, evalTimed_map_fst hq, he]
    exact congrArg (Prod.mk _) (h t)
  simpa [List.map_map, Function.comp_def] using this

/-- If two pairs of forward paths with the same endpoints have values within `δ` of each other under
a linear form, then so do their concatenations. -/
theorem abs_evalAt_mul_sub_le (hp₁ : p₁.IsForward) (hp₂ : p₂.IsForward) (hq₁ : q₁.IsForward)
    (hq₂ : q₂.IsForward) (he : p₁.endpoint = q₁.endpoint) {l : Dual 𝕜 V} {δ : 𝕜}
    (h₁ : ∀ t, |l (p₁.evalAt t) - l (q₁.evalAt t)| ≤ δ)
    (h₂ : ∀ t, |l (p₂.evalAt t) - l (q₂.evalAt t)| ≤ δ) (t : 𝕜) :
    |l ((p₁ * p₂).evalAt t) - l ((q₁ * q₂).evalAt t)| ≤ δ := by
  rw [evalAt_mul, evalAt_mul, ← he]
  rcases le_total t p₁.endpoint.1 with ht | ht
  · rw [hp₂.evalAt_of_nonpos (sub_nonpos.2 ht), hq₂.evalAt_of_nonpos (sub_nonpos.2 ht), add_zero,
      add_zero]
    exact h₁ t
  · rw [hp₁.evalAt_of_le ht, hq₁.evalAt_of_le (he ▸ ht), ← he, map_add, map_add,
      add_sub_add_left_eq_sub]
    exact h₂ _

/-! ### Heights -/

variable (F : Dual 𝕜 V)

/-- The minimal height of a forward path is a lower bound for the height at every time. -/
theorem IsForward.minHeight_le (hp : p.IsForward) (t : 𝕜) :
    p.minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ≤ F (p.evalAt t) := by
  have h0 := hp.endpoint_fst_nonneg
  rw [← hp.evalAt_clamp t]
  obtain ⟨p₁, p₂, -, -, h, he⟩ := hp.exists_mul_eq (t := max 0 (min t p.endpoint.1))
    (le_max_left _ _) (max_le h0 (min_le_right _ _))
  have := minHeight_le_apply_endpoint (f := F ∘ₗ LinearMap.snd 𝕜 𝕜 V) p₁
  rw [he] at this
  conv_lhs => rw [← h, minHeight_mul]
  exact (min_le_left _ _).trans this

/-- The minimal height of a forward path is attained at some time. -/
theorem IsForward.exists_minHeight_eq (hp : p.IsForward) :
    ∃ t, 0 ≤ t ∧ p.minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) = F (p.evalAt t) := by
  obtain ⟨n, hn⟩ := exists_listMinHeight_eq (f := F ∘ₗ LinearMap.snd 𝕜 𝕜 V) p.segments
  have h₁ : IsTimed (p.segments.take n) :=
    isTimed_iff.2 fun x hx => isForward_iff.1 hp x (List.mem_of_mem_take hx)
  have h₂ : IsTimed (p.segments.drop n) :=
    isTimed_iff.2 fun x hx => isForward_iff.1 hp x (List.mem_of_mem_drop hx)
  refine ⟨duration (p.segments.take n), duration_nonneg h₁.nonneg, ?_⟩
  have h : p.evalAt (duration (p.segments.take n)) =
      evalTimed (p.segments.take n ++ p.segments.drop n) (duration (p.segments.take n)) := by
    rw [List.take_append_drop, evalAt]
  rw [minHeight_def, hn, h, evalTimed_append, sub_self, evalTimed_zero h₂.nonneg, add_zero,
    evalTimed_of_duration_le h₁ le_rfl, LinearMap.comp_apply, LinearMap.snd_apply,
    snd_sum]

variable {F} {δ : 𝕜}

/-- Forward paths with uniformly close heights have close minimal heights. -/
theorem IsForward.abs_minHeight_sub_le (hp : p.IsForward) (hq : q.IsForward)
    (h : ∀ t, |F (p.evalAt t) - F (q.evalAt t)| ≤ δ) :
    |p.minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) - q.minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V)| ≤ δ := by
  obtain ⟨s, -, hs⟩ := hp.exists_minHeight_eq F
  obtain ⟨t, -, ht⟩ := hq.exists_minHeight_eq F
  have h₁ := abs_le.1 (h s)
  have h₂ := abs_le.1 (h t)
  have h₃ := hp.minHeight_le F t
  have h₄ := hq.minHeight_le F s
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If two forward paths with uniformly close heights are cut at the same time, then the minimal
heights after the cut are close. -/
private theorem abs_tail_sub_le (hp₁ : p₁.IsForward) (hp₂ : p₂.IsForward) (hq₁ : q₁.IsForward)
    (hq₂ : q₂.IsForward) (he : p₁.endpoint.1 = q₁.endpoint.1)
    (h : ∀ t, |F ((p₁ * p₂).evalAt t) - F ((q₁ * q₂).evalAt t)| ≤ δ) :
    |(F p₁.endpoint.2 + p₂.minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V)) -
      (F q₁.endpoint.2 + q₂.minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V))| ≤ δ := by
  have key {a b : PLPath 𝕜 (𝕜 × V)} (ha : a.IsForward) {s : 𝕜} (hs : 0 ≤ s) :
      F ((a * b).evalAt (a.endpoint.1 + s)) = F a.endpoint.2 + F (b.evalAt s) := by
    rw [evalAt_mul, ha.evalAt_of_le (by linarith), add_sub_cancel_left, map_add]
  obtain ⟨s, hs0, hs⟩ := hp₂.exists_minHeight_eq F
  obtain ⟨t, ht0, ht⟩ := hq₂.exists_minHeight_eq F
  have h₁ := h (p₁.endpoint.1 + s)
  have h₂ := h (p₁.endpoint.1 + t)
  rw [key hp₁ hs0, he, key hq₁ hs0] at h₁
  rw [key hp₁ ht0, he, key hq₁ ht0] at h₂
  have h₁ := abs_le.1 h₁
  have h₂ := abs_le.1 h₂
  have h₃ := hp₂.minHeight_le F t
  have h₄ := hq₂.minHeight_le F s
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Lowering -/

variable {x : V}

theorem IsForward.cappedReflection (hp : p.IsForward) (c : 𝕜) :
    (cappedReflection (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ((0 : 𝕜), x) c p).IsForward := by
  rw [← ofSegments_segments p, cappedReflection_ofSegments]
  refine isForward_ofSegments fun w hw => or_iff_not_imp_right.2 fun hw0 => ?_
  refine mem_of_mem_reflectRecords (T := {w : 𝕜 × V | 0 < w.1}) (fun a ha v hv => ?_)
    (fun v hv => ?_) (isForward_iff.1 hp) hw hw0
  · exact mul_pos ha hv
  · simpa [preReflection_apply] using hv

/-- Lowering keeps forward paths forward. -/
theorem IsForward.of_lower_eq_some (hp : p.IsForward)
    (h : lower (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ((0 : 𝕜), x) p = some q) : q.IsForward := by
  rw [lower_eq_ite_cappedReflection] at h
  split_ifs at h
  exact Option.some_injective _ h ▸ hp.cappedReflection _

/-- Lowering keeps the final time. -/
theorem endpoint_fst_of_lower_eq_some
    (h : lower (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ((0 : 𝕜), x) p = some q) :
    q.endpoint.1 = p.endpoint.1 := by
  simp [endpoint_of_lower_eq_some h]

/-- **The lowering operator as an operator on functions**:
`f π (t) = π (t) - min 1 (S (t) - m) • x`. Here `p₁ * p₂` is the path `π`, cut at the time `t`,
`S (t)` is the minimal height from the time `t` on, and `m` is the minimal height of `π`. -/
theorem evalAt_of_lower_eq_some (hp₁ : p₁.IsForward) (hp₂ : p₂.IsForward)
    (h : lower (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ((0 : 𝕜), x) (p₁ * p₂) = some q) :
    q.evalAt p₁.endpoint.1 = p₁.endpoint.2 -
      min 1 (F p₁.endpoint.2 + p₂.minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) -
        (p₁ * p₂).minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V)) • x := by
  rw [lower_eq_ite_cappedReflection] at h
  split_ifs at h
  rw [← Option.some_injective _ h, cappedReflection_mul,
    evalAt_mul]
  have he (c : 𝕜) :
      (PLPath.cappedReflection (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ((0 : 𝕜), x) c p₁).endpoint.1 =
        p₁.endpoint.1 := by simp
  rw [he, sub_self, (hp₂.cappedReflection _).evalAt_of_nonpos le_rfl, add_zero,
    (hp₁.cappedReflection _).evalAt_of_le (he _).le, endpoint_cappedReflection, minHeight_mul]
  have h₁ := minHeight_le_apply_endpoint (f := F ∘ₗ LinearMap.snd 𝕜 𝕜 V) p₁
  have h₂ := minHeight_nonpos (f := F ∘ₗ LinearMap.snd 𝕜 𝕜 V) p₂
  simp only [LinearMap.comp_apply, LinearMap.snd_apply, Prod.snd_sub, Prod.smul_snd] at h₁ ⊢
  congr 2
  generalize p₁.minHeight _ = a at *
  generalize p₂.minHeight _ = b at *
  generalize F p₁.endpoint.2 = c at *
  simp only [min_def]
  split_ifs <;> linarith

/-- **Lowering is continuous.** Let `p` and `q` be forward paths with the same final time to which
the lowering operator applies. If their heights differ by at most `δ` and their values under a
linear form `l` by at most `ε`, then the values under `l` of their images differ by at most
`ε + 2 * δ * |l x|`. -/
theorem abs_evalAt_sub_le_of_lower_eq_some (hp : p.IsForward) (hq : q.IsForward)
    (he : p.endpoint.1 = q.endpoint.1) {p' q' : PLPath 𝕜 (𝕜 × V)}
    (hp' : lower (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ((0 : 𝕜), x) p = some p')
    (hq' : lower (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ((0 : 𝕜), x) q = some q')
    (h : ∀ t, |F (p.evalAt t) - F (q.evalAt t)| ≤ δ) {l : Dual 𝕜 V} {ε : 𝕜}
    (hl : ∀ t, |l (p.evalAt t) - l (q.evalAt t)| ≤ ε) (t : 𝕜) :
    |l (p'.evalAt t) - l (q'.evalAt t)| ≤ ε + 2 * δ * |l x| := by
  have h0 := hp.endpoint_fst_nonneg
  rw [← (hp.of_lower_eq_some hp').evalAt_clamp, ← (hq.of_lower_eq_some hq').evalAt_clamp,
    endpoint_fst_of_lower_eq_some hp', endpoint_fst_of_lower_eq_some hq', ← he]
  set s := max 0 (min t p.endpoint.1)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs : s ≤ p.endpoint.1 := max_le h0 (min_le_right _ _)
  obtain ⟨p₁, p₂, hp₁, hp₂, rfl, hpe⟩ := hp.exists_mul_eq hs0 hs
  obtain ⟨q₁, q₂, hq₁, hq₂, rfl, hqe⟩ := hq.exists_mul_eq hs0 (he ▸ hs)
  have h₁ := evalAt_of_lower_eq_some hp₁ hp₂ hp'
  have h₂ := evalAt_of_lower_eq_some hq₁ hq₂ hq'
  have hS := abs_tail_sub_le hp₁ hp₂ hq₁ hq₂ (by rw [hpe, hqe]) h
  have hm := hp.abs_minHeight_sub_le hq h
  rw [show p₁.endpoint.1 = s by rw [hpe]] at h₁
  rw [show q₁.endpoint.1 = s by rw [hqe]] at h₂
  have hls := hl s
  rw [show (p₁ * p₂).evalAt s = p₁.endpoint.2 by rw [hpe],
    show (q₁ * q₂).evalAt s = q₁.endpoint.2 by rw [hqe]] at hls
  rw [h₁, h₂]
  generalize F p₁.endpoint.2 + p₂.minHeight _ = S₁ at *
  generalize F q₁.endpoint.2 + q₂.minHeight _ = S₂ at *
  generalize (p₁ * p₂).minHeight _ = m₁ at *
  generalize (q₁ * q₂).minHeight _ = m₂ at *
  have hc : |min 1 (S₁ - m₁) - min 1 (S₂ - m₂)| ≤ 2 * δ := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simpa using (abs_nonneg _).trans hm
    · rw [abs_le] at hS hm ⊢
      constructor <;> linarith
  rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc |l p₁.endpoint.2 - min 1 (S₁ - m₁) * l x - (l q₁.endpoint.2 - min 1 (S₂ - m₂) * l x)|
      = |(l p₁.endpoint.2 - l q₁.endpoint.2) -
          (min 1 (S₁ - m₁) - min 1 (S₂ - m₂)) * l x| := by ring_nf
    _ ≤ |l p₁.endpoint.2 - l q₁.endpoint.2| +
          |(min 1 (S₁ - m₁) - min 1 (S₂ - m₂)) * l x| := abs_sub _ _
    _ ≤ ε + 2 * δ * |l x| := by
      rw [abs_mul]
      exact add_le_add hls (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

end TauCeti.PLPath
