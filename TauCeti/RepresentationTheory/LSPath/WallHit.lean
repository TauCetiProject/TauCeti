/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LSPath.Concatenation

/-!
# The first wall hit of a path

Fix a finite family of linear forms `F j` on `V`; in Littelmann's path model they are the simple
coroots `⟨-, α_j^∨⟩`. A path `π` starting at `0` *hits a wall* when one of its running heights
`t ↦ F j (π t)` reaches `-1`, that is when the shifted path `ρ + π` meets a wall of the dominant
chamber. `TauCeti.PLPath.wallHit F π` is the first point of `π` at which this happens, or `none` if
every height stays above `-1` (`TauCeti.PLPath.wallHit_eq_none_iff`). It is computed on segment
lists by `TauCeti.PLPath.listWallHit`, and does not depend on the presentation.

The point of the first wall hit is that the root operators along a wall through it do not change
the path before it. A path with first wall hit `p` is a concatenation `P * q` in which `P` ends
at `p` and all heights of `P` stay at least `-1`
(`TauCeti.PLPath.exists_mul_eq_of_wallHit_eq_some`).
If `F i p = -1`, Kashiwara's tensor rule for concatenations makes lowering along `αᵢ` act on `q`,
and also raising along `αᵢ` whenever the minimal height is at most `-2`. Hence such operators keep
the first wall hit (`TauCeti.PLPath.wallHit_eq_of_lower_eq_some`,
`TauCeti.PLPath.wallHit_eq_of_raise_eq_some`). This is the input of Littelmann's cancellation
argument for the character formula.

## Main definitions

* `TauCeti.PLPath.listWallHit`: the first point of a segment list, started at `s`, at which some
  height `F j` is at most `-1`.
* `TauCeti.PLPath.wallHit`: the first wall hit of a path.

## Main results

* `TauCeti.PLPath.wallHit_ofSegments`: the first wall hit may be computed on any presentation.
* `TauCeti.PLPath.wallHit_mul`: the first wall hit of a concatenation.
* `TauCeti.PLPath.wallHit_eq_none_iff`: a path hits no wall exactly when all its minimal heights
  exceed `-1`.
* `TauCeti.PLPath.exists_mul_eq_of_wallHit_eq_some`: splitting a path at its first wall hit.
* `TauCeti.PLPath.wallHit_eq_of_lower_eq_some`, `TauCeti.PLPath.wallHit_eq_of_raise_eq_some`: root
  operators along a wall through the first wall hit keep it.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  499--525, §§2 and 9.
-/

public section

namespace TauCeti.PLPath

open Module

variable {𝕜 V J : Type*} [Field 𝕜] [LinearOrder 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [Fintype J] (F : J → Dual 𝕜 V)

/-! ### First wall hits of segment lists -/

/-- The fraction of the segment from `s` to `s + v` after which some height `F j` first reaches
`-1`, assuming that all heights exceed `-1` at `s`. -/
noncomputable def wallHitFraction (s v : V) : 𝕜 :=
  Finset.univ.fold min 1 fun j ↦
    if F j (s + v) ≤ -1 then (F j s + 1) / (F j s - F j (s + v)) else 1

/-- The **first wall hit** of a segment list started at `s`: the first point at which some height
`F j` is at most `-1`, assuming that all heights exceed `-1` at `s`, or `none` if there is none. -/
noncomputable def listWallHit (s : V) : List V → Option V
  | [] => none
  | v :: l => if ∃ j, F j (s + v) ≤ -1 then some (s + wallHitFraction F s v • v)
      else listWallHit (s + v) l

variable {F} {s v w p : V} {l l₁ l₂ : List V} {j : J}

@[simp]
theorem listWallHit_nil : listWallHit F s [] = none := by
  rw [listWallHit]

theorem listWallHit_cons_of_exists (h : ∃ j, F j (s + v) ≤ -1) :
    listWallHit F s (v :: l) = some (s + wallHitFraction F s v • v) := by
  simp only [listWallHit, h, ↓reduceIte]

theorem listWallHit_cons_of_not_exists (h : ¬ ∃ j, F j (s + v) ≤ -1) :
    listWallHit F s (v :: l) = listWallHit F (s + v) l := by
  simp only [listWallHit, h, ↓reduceIte]

variable [IsStrictOrderedRing 𝕜]

omit [Fintype J] [IsStrictOrderedRing 𝕜] in
/-- The fraction after which the height `F j` reaches `-1` on a segment along which it crosses
`-1`, as it enters `TauCeti.PLPath.wallHitFraction`. -/
private theorem ite_eq_div (hj : F j (s + v) ≤ -1) :
    (if F j (s + v) ≤ -1 then (F j s + 1) / (F j s - F j (s + v)) else 1) =
      (F j s + 1) / -F j v := by
  have hd : F j s - F j (s + v) = -F j v := by simp
  simp only [hj, ↓reduceIte, hd]

omit [Fintype J] in
private theorem apply_lt_zero (hs : ∀ j, -1 < F j s) (hj : F j (s + v) ≤ -1) : F j v < 0 := by
  have := hs j
  simp only [map_add] at hj
  linarith

omit [IsStrictOrderedRing 𝕜] in
/-- The hit fraction is at most the fraction of each height crossing `-1`. -/
theorem wallHitFraction_le_div (hj : F j (s + v) ≤ -1) :
    wallHitFraction F s v ≤ (F j s + 1) / -F j v := by
  rw [← ite_eq_div hj]
  exact ((Finset.le_fold_min _).mp le_rfl).2 j (Finset.mem_univ j)

/-- The hit fraction is the fraction of some height crossing `-1`. -/
theorem exists_div_le_wallHitFraction (hs : ∀ j, -1 < F j s)
    (hv : ∃ j, F j (s + v) ≤ -1) :
    ∃ j, F j (s + v) ≤ -1 ∧ (F j s + 1) / -F j v ≤ wallHitFraction F s v := by
  obtain ⟨j₀, hj₀⟩ := hv
  have hg₀ : (F j₀ s + 1) / -F j₀ v ≤ 1 := by
    rw [div_le_one (by linarith [apply_lt_zero hs hj₀])]
    simp only [map_add] at hj₀
    linarith
  rcases (Finset.fold_min_le _).mp (le_refl (wallHitFraction F s v)) with h | ⟨j, -, hj⟩
  · exact ⟨j₀, hj₀, hg₀.trans h⟩
  · by_cases hjw : F j (s + v) ≤ -1
    · exact ⟨j, hjw, (ite_eq_div hjw).symm.trans_le hj⟩
    · simp only [hjw, ↓reduceIte] at hj
      exact ⟨j₀, hj₀, hg₀.trans hj⟩

/-- On a segment that crosses a wall, the hit fraction is the first point where some height
reaches `-1`: there every height is at least `-1`, and one is exactly `-1`. -/
theorem wallHitFraction_spec (hs : ∀ j, -1 < F j s) (hv : ∃ j, F j (s + v) ≤ -1) :
    0 < wallHitFraction F s v ∧ wallHitFraction F s v ≤ 1 ∧
      (∀ j, -1 ≤ F j (s + wallHitFraction F s v • v)) ∧
      ∃ j, F j (s + wallHitFraction F s v • v) = -1 := by
  set θ := wallHitFraction F s v
  have hval (j : J) : F j (s + θ • v) = F j s + θ * F j v := by simp
  have hθ1 : θ ≤ 1 := (Finset.fold_min_le 1).mpr (Or.inl le_rfl)
  have hθpos : 0 < θ := by
    refine (Finset.lt_fold_min 0).mpr ⟨one_pos, fun j _ ↦ ?_⟩
    by_cases hj : F j (s + v) ≤ -1
    · rw [ite_eq_div hj]
      exact div_pos (by linarith [hs j]) (by linarith [apply_lt_zero hs hj])
    · simp only [hj, ↓reduceIte, zero_lt_one]
  refine ⟨hθpos, hθ1, fun j ↦ ?_, ?_⟩
  · rw [hval]
    by_cases hj : F j (s + v) ≤ -1
    · have h₁ := wallHitFraction_le_div hj
      rw [le_div_iff₀ (by linarith [apply_lt_zero hs hj])] at h₁
      linarith
    · rw [not_le, map_add] at hj
      nlinarith [hs j]
  obtain ⟨j, hj, hgj⟩ := exists_div_le_wallHitFraction hs hv
  have hne : F j v ≠ 0 := (apply_lt_zero hs hj).ne
  refine ⟨j, ?_⟩
  have hθ : θ = (F j s + 1) / -F j v := le_antisymm (wallHitFraction_le_div hj) hgj
  rw [hval, hθ]
  field_simp
  ring

omit [Fintype J] in
/-- Two points on a ray from `s`, at which every height is at least `-1` and some height is `-1`,
coincide when every height exceeds `-1` at `s`. -/
private theorem smul_eq_smul_of_isWallHit (hs : ∀ j, -1 < F j s) {a a' : 𝕜} (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (h : ∀ j, -1 ≤ F j (s + a • v)) (h' : ∃ j, F j (s + a • v) = -1)
    (k : ∀ j, -1 ≤ F j (s + a' • v)) (k' : ∃ j, F j (s + a' • v) = -1) : a • v = a' • v := by
  have hval (a : 𝕜) (j : J) : F j (s + a • v) = F j s + a * F j v := by simp
  have key {a a' : 𝕜} (ha : 0 ≤ a) (h' : ∃ j, F j (s + a • v) = -1)
      (k : ∀ j, -1 ≤ F j (s + a' • v)) : a' ≤ a := by
    obtain ⟨j, hj⟩ := h'
    have hk := k j
    rw [hval] at hj hk
    have hsj := hs j
    by_contra hlt
    rw [not_le] at hlt
    have : F j v < 0 := by
      by_contra hF
      rw [not_lt] at hF
      nlinarith
    nlinarith
  rw [le_antisymm (key ha h' k) (key ha' k' h)]

omit [IsStrictOrderedRing 𝕜] in
theorem listWallHit_append :
    listWallHit F s (l₁ ++ l₂) = (listWallHit F s l₁).or (listWallHit F (s + l₁.sum) l₂) := by
  induction l₁ generalizing s with
  | nil => simp
  | cons v l ih =>
    by_cases h : ∃ j, F j (s + v) ≤ -1
    · rw [List.cons_append, listWallHit_cons_of_exists h, listWallHit_cons_of_exists h,
        Option.some_or]
    · rw [List.cons_append, listWallHit_cons_of_not_exists h, listWallHit_cons_of_not_exists h, ih,
        List.sum_cons, add_assoc]

omit [IsStrictOrderedRing 𝕜] in
/-- A segment list without wall hit keeps every height above `-1` at each of its vertices. -/
theorem listWallHit_eq_none_iff (hs : ∀ j, -1 < F j s) :
    listWallHit F s l = none ↔ ∀ n j, -1 < F j (s + (l.take n).sum) := by
  induction l generalizing s with
  | nil => simpa using hs
  | cons v l ih =>
    by_cases h : ∃ j, F j (s + v) ≤ -1
    · rw [listWallHit_cons_of_exists h]
      simp only [reduceCtorEq, false_iff, not_forall, not_lt]
      obtain ⟨j, hj⟩ := h
      exact ⟨1, j, by simpa using hj⟩
    · rw [listWallHit_cons_of_not_exists h]
      push Not at h
      rw [ih h]
      constructor
      · intro H n j
        cases n with
        | zero => simpa using hs j
        | succ n => simpa [add_assoc] using H n j
      · intro H n j
        simpa [add_assoc] using H (n + 1) j

/-- **Splitting a segment list at its first wall hit**: it presents the same path as a
concatenation of a list ending at the hit, along which every height stays at least `-1`, with
another list. -/
theorem exists_ofSegments_eq_of_listWallHit_eq_some (hs : ∀ j, -1 < F j s)
    (h : listWallHit F s l = some p) :
    ∃ l₁ l₂, ofSegments 𝕜 l = ofSegments 𝕜 (l₁ ++ l₂) ∧ s + l₁.sum = p ∧
      listWallHit F s l₁ = some p ∧ (∀ n j, -1 ≤ F j (s + (l₁.take n).sum)) ∧
      ∃ j, F j p = -1 := by
  induction l generalizing s with
  | nil => simp at h
  | cons v l ih =>
    by_cases hv : ∃ j, F j (s + v) ≤ -1
    · rw [listWallHit_cons_of_exists hv, Option.some_inj] at h
      subst h
      obtain ⟨hθ₀, hθ₁, hge, j, hj⟩ := wallHitFraction_spec hs hv
      set θ := wallHitFraction F s v
      have hv' : ∃ j, F j (s + θ • v) ≤ -1 := ⟨j, hj.le⟩
      obtain ⟨hθ'₀, -, hge', hj'⟩ := wallHitFraction_spec hs hv'
      refine ⟨[θ • v], (1 - θ) • v :: l, ?_, by simp, ?_, fun n j ↦ ?_, j, hj⟩
      · simpa using (ofSegments_append_cut_eq (a := []) (m := []) (r := l) (v := v)
          hθ₀.le hθ₁).symm
      · have heq := smul_eq_smul_of_isWallHit (v := θ • v) hs hθ'₀.le zero_le_one hge' hj'
          (by simpa using hge) ⟨j, by simpa using hj⟩
        rw [one_smul] at heq
        rw [listWallHit_cons_of_exists hv', heq]
      · cases n with
        | zero => simpa using (hs j).le
        | succ n => simpa using hge j
    · rw [listWallHit_cons_of_not_exists hv] at h
      push Not at hv
      obtain ⟨l₁, l₂, heq, hsum, hhit, hge, hj⟩ := ih hv h
      refine ⟨v :: l₁, l₂, ?_, ?_, ?_, fun n j ↦ ?_, hj⟩
      · rw [ofSegments_cons, heq, ← ofSegments_cons, List.cons_append]
      · rw [List.sum_cons, ← add_assoc, hsum]
      · rw [listWallHit_cons_of_not_exists (by push Not; exact hv), hhit]
      · cases n with
        | zero => simpa using (hs j).le
        | succ n => simpa [add_assoc] using hge n j

omit [IsStrictOrderedRing 𝕜] in
/-- A stationary segment does not change the first wall hit. -/
private theorem listWallHit_zero_cons (hs : ∀ j, -1 < F j s) :
    listWallHit F s (0 :: l) = listWallHit F s l := by
  rw [listWallHit_cons_of_not_exists (by push Not; simpa using hs), add_zero]

/-- Merging two segments on a common ray does not change the first wall hit. -/
private theorem listWallHit_cons_cons_of_sameRay (hs : ∀ j, -1 < F j s) (hvw : SameRay 𝕜 v w) :
    listWallHit F s (v :: w :: l) = listWallHit F s ((v + w) :: l) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [listWallHit_zero_cons hs, zero_add]
  rcases eq_or_ne w 0 with rfl | hw0
  · by_cases hA : ∃ j, F j (s + v) ≤ -1
    · rw [listWallHit_cons_of_exists hA, add_zero, listWallHit_cons_of_exists hA]
    · rw [listWallHit_cons_of_not_exists hA, add_zero, listWallHit_cons_of_not_exists hA]
      push Not at hA
      exact listWallHit_zero_cons hA
  obtain ⟨t, ht, rfl⟩ := hvw.exists_pos_left hv0 hw0
  have hsum : v + t • v = (1 + t) • v := by module
  by_cases hA : ∃ j, F j (s + v) ≤ -1
  · -- The wall is already hit on the first segment, hence on the merged one.
    have hB : ∃ j, F j (s + (v + t • v)) ≤ -1 := by
      obtain ⟨j, hj⟩ := hA
      refine ⟨j, ?_⟩
      have hsj := hs j
      simp only [map_add, map_smul, smul_eq_mul] at hj ⊢
      nlinarith
    rw [listWallHit_cons_of_exists hA, listWallHit_cons_of_exists hB]
    obtain ⟨hθ₀, -, hge, hj⟩ := wallHitFraction_spec hs hA
    obtain ⟨hθ'₀, -, hge', hj'⟩ := wallHitFraction_spec hs hB
    set θ' := wallHitFraction F s (v + t • v)
    rw [hsum, smul_smul] at hge' hj' ⊢
    rw [smul_eq_smul_of_isWallHit hs hθ₀.le (a' := θ' * (1 + t)) (by positivity) hge hj hge' hj']
  · rw [listWallHit_cons_of_not_exists hA]
    have hA' : ∀ j, -1 < F j (s + v) := by push Not at hA; exact hA
    by_cases hB : ∃ j, F j (s + v + t • v) ≤ -1
    · have hB' : ∃ j, F j (s + (v + t • v)) ≤ -1 := by simpa only [add_assoc] using hB
      rw [listWallHit_cons_of_exists hB, listWallHit_cons_of_exists hB']
      obtain ⟨hθ₀, -, hge, hj⟩ := wallHitFraction_spec hA' hB
      obtain ⟨hθ'₀, -, hge', hj'⟩ := wallHitFraction_spec hs hB'
      set θ := wallHitFraction F (s + v) (t • v)
      set θ' := wallHitFraction F s (v + t • v)
      have hpt : s + v + θ • t • v = s + (1 + θ * t) • v := by module
      rw [hpt] at hge hj ⊢
      rw [hsum, smul_smul] at hge' hj' ⊢
      rw [smul_eq_smul_of_isWallHit hs (a := 1 + θ * t) (a' := θ' * (1 + t)) (by positivity)
        (by positivity) hge hj hge' hj']
    · have hB' : ¬ ∃ j, F j (s + (v + t • v)) ≤ -1 := by simpa only [add_assoc] using hB
      rw [listWallHit_cons_of_not_exists hB, listWallHit_cons_of_not_exists hB', add_assoc]

omit [IsStrictOrderedRing 𝕜] in
/-- Segment lists with the same first wall hit from every start below all walls keep it after a
common prefix. -/
private theorem listWallHit_append_eq_append (hs : ∀ j, -1 < F j s) (pre : List V)
    (h : ∀ s', (∀ j, -1 < F j s') → listWallHit F s' l₁ = listWallHit F s' l₂) :
    listWallHit F s (pre ++ l₁) = listWallHit F s (pre ++ l₂) := by
  rw [listWallHit_append, listWallHit_append]
  cases hpre : listWallHit F s pre with
  | some p => rfl
  | none =>
    simp only [Option.none_or]
    exact h _ (by simpa using (listWallHit_eq_none_iff hs).mp hpre pre.length)

/-- An elementary move between segment lists does not change the first wall hit. -/
theorem listWallHit_eq_of_move (hs : ∀ j, -1 < F j s) (h : Move 𝕜 l₁ l₂) :
    listWallHit F s l₁ = listWallHit F s l₂ := by
  cases h with
  | merge pre post hvw =>
    exact listWallHit_append_eq_append hs pre fun _ hs' ↦ listWallHit_cons_cons_of_sameRay hs' hvw
  | erase_zero pre post =>
    exact listWallHit_append_eq_append hs pre fun _ hs' ↦ listWallHit_zero_cons hs'

theorem listWallHit_normalize (hs : ∀ j, -1 < F j s) (l : List V) :
    listWallHit F s (normalize 𝕜 l) = listWallHit F s l := by
  have key : ∀ m, Relation.ReflTransGen (Move 𝕜) l m → listWallHit F s l = listWallHit F s m := by
    intro m hm
    induction hm with
    | refl => rfl
    | tail _ hab ih => rw [ih, listWallHit_eq_of_move hs hab]
  exact (key _ (reflTransGen_move_normalize l)).symm

/-! ### First wall hits of paths -/

variable (F) in
/-- The **first wall hit** of a path: the first point at which some height `F j` reaches `-1`,
or `none` if every height stays above `-1`. -/
noncomputable def wallHit (π : PLPath 𝕜 V) : Option V :=
  listWallHit F 0 π.segments

omit [Fintype J] in
private theorem neg_one_lt_apply_zero (j : J) : (-1 : 𝕜) < F j 0 := by
  simp

/-- The first wall hit may be computed on any presentation. -/
@[simp]
theorem wallHit_ofSegments (l : List V) : wallHit F (ofSegments 𝕜 l) = listWallHit F 0 l := by
  rw [wallHit, segments_ofSegments, listWallHit_normalize neg_one_lt_apply_zero]

/-- The first wall hit of a concatenation is that of its first factor, if any, and otherwise the
first wall hit of its second factor started at the endpoint of the first. -/
theorem wallHit_mul (π₁ π₂ : PLPath 𝕜 V) :
    wallHit F (π₁ * π₂) = (wallHit F π₁).or (listWallHit F π₁.endpoint π₂.segments) := by
  have h : π₁ * π₂ = ofSegments 𝕜 (π₁.segments ++ π₂.segments) := by
    rw [ofSegments_append, ofSegments_segments, ofSegments_segments]
  rw [h, wallHit_ofSegments, listWallHit_append, zero_add, wallHit, endpoint_def]

theorem wallHit_mul_of_eq_some {π₁ : PLPath 𝕜 V} (h : wallHit F π₁ = some p) (π₂ : PLPath 𝕜 V) :
    wallHit F (π₁ * π₂) = some p := by
  rw [wallHit_mul, h, Option.some_or]

/-- **Splitting a path at its first wall hit** `p`: it is a concatenation `P * q` in which `P`
ends at `p`, has first wall hit `p`, and keeps every height at least `-1`; some height is `-1` at
`p`. -/
theorem exists_mul_eq_of_wallHit_eq_some {π : PLPath 𝕜 V} (h : wallHit F π = some p) :
    ∃ P q : PLPath 𝕜 V, π = P * q ∧ P.endpoint = p ∧ wallHit F P = some p ∧
      (∀ j, -1 ≤ P.minHeight (F j)) ∧ ∃ j, F j p = -1 := by
  obtain ⟨l₁, l₂, heq, hsum, hhit, hge, hj⟩ :=
    exists_ofSegments_eq_of_listWallHit_eq_some neg_one_lt_apply_zero h
  refine ⟨ofSegments 𝕜 l₁, ofSegments 𝕜 l₂, ?_, ?_, ?_, fun j ↦ ?_, hj⟩
  · rw [← ofSegments_append, ← heq, ofSegments_segments]
  · rw [endpoint_ofSegments, ← hsum, zero_add]
  · rw [wallHit_ofSegments, hhit]
  · obtain ⟨n, hn⟩ := exists_listMinHeight_eq (f := F j) l₁
    rw [minHeight_ofSegments, hn]
    simpa using hge n j

/-- Every height is at least `-1` at the first wall hit. -/
theorem neg_one_le_apply_of_wallHit_eq_some {π : PLPath 𝕜 V} (h : wallHit F π = some p) (j : J) :
    -1 ≤ F j p := by
  obtain ⟨P, q, -, hP, -, hge, -⟩ := exists_mul_eq_of_wallHit_eq_some h
  exact (hge j).trans (hP ▸ minHeight_le_apply_endpoint P)

/-- Some height is `-1` at the first wall hit. -/
theorem exists_apply_eq_neg_one_of_wallHit_eq_some {π : PLPath 𝕜 V} (h : wallHit F π = some p) :
    ∃ j, F j p = -1 := by
  obtain ⟨-, -, -, -, -, -, hj⟩ := exists_mul_eq_of_wallHit_eq_some h
  exact hj

/-- The first wall hit is a point of the path: each minimal height is at most the height there. -/
theorem minHeight_le_apply_of_wallHit_eq_some {π : PLPath 𝕜 V} (h : wallHit F π = some p)
    (j : J) : π.minHeight (F j) ≤ F j p := by
  obtain ⟨P, q, rfl, hP, -, -, -⟩ := exists_mul_eq_of_wallHit_eq_some h
  rw [minHeight_mul, ← hP]
  exact min_le_of_right_le (by linarith [minHeight_nonpos (f := F j) q])

/-- **A path hits no wall exactly when all its minimal heights exceed `-1`.** -/
theorem wallHit_eq_none_iff {π : PLPath 𝕜 V} :
    wallHit F π = none ↔ ∀ j, -1 < π.minHeight (F j) := by
  constructor
  · intro h j
    rw [wallHit, listWallHit_eq_none_iff neg_one_lt_apply_zero] at h
    obtain ⟨n, hn⟩ := exists_listMinHeight_eq (f := F j) π.segments
    rw [minHeight_def, hn]
    simpa using h n j
  · intro h
    by_contra hne
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨j, hj⟩ := exists_apply_eq_neg_one_of_wallHit_eq_some hp
    have := minHeight_le_apply_of_wallHit_eq_some hp j
    linarith [h j]

/-! ### Root operators along a wall through the first wall hit -/

variable {x : V} {i : J} {π π' : PLPath 𝕜 V}

omit [Fintype J] in
/-- A path whose heights along `f` stay at least `-1` and end at `-1` has minimal height `-1`. -/
private theorem minHeight_eq_neg_one {f : Dual 𝕜 V} (hge : -1 ≤ π.minHeight f)
    (he : f π.endpoint = -1) : π.minHeight f = -1 := by
  refine le_antisymm ?_ hge
  rw [← he]
  exact minHeight_le_apply_endpoint π

/-- **Lowering along a wall through the first wall hit keeps it**: by Kashiwara's tensor rule,
it acts after the first wall hit. -/
theorem wallHit_eq_of_lower_eq_some (hp : wallHit F π = some p) (hi : F i p = -1)
    (h : lower (F i) x π = some π') : wallHit F π' = some p := by
  obtain ⟨P, q, rfl, hPe, hP, hge, -⟩ := exists_mul_eq_of_wallHit_eq_some hp
  have hmin : P.minHeight (F i) = -1 := minHeight_eq_neg_one (hge i) (by rw [hPe, hi])
  rw [lower_mul_of_le (by rw [hPe, hi, hmin]; linarith [minHeight_nonpos (f := F i) q])] at h
  obtain ⟨q', -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact wallHit_mul_of_eq_some hP q'

/-- **Raising along a wall through the first wall hit keeps it**, as long as the minimal height
along that wall is at most `-2`, so that raising acts after the first wall hit. -/
theorem wallHit_eq_of_raise_eq_some (hp : wallHit F π = some p) (hi : F i p = -1)
    (hmin : π.minHeight (F i) ≤ -2) (h : raise (F i) x π = some π') : wallHit F π' = some p := by
  obtain ⟨P, q, rfl, hPe, hP, hge, -⟩ := exists_mul_eq_of_wallHit_eq_some hp
  have hPmin : P.minHeight (F i) = -1 := minHeight_eq_neg_one (hge i) (by rw [hPe, hi])
  rw [minHeight_mul, hPmin, hPe, hi] at hmin
  have hq : q.minHeight (F i) ≤ -1 := by
    rcases min_le_iff.mp hmin with h | h <;> linarith
  rw [raise_mul_of_add_one_le (by rw [hPe, hi, hPmin]; linarith)] at h
  obtain ⟨q', -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact wallHit_mul_of_eq_some hP q'

end TauCeti.PLPath
