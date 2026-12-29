/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.List
public import TauCeti.RepresentationTheory.LSPath.Crystal.Kashiwara
public import TauCeti.RepresentationTheory.LSPath.StringLength
import TauCeti.RepresentationTheory.LSPath.StraightString

/-!
# Concatenations of lists of paths and of straight paths

Let `D` be a Cartan datum, realized in a vector space `V` over an ordered field: an injective map
`r : X → V` and functionals `Fᵢ` on `V` with `Fᵢ (r x) = ⟨x, hᵢ⟩`. The piecewise linear paths in `V`
with endpoint in `r(X)` form a crystal (`TauCeti.KashiwaraCrystal.path`). This file compares it with
the crystal of lists of such paths (`TauCeti.KashiwaraCrystal.list`). The concatenation of a list
has the weight and the string functions of the list. If the minimal heights of the paths in the
list for `Fᵢ` differ by integers, for example if they are integers, then concatenation commutes with
all powers of `eᵢ` and `fᵢ`.

The straight path to `x` has minimal height `min(0, ⟨x, hᵢ⟩)`. If `⟨x, hᵢ⟩ = p ≥ 0`, then
`fᵢᵖ` carries it to the straight path to `sᵢ x`, and if `⟨x, hᵢ⟩ = -p ≤ 0`, then `eᵢᵖ` does. So
`fᵢ` and `eᵢ` can be computed on concatenations of straight paths by the tensor product rule.

## Main results

* `TauCeti.KashiwaraCrystal.path_wt_prod`, `TauCeti.KashiwaraCrystal.path_ε_prod`,
  `TauCeti.KashiwaraCrystal.path_φ_prod`: the weight and the string functions of a concatenation.
* `TauCeti.KashiwaraCrystal.iterate_path_e_prod`, `TauCeti.KashiwaraCrystal.iterate_path_f_prod`:
  concatenation commutes with the powers of `eᵢ` and `fᵢ`.
* `TauCeti.KashiwaraCrystal.iterate_path_f_latticeStraight`,
  `TauCeti.KashiwaraCrystal.iterate_path_e_latticeStraight`: whole strings through straight paths.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  §2.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

open _root_.Module
open PLPath

variable {ι X Y 𝕜 V : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
  {r : X →+ V} {F : ι → Dual 𝕜 V} {hr : Function.Injective r}
  {hF : ∀ i x, F i (r x) = (D.pairing x (D.coroot i) : 𝕜)} {i : ι}

/-! ### Concatenation of a list of paths -/

/-- The weight of the concatenation of a list of paths is that of the list. -/
@[simp]
theorem path_wt_prod (l : List (integralEndpointPaths 𝕜 r)) :
    (path hr hF).wt l.prod = (path hr hF).list.wt l := by
  induction l with
  | nil => rw [path_wt_eq_iff]; simp
  | cons π l ih => rw [List.prod_cons, path_wt_mul, tensor_wt, ih, list_wt_cons]

/-- The function `εᵢ` of the concatenation of a list of paths is that of the list. -/
@[simp]
theorem path_ε_prod (l : List (integralEndpointPaths 𝕜 r)) :
    (path hr hF).ε i l.prod = (path hr hF).list.ε i l := by
  induction l with
  | nil => simp [path_ε]
  | cons π l ih => rw [List.prod_cons, path_ε_mul, list_ε_cons, tensor_ε, tensor_ε, ih]

/-- The function `φᵢ` of the concatenation of a list of paths is that of the list. -/
@[simp]
theorem path_φ_prod (l : List (integralEndpointPaths 𝕜 r)) :
    (path hr hF).φ i l.prod = (path hr hF).list.φ i l := by
  rw [KashiwaraCrystal.φ_eq_ε_add, KashiwaraCrystal.φ_eq_ε_add, path_ε_prod, path_wt_prod]

omit [FloorRing 𝕜] in
/-- If the minimal heights of the paths in a list that is not empty are in `a + ℤ`, then so is that
of their concatenation. -/
theorem exists_minHeight_prod_eq (hF : ∀ i x, F i (r x) = (D.pairing x (D.coroot i) : 𝕜)) {a : 𝕜}
    {l : List (integralEndpointPaths 𝕜 r)} (hl0 : l ≠ [])
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) :
    ∃ n : ℤ, l.prod.val.minHeight (F i) = a + n := by
  induction l with
  | nil => exact absurd rfl hl0
  | cons π l ih =>
    rw [List.forall_mem_cons] at hl
    rcases eq_or_ne l [] with rfl | hl1
    · simpa using hl.1
    obtain ⟨m, hm⟩ := hl.1
    obtain ⟨n, hn⟩ := ih hl1 hl.2
    obtain ⟨x, hx⟩ := mem_integralEndpointPaths.1 π.property
    refine ⟨min m (D.pairing x (D.coroot i) + n), ?_⟩
    rw [List.prod_cons, Submonoid.coe_mul, minHeight_mul, hm, hn, ← hx, hF, Int.cast_min,
      Int.cast_add, ← min_add_add_left]
    congr 1
    ring

omit [FloorRing 𝕜] in
/-- The minimal heights of `π` and of the concatenation of `l` differ by an integer. -/
private theorem exists_minHeight_sub_eq {a : 𝕜} {π : integralEndpointPaths 𝕜 r}
    {l : List (integralEndpointPaths 𝕜 r)}
    (hF : ∀ i x, F i (r x) = (D.pairing x (D.coroot i) : 𝕜)) (hl0 : l ≠ [])
    (hπ : ∃ n : ℤ, π.val.minHeight (F i) = a + n)
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) :
    ∃ n : ℤ, l.prod.val.minHeight (F i) - π.val.minHeight (F i) = (n : 𝕜) := by
  obtain ⟨m, hm⟩ := hπ
  obtain ⟨n, hn⟩ := exists_minHeight_prod_eq hF hl0 hl
  exact ⟨n - m, by rw [hm, hn, Int.cast_sub]; ring⟩

/-- **Concatenation commutes with `fᵢ`** on lists of paths whose minimal heights for `Fᵢ` are in
`a + ℤ`, for some `a`. -/
theorem path_f_prod {a : 𝕜} {l : List (integralEndpointPaths 𝕜 r)}
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) :
    (path hr hF).f i l.prod = ((path hr hF).list.f i l).map List.prod := by
  induction l with
  | nil => simp
  | cons π l ih =>
    rw [List.forall_mem_cons] at hl
    rcases eq_or_ne l [] with rfl | hl0
    · simp [(isSeminormal_path hr hF).list_f_singleton, Option.map_map, Function.comp_def]
    rw [List.prod_cons, path_f_mul (exists_minHeight_sub_eq hF hl0 hl.1 hl.2), list_f_cons,
      tensor_f, tensor_f, path_ε_prod, ih hl.2]
    split_ifs <;> simp [Option.map_map, Function.comp_def]

/-- **Concatenation commutes with `eᵢ`** on lists of paths whose minimal heights for `Fᵢ` are in
`a + ℤ`, for some `a`. -/
theorem path_e_prod {a : 𝕜} {l : List (integralEndpointPaths 𝕜 r)}
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) :
    (path hr hF).e i l.prod = ((path hr hF).list.e i l).map List.prod := by
  induction l with
  | nil => simp
  | cons π l ih =>
    rw [List.forall_mem_cons] at hl
    rcases eq_or_ne l [] with rfl | hl0
    · simp [(isSeminormal_path hr hF).list_e_singleton, Option.map_map, Function.comp_def]
    rw [List.prod_cons, path_e_mul (exists_minHeight_sub_eq hF hl0 hl.1 hl.2), list_e_cons,
      tensor_e, tensor_e, path_ε_prod, ih hl.2]
    split_ifs <;> simp [Option.map_map, Function.comp_def]

/-- `fᵢ` changes the minimal height for `Fᵢ` by an integer. -/
private theorem exists_minHeight_eq_of_path_f {a : 𝕜} {π σ : integralEndpointPaths 𝕜 r}
    (hπ : ∃ n : ℤ, π.val.minHeight (F i) = a + n) (h : (path hr hF).f i π = some σ) :
    ∃ n : ℤ, σ.val.minHeight (F i) = a + n := by
  obtain ⟨n, hn⟩ := hπ
  refine ⟨n - 1, ?_⟩
  rw [minHeight_of_lower_eq_some (by rw [hF, D.pairing_root_coroot_self, Int.cast_ofNat])
    (path_f_eq_some_iff.1 h), hn, Int.cast_sub, Int.cast_one, add_sub_assoc]

/-- `fᵢ` preserves the condition on the minimal heights of the paths in a list. -/
theorem exists_minHeight_eq_of_list_f_eq_some {a : 𝕜} {l l' : List (integralEndpointPaths 𝕜 r)}
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n)
    (h : (path hr hF).list.f i l = some l') :
    ∀ π ∈ l', ∃ n : ℤ, π.val.minHeight (F i) = a + n := by
  induction l generalizing l' with
  | nil => simp at h
  | cons π l ih =>
    rw [List.forall_mem_cons] at hl
    rw [list_f_cons, tensor_f] at h
    split_ifs at h
    · obtain ⟨σ, hσ, rfl⟩ := by simpa only [Option.map_map, Option.map_eq_some_iff] using h
      exact List.forall_mem_cons.2 ⟨exists_minHeight_eq_of_path_f hl.1 hσ, hl.2⟩
    · obtain ⟨σ, hσ, rfl⟩ := by simpa only [Option.map_map, Option.map_eq_some_iff] using h
      exact List.forall_mem_cons.2 ⟨hl.1, ih hl.2 hσ⟩

/-- `eᵢ` changes the minimal height for `Fᵢ` by an integer. -/
private theorem exists_minHeight_eq_of_path_e {a : 𝕜} {π σ : integralEndpointPaths 𝕜 r}
    (hπ : ∃ n : ℤ, π.val.minHeight (F i) = a + n) (h : (path hr hF).e i π = some σ) :
    ∃ n : ℤ, σ.val.minHeight (F i) = a + n := by
  obtain ⟨n, hn⟩ := hπ
  refine ⟨n + 1, ?_⟩
  rw [minHeight_of_raise_eq_some (by rw [hF, D.pairing_root_coroot_self, Int.cast_ofNat])
    (path_e_eq_some_iff.1 h), hn, Int.cast_add, Int.cast_one, add_assoc]

/-- `eᵢ` preserves the condition on the minimal heights of the paths in a list. -/
theorem exists_minHeight_eq_of_list_e_eq_some {a : 𝕜} {l l' : List (integralEndpointPaths 𝕜 r)}
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n)
    (h : (path hr hF).list.e i l = some l') :
    ∀ π ∈ l', ∃ n : ℤ, π.val.minHeight (F i) = a + n := by
  induction l generalizing l' with
  | nil => simp at h
  | cons π l ih =>
    rw [List.forall_mem_cons] at hl
    rw [list_e_cons, tensor_e] at h
    split_ifs at h
    · obtain ⟨σ, hσ, rfl⟩ := by simpa only [Option.map_map, Option.map_eq_some_iff] using h
      exact List.forall_mem_cons.2 ⟨exists_minHeight_eq_of_path_e hl.1 hσ, hl.2⟩
    · obtain ⟨σ, hσ, rfl⟩ := by simpa only [Option.map_map, Option.map_eq_some_iff] using h
      exact List.forall_mem_cons.2 ⟨hl.1, ih hl.2 hσ⟩

/-- **Concatenation commutes with the powers of `fᵢ`** on lists of paths whose minimal heights for
`Fᵢ` are in `a + ℤ`, for some `a`. -/
theorem iterate_path_f_prod {a : 𝕜} (n : ℕ) {l : List (integralEndpointPaths 𝕜 r)}
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) :
    Option.iterate ((path hr hF).f i) n l.prod =
      (Option.iterate ((path hr hF).list.f i) n l).map List.prod := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [Option.iterate_succ, Option.iterate_succ, path_f_prod hl]
    cases h : (path hr hF).list.f i l with
    | none => simp
    | some l' => simpa using ih (exists_minHeight_eq_of_list_f_eq_some hl h)

/-- **Concatenation commutes with the powers of `eᵢ`** on lists of paths whose minimal heights for
`Fᵢ` are in `a + ℤ`, for some `a`. -/
theorem iterate_path_e_prod {a : 𝕜} (n : ℕ) {l : List (integralEndpointPaths 𝕜 r)}
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) :
    Option.iterate ((path hr hF).e i) n l.prod =
      (Option.iterate ((path hr hF).list.e i) n l).map List.prod := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [Option.iterate_succ, Option.iterate_succ, path_e_prod hl]
    cases h : (path hr hF).list.e i l with
    | none => simp
    | some l' => simpa using ih (exists_minHeight_eq_of_list_e_eq_some hl h)

/-! ### Straight paths -/

/-- Forgetting that endpoints are in the image of `r` turns the powers of `fᵢ` into the powers of
the lowering operator. -/
theorem map_val_iterate_path_f (n : ℕ) (π : integralEndpointPaths 𝕜 r) :
    (Option.iterate ((path hr hF).f i) n π).map Subtype.val =
      lowerIter (F i) (r (D.root i)) n π.val := by
  induction n generalizing π with
  | zero => simp
  | succ n ih =>
    rw [Option.iterate_succ, lowerIter_succ, ← unattach_path_f (hr := hr) (hF := hF)]
    cases (path hr hF).f i π with
    | none => simp
    | some σ => simpa using ih σ

/-- Forgetting that endpoints are in the image of `r` turns the powers of `eᵢ` into the powers of
the raising operator. -/
theorem map_val_iterate_path_e (n : ℕ) (π : integralEndpointPaths 𝕜 r) :
    (Option.iterate ((path hr hF).e i) n π).map Subtype.val =
      raiseIter (F i) (r (D.root i)) n π.val := by
  induction n generalizing π with
  | zero => simp
  | succ n ih =>
    rw [Option.iterate_succ, raiseIter_succ, ← unattach_path_e (hr := hr) (hF := hF)]
    cases (path hr hF).e i π with
    | none => simp
    | some σ => simpa using ih σ

@[simp]
theorem path_wt_latticeStraight (x : X) : (path hr hF).wt (latticeStraight 𝕜 r x) = x :=
  path_wt_eq_iff.2 (by simp)

omit [FloorRing 𝕜] in
/-- The minimal height of the straight path to `x` for `Fᵢ` is `min(0, ⟨x, hᵢ⟩)`. -/
theorem minHeight_latticeStraight (hF : ∀ i x, F i (r x) = (D.pairing x (D.coroot i) : 𝕜))
    (i : ι) (x : X) : (latticeStraight 𝕜 r x).val.minHeight (F i) =
      ((min 0 (D.pairing x (D.coroot i)) : ℤ) : 𝕜) := by
  rw [val_latticeStraight, minHeight_straight, hF, Int.cast_min, Int.cast_zero]

/-- `εᵢ` of the straight path to `x` is `max(0, -⟨x, hᵢ⟩)`. -/
@[simp]
theorem path_ε_latticeStraight (x : X) :
    (path hr hF).ε i (latticeStraight 𝕜 r x) = (max 0 (-D.pairing x (D.coroot i)) : ℤ) := by
  rw [path_ε, minHeight_latticeStraight hF, ← Int.cast_neg, Int.floor_intCast]
  congr 1
  omega

/-- `φᵢ` of the straight path to `x` is `max(0, ⟨x, hᵢ⟩)`. -/
@[simp]
theorem path_φ_latticeStraight (x : X) :
    (path hr hF).φ i (latticeStraight 𝕜 r x) = (max 0 (D.pairing x (D.coroot i)) : ℤ) := by
  rw [KashiwaraCrystal.φ_eq_ε_add, path_ε_latticeStraight, path_wt_latticeStraight,
    ← WithBot.coe_add]
  congr 1
  omega

/-- **Whole strings through straight paths, lowering operators**: if `⟨x, hᵢ⟩ = p` is a natural
number, then `fᵢᵖ` carries the straight path to `x` to the straight path to `sᵢ x`. -/
theorem iterate_path_f_latticeStraight {x : X} {p : ℕ} (hp : D.pairing x (D.coroot i) = p) :
    Option.iterate ((path hr hF).f i) p (latticeStraight 𝕜 r x) =
      some (latticeStraight 𝕜 r (D.reflection i x)) := by
  refine Option.map_injective Subtype.val_injective ?_
  rw [map_val_iterate_path_f, Option.map_some, val_latticeStraight, val_latticeStraight,
    lowerIter_straight_of_eq_natCast (by rw [hF, D.pairing_root_coroot_self, Int.cast_ofNat])
      (by rw [hF, hp, Int.cast_natCast]), CartanDatum.reflection_apply, hp, natCast_zsmul, map_sub,
    map_nsmul, Nat.cast_smul_eq_nsmul]

/-- **Whole strings through straight paths, raising operators**: if `⟨x, hᵢ⟩ = -p` for a natural
number `p`, then `eᵢᵖ` carries the straight path to `x` to the straight path to `sᵢ x`. -/
theorem iterate_path_e_latticeStraight {x : X} {p : ℕ} (hp : D.pairing x (D.coroot i) = -p) :
    Option.iterate ((path hr hF).e i) p (latticeStraight 𝕜 r x) =
      some (latticeStraight 𝕜 r (D.reflection i x)) := by
  refine Option.map_injective Subtype.val_injective ?_
  rw [map_val_iterate_path_e, Option.map_some, val_latticeStraight, val_latticeStraight,
    raiseIter_straight_of_eq_neg_natCast (by rw [hF, D.pairing_root_coroot_self, Int.cast_ofNat])
      (by rw [hF, hp, Int.cast_neg, Int.cast_natCast]), CartanDatum.reflection_apply, hp, neg_smul,
    natCast_zsmul, sub_neg_eq_add, map_add, map_nsmul, Nat.cast_smul_eq_nsmul]

end KashiwaraCrystal

end TauCeti
