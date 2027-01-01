/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.List
public import TauCeti.RepresentationTheory.LSPath.Crystal.Kashiwara

/-!
# Concatenations of lists of paths

Let `D` be a Cartan datum, realized in a vector space `V` over a linearly ordered field with an
integer floor function: an injective additive homomorphism `r : X →+ V` and linear functionals `Fᵢ`
on `V` with `Fᵢ (r x) = ⟨x, hᵢ⟩`. The piecewise linear paths in `V` with endpoint in `r(X)` form a
crystal (`TauCeti.KashiwaraCrystal.path`). This file compares it with the crystal of lists of such
paths (`TauCeti.KashiwaraCrystal.list`). The concatenation of a list has the weight and the string
functions of the list. If the minimal heights of the paths in the list for `Fᵢ` differ by integers,
for example if they are integers, then concatenation commutes with all powers of `eᵢ` and `fᵢ`.

The minimal heights of straight paths to points of `r(X)` are integers
(`TauCeti.PLPath.minHeight_latticeStraight`). So `fᵢ` and `eᵢ` can be computed on concatenations of
such paths by the tensor product rule.

## Main results

* `TauCeti.KashiwaraCrystal.path_wt_prod`, `TauCeti.KashiwaraCrystal.path_ε_prod`,
  `TauCeti.KashiwaraCrystal.path_φ_prod`: the weight and the string functions of a concatenation.
* `TauCeti.PLPath.exists_minHeight_prod_eq`: for a functional with integral values on `r(X)`, if the
  minimal heights of the paths in a list that is not empty are in `a + ℤ`, then so is that of their
  concatenation.
* `TauCeti.KashiwaraCrystal.iterate_path_e_prod`, `TauCeti.KashiwaraCrystal.iterate_path_f_prod`:
  concatenation commutes with the powers of `eᵢ` and `fᵢ`, if the minimal heights of the paths for
  `Fᵢ` are in `a + ℤ` for some `a`.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  §2.
-/

public section

namespace TauCeti

open _root_.Module

namespace PLPath

variable {X 𝕜 V : Type*} [AddCommGroup X] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] {r : X →+ V} {f : Dual 𝕜 V} {a : 𝕜}
  {l : List (integralEndpointPaths 𝕜 r)}

/-- Let `f` have integral values on the image of `r`. If the minimal heights for `f` of the paths in
a list that is not empty are in `a + ℤ`, then so is that of their concatenation. -/
theorem exists_minHeight_prod_eq (hf : ∀ x, ∃ z : ℤ, f (r x) = z) (hl0 : l ≠ [])
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight f = a + n) :
    ∃ n : ℤ, l.prod.val.minHeight f = a + n := by
  refine List.prod_induction_nonempty
    (fun π : integralEndpointPaths 𝕜 r => ∃ n : ℤ, π.val.minHeight f = a + n) ?_ hl0 hl
  rintro π σ ⟨m, hm⟩ ⟨n, hn⟩
  obtain ⟨x, hx⟩ := mem_integralEndpointPaths.1 π.property
  obtain ⟨z, hz⟩ := hf x
  refine ⟨min m (z + n), ?_⟩
  rw [Submonoid.coe_mul, minHeight_mul, hm, hn, ← hx, hz, add_left_comm, min_add_add_left]
  norm_cast

/-- Let `f` have integral values on the image of `r`, and let the minimal heights for `f` of `π` and
of the paths in a list that is not empty be in `a + ℤ`. Then the minimal heights of `π` and of the
concatenation of the list differ by an integer. -/
private theorem exists_minHeight_sub_eq {π : integralEndpointPaths 𝕜 r}
    (hf : ∀ x, ∃ z : ℤ, f (r x) = z) (hl0 : l ≠ []) (hπ : ∃ n : ℤ, π.val.minHeight f = a + n)
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight f = a + n) :
    ∃ n : ℤ, l.prod.val.minHeight f - π.val.minHeight f = (n : 𝕜) := by
  obtain ⟨m, hm⟩ := hπ
  obtain ⟨n, hn⟩ := exists_minHeight_prod_eq hf hl0 hl
  exact ⟨n - m, by rw [hm, hn, add_sub_add_left_eq_sub, Int.cast_sub]⟩

end PLPath

namespace KashiwaraCrystal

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
  | nil => simp
  | cons π l ih => rw [List.prod_cons, path_wt_mul, tensor_wt, ih, list_wt_cons]

/-- The function `εᵢ` of the concatenation of a list of paths is that of the list. -/
@[simp]
theorem path_ε_prod (l : List (integralEndpointPaths 𝕜 r)) :
    (path hr hF).ε i l.prod = (path hr hF).list.ε i l := by
  induction l with
  | nil => simp
  | cons π l ih => rw [List.prod_cons, path_ε_mul, list_ε_cons, tensor_ε, tensor_ε, ih]

/-- The function `φᵢ` of the concatenation of a list of paths is that of the list. -/
@[simp]
theorem path_φ_prod (l : List (integralEndpointPaths 𝕜 r)) :
    (path hr hF).φ i l.prod = (path hr hF).list.φ i l := by
  rw [KashiwaraCrystal.φ_eq_ε_add, KashiwaraCrystal.φ_eq_ε_add, path_ε_prod, path_wt_prod]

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
    rw [List.prod_cons, path_f_mul (exists_minHeight_sub_eq (fun x => ⟨_, hF i x⟩) hl0 hl.1 hl.2),
      list_f_cons, tensor_f, tensor_f, path_ε_prod, ih hl.2]
    split_ifs <;> simp [Option.map_map, Function.comp_def]

/-- `fᵢ` changes the minimal height for `Fᵢ` by an integer. -/
private theorem exists_minHeight_eq_iff_of_path_f {a : 𝕜} {π σ : integralEndpointPaths 𝕜 r}
    (h : (path hr hF).f i π = some σ) :
    (∃ n : ℤ, π.val.minHeight (F i) = a + n) ↔ ∃ n : ℤ, σ.val.minHeight (F i) = a + n := by
  rw [minHeight_of_lower_eq_some (by rw [hF, D.pairing_root_coroot_self, Int.cast_ofNat])
    (path_f_eq_some_iff.1 h)]
  simp only [← sub_eq_iff_eq_add', ← Int.fract_eq_fract, Int.fract_sub_one]

/-- If `fᵢ l = l'` for lists of paths, then the minimal heights for `Fᵢ` of the paths in `l` are in
`a + ℤ` exactly when those of the paths in `l'` are. -/
theorem forall_exists_minHeight_eq_iff_of_list_f_eq_some {a : 𝕜}
    {l l' : List (integralEndpointPaths 𝕜 r)} (h : (path hr hF).list.f i l = some l') :
    (∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) ↔
      ∀ π ∈ l', ∃ n : ℤ, π.val.minHeight (F i) = a + n := by
  induction l generalizing l' with
  | nil => simp at h
  | cons π l ih =>
    rw [list_f_cons, tensor_f] at h
    split_ifs at h
    · obtain ⟨σ, hσ, rfl⟩ := by simpa only [Option.map_map, Option.map_eq_some_iff] using h
      rw [Function.comp_apply, List.forall_mem_cons, List.forall_mem_cons,
        exists_minHeight_eq_iff_of_path_f hσ]
    · obtain ⟨σ, hσ, rfl⟩ := by simpa only [Option.map_map, Option.map_eq_some_iff] using h
      rw [Function.comp_apply, List.forall_mem_cons, List.forall_mem_cons, ih hσ]

/-- If `eᵢ l = l'` for lists of paths, then the minimal heights for `Fᵢ` of the paths in `l` are in
`a + ℤ` exactly when those of the paths in `l'` are. -/
theorem forall_exists_minHeight_eq_iff_of_list_e_eq_some {a : 𝕜}
    {l l' : List (integralEndpointPaths 𝕜 r)} (h : (path hr hF).list.e i l = some l') :
    (∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) ↔
      ∀ π ∈ l', ∃ n : ℤ, π.val.minHeight (F i) = a + n :=
  (forall_exists_minHeight_eq_iff_of_list_f_eq_some
    ((path hr hF).list.e_eq_some_iff.1 h)).symm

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
    | some l' =>
      simpa using ih ((forall_exists_minHeight_eq_iff_of_list_f_eq_some h).1 hl)

/-- **Concatenation commutes with the powers of `eᵢ`** on lists of paths whose minimal heights for
`Fᵢ` are in `a + ℤ`, for some `a`. -/
theorem iterate_path_e_prod {a : 𝕜} (n : ℕ) {l : List (integralEndpointPaths 𝕜 r)}
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) :
    Option.iterate ((path hr hF).e i) n l.prod =
      (Option.iterate ((path hr hF).list.e i) n l).map List.prod := by
  cases h : Option.iterate ((path hr hF).list.e i) n l with
  | none =>
    have hl := (isSeminormal_path hr hF).list.isSome_iterate_e_iff i n l
    rw [← path_ε_prod, ← (isSeminormal_path hr hF).isSome_iterate_e_iff, h] at hl
    simpa using hl
  | some l' =>
    have hl' : ∀ π ∈ l', ∃ n : ℤ, π.val.minHeight (F i) = a + n :=
      Option.iterate_induction
        (p := fun _ l => ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) hl
        (fun _ _ _ h => (forall_exists_minHeight_eq_iff_of_list_e_eq_some h).1) h
    rw [Option.map_some, (path hr hF).iterate_e_eq_some_iff, iterate_path_f_prod n hl',
      (path hr hF).list.iterate_e_eq_some_iff.1 h, Option.map_some]

/-- **Concatenation commutes with `eᵢ`** on lists of paths whose minimal heights for `Fᵢ` are in
`a + ℤ`, for some `a`. -/
theorem path_e_prod {a : 𝕜} {l : List (integralEndpointPaths 𝕜 r)}
    (hl : ∀ π ∈ l, ∃ n : ℤ, π.val.minHeight (F i) = a + n) :
    (path hr hF).e i l.prod = ((path hr hF).list.e i l).map List.prod := by
  simpa using iterate_path_e_prod (hr := hr) (hF := hF) 1 hl

end KashiwaraCrystal

end TauCeti
