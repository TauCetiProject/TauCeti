/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.List
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Normal
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Word
public import TauCeti.RepresentationTheory.Crystal.Similarity
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Order.SuccPred.WithBot
import TauCeti.RepresentationTheory.Crystal.Kashiwara.Tensor.String

/-!
# Scaling maps of Kashiwara crystals

A map `S : B → B'` between crystals over a Cartan datum is a **scaling map** of factor `m` if it
multiplies weights and the string functions `εᵢ` by `m` and `fᵢᵐ (S x) = S (fᵢ x)` whenever `fᵢ x`
is defined. Kashiwara's similarity maps `B(λ) → B(mλ)` are scaling maps. This file proves that
scaling maps compose, and that they are compatible with tensor products and with the crystal of
lists.

If `fᵢ x` is not defined, nothing is required of `fᵢᵐ (S x)`. For seminormal crystals and `m ≠ 0` it
is not defined either (`TauCeti.KashiwaraCrystal.IsScaling.iterate_f_apply_eq_map`).

For normal crystals over a root datum the corresponding notion is
`TauCeti.NormalCrystal.SimilarityHom`. These are scaling maps of the associated Kashiwara crystals.

## Main definitions

* `TauCeti.KashiwaraCrystal.IsScaling`: scaling maps.

## Main results

* `TauCeti.KashiwaraCrystal.IsScaling.φ_apply`,
  `TauCeti.KashiwaraCrystal.IsScaling.iterate_e_apply`: a scaling map also multiplies `φᵢ` by `m`,
  and `eᵢᵐ (S x) = S (eᵢ x)` whenever `eᵢ x` is defined.
* `TauCeti.KashiwaraCrystal.IsScaling.iterate_f_apply_eq_map`,
  `TauCeti.KashiwaraCrystal.IsScaling.iterate_e_apply_eq_map`: if `m ≠ 0`, then `fᵢᵐ (S x)` is
  defined only if `fᵢ x` is, for seminormal crystals, and similarly for `eᵢ`, for upper seminormal
  crystals.
* `TauCeti.KashiwaraCrystal.IsScaling.eWord_flatMap_replicate`,
  `TauCeti.KashiwaraCrystal.IsScaling.fWord_flatMap_replicate`: a scaling map of factor `m` turns
  a raising or lowering word into the word with every letter repeated `m` times.
* `TauCeti.KashiwaraCrystal.IsScaling.eq_of_apply_eq_of_forall_exists_eWord_eq_some`,
  `TauCeti.KashiwaraCrystal.IsScaling.eq_of_apply_eq_of_forall_exists_fWord_eq_some`: a scaling map
  is determined by its value at an element that generates the crystal under the raising or under the
  lowering operators.
* `TauCeti.KashiwaraCrystal.φ_eq_nsmul`: if `wt` and `εᵢ` scale at one element, then so does `φᵢ`.
* `TauCeti.KashiwaraCrystal.tensor_ε_eq_nsmul`, `TauCeti.KashiwaraCrystal.tensor_φ_eq_nsmul`: the
  scaling of `εᵢ` and `φᵢ` at one element of a tensor product.
* `TauCeti.KashiwaraCrystal.IsScaling.comp`: the composition of scaling maps.
* `TauCeti.KashiwaraCrystal.IsScaling.tensor`: the product of scaling maps on a tensor product.
* `TauCeti.KashiwaraCrystal.list_wt_map_eq_nsmul`, `TauCeti.KashiwaraCrystal.list_ε_map_eq_nsmul`,
  `TauCeti.KashiwaraCrystal.list_φ_map_eq_nsmul`: if `wt` scales at every entry of a list, then so
  does `wt` of the list; if `wt` and `εᵢ` do, then so do `εᵢ` and `φᵢ` of the list.
* `TauCeti.KashiwaraCrystal.iterate_list_f_mul_map`,
  `TauCeti.KashiwaraCrystal.iterate_list_e_mul_map`: let `wt` and `εᵢ` scale by `m` on a set `E`,
  and let `fᵢᵖᵐ (S u) = S v` whenever `u` and `v` are in `E` and `fᵢᵖ u = v`. If `fᵢⁿ l = l'` for
  lists with entries in `E`, then `fᵢⁿᵐ` carries `S l` to `S l'`, where `S` is applied to every
  entry. The same holds with `eᵢ` in place of `fᵢ`.
* `TauCeti.KashiwaraCrystal.IsScaling.list`: a scaling map applied to the entries of a list.
* `TauCeti.KashiwaraCrystal.isScaling_flatten_of_nonneg`: concatenation of a list of lists is a
  scaling map of factor `1` if the functions `εᵢ` have no negative values.
* `TauCeti.NormalCrystal.SimilarityHom.isScaling`: similarity morphisms of normal crystals are
  scaling maps.

## References

* M. Kashiwara, *Similarity of crystal bases*, in Lie algebras and their representations (Seoul,
  1995), Contemp. Math. 194, Amer. Math. Soc. (1996), 177–186.
-/

public section

namespace TauCeti

variable {ι X Y B B' : Type*} [AddCommGroup X] [AddCommGroup Y] {m : ℕ}

namespace KashiwaraCrystal

variable {D : CartanDatum ι X Y} {B'' B₁ B₂ : Type*}
  {c : KashiwaraCrystal D B} {c' : KashiwaraCrystal D B'} {c'' : KashiwaraCrystal D B''}
  {d : KashiwaraCrystal D B₁} {d' : KashiwaraCrystal D B₂} {n : ℕ}

/-- A **scaling map** of factor `m` between crystals: it multiplies the weights and the string
functions `εᵢ` by `m`, and `fᵢᵐ (S x) = S (fᵢ x)` whenever `fᵢ x` is defined. -/
structure IsScaling (m : ℕ) (c : KashiwaraCrystal D B) (c' : KashiwaraCrystal D B') (S : B → B') :
    Prop where
  /-- A scaling map multiplies weights by its factor. -/
  wt_apply (x : B) : c'.wt (S x) = m • c.wt x
  /-- A scaling map multiplies `εᵢ` by its factor. -/
  ε_apply (i : ι) (x : B) : c'.ε i (S x) = m • c.ε i x
  /-- A scaling map of factor `m` turns `fᵢ` into `fᵢᵐ`. -/
  iterate_f_apply {i : ι} {x y : B} :
    c.f i x = some y → Option.iterate (c'.f i) m (S x) = some (S y)

/-- If `wt` and `εᵢ` scale by `m` from `x` to `x'`, then so does `φᵢ`. -/
theorem φ_eq_nsmul {i : ι} {x : B} {x' : B'} (hwt : c'.wt x' = m • c.wt x)
    (hε : c'.ε i x' = m • c.ε i x) : c'.φ i x' = m • c.φ i x := by
  rw [c'.φ_eq_ε_add, c.φ_eq_ε_add, hwt, hε, nsmul_add, map_nsmul, LinearMap.smul_apply,
    WithBot.coe_nsmul]

namespace IsScaling

variable {S : B → B'} {T : B' → B''}

/-- A scaling map multiplies `φᵢ` by its factor. -/
theorem φ_apply (hS : IsScaling m c c' S) (i : ι) (x : B) : c'.φ i (S x) = m • c.φ i x :=
  φ_eq_nsmul (hS.wt_apply x) (hS.ε_apply i x)

/-- A scaling map of factor `m` turns `eᵢ` into `eᵢᵐ`. -/
theorem iterate_e_apply (hS : IsScaling m c c' S) {i : ι} {x y : B} (h : c.e i x = some y) :
    Option.iterate (c'.e i) m (S x) = some (S y) :=
  c'.iterate_e_eq_some_iff.2 (hS.iterate_f_apply (c.e_eq_some_iff.1 h))

/-- A scaling map of factor `m` turns `fᵢⁿ` into `fᵢⁿᵐ`. -/
theorem iterate_f_mul_apply (hS : IsScaling m c c' S) {i : ι} {x y : B}
    (h : Option.iterate (c.f i) n x = some y) :
    Option.iterate (c'.f i) (n * m) (S x) = some (S y) :=
  Option.iterate_induction (p := fun n y => Option.iterate (c'.f i) (n * m) (S x) = some (S y))
    (by simp) (fun n y z hyz hy => by
      rw [Nat.succ_mul, Option.iterate_add, hy, Option.bind_some, hS.iterate_f_apply hyz]) h

/-- A scaling map of factor `m` turns `eᵢⁿ` into `eᵢⁿᵐ`. -/
theorem iterate_e_mul_apply (hS : IsScaling m c c' S) {i : ι} {x y : B}
    (h : Option.iterate (c.e i) n x = some y) :
    Option.iterate (c'.e i) (n * m) (S x) = some (S y) :=
  c'.iterate_e_eq_some_iff.2 (hS.iterate_f_mul_apply (c.iterate_e_eq_some_iff.1 h))

/-- The exact form of `iterate_f_apply`: for a scaling map of factor `m ≠ 0` between seminormal
crystals, `fᵢᵐ (S x)` is defined if and only if `fᵢ x` is, and then it is `S (fᵢ x)`. -/
theorem iterate_f_apply_eq_map (hS : IsScaling m c c' S) (hc : c.IsSeminormal)
    (hc' : c'.IsSeminormal) (hm : m ≠ 0) (i : ι) (x : B) :
    Option.iterate (c'.f i) m (S x) = (c.f i x).map S := by
  cases hx : c.f i x with
  | some y => exact hS.iterate_f_apply hx
  | none =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hSx : c'.f i (S x) = none := by
      rw [hc'.f_eq_none_iff, hS.φ_apply, (hc.f_eq_none_iff i x).1 hx, nsmul_zero]
    rw [Option.iterate_succ, hSx, Option.bind_none, Option.map_none]

/-- The exact form of `iterate_e_apply`: for a scaling map of factor `m ≠ 0` between upper
seminormal crystals, `eᵢᵐ (S x)` is defined if and only if `eᵢ x` is, and then it is
`S (eᵢ x)`. -/
theorem iterate_e_apply_eq_map (hS : IsScaling m c c' S) (hc : c.IsUpperSeminormal)
    (hc' : c'.IsUpperSeminormal) (hm : m ≠ 0) (i : ι) (x : B) :
    Option.iterate (c'.e i) m (S x) = (c.e i x).map S := by
  cases hx : c.e i x with
  | some y => exact hS.iterate_e_apply hx
  | none =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hSx : c'.e i (S x) = none := by
      rw [hc'.e_eq_none_iff, hS.ε_apply, (hc.e_eq_none_iff i x).1 hx, nsmul_zero]
    rw [Option.iterate_succ, hSx, Option.bind_none, Option.map_none]

/-- A scaling map of factor `m` turns a raising word into the word with every letter repeated `m`
times. -/
theorem eWord_flatMap_replicate (hS : IsScaling m c c' S) {w : List ι} {x y : B}
    (h : c.eWord w x = some y) :
    c'.eWord (w.flatMap (List.replicate m)) (S x) = some (S y) := by
  induction w generalizing x with
  | nil => simpa using congrArg (Option.map S) h
  | cons i w ih =>
    rw [eWord_cons, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, h⟩ := h
    rw [List.flatMap_cons, eWord_append, eWord_replicate, hS.iterate_e_apply hz, Option.bind_some,
      ih h]

/-- A scaling map of factor `m` turns a lowering word into the word with every letter repeated `m`
times. -/
theorem fWord_flatMap_replicate (hS : IsScaling m c c' S) {w : List ι} {x y : B}
    (h : c.fWord w x = some y) :
    c'.fWord (w.flatMap (List.replicate m)) (S x) = some (S y) := by
  induction w generalizing x with
  | nil => simpa using congrArg (Option.map S) h
  | cons i w ih =>
    rw [fWord_cons, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, h⟩ := h
    rw [List.flatMap_cons, fWord_append, fWord_replicate, hS.iterate_f_apply hz, Option.bind_some,
      ih h]

/-- Two scaling maps of the same factor are equal if they agree at an element from which every
element is reached by a raising word. -/
theorem eq_of_apply_eq_of_forall_exists_eWord_eq_some {S' : B → B'} (hS : IsScaling m c c' S)
    (hS' : IsScaling m c c' S') {x₀ : B} (h : S x₀ = S' x₀)
    (hx₀ : ∀ y, ∃ w, c.eWord w x₀ = some y) : S = S' := by
  funext y
  obtain ⟨w, hw⟩ := hx₀ y
  exact Option.some_injective _ ((hS.eWord_flatMap_replicate hw).symm.trans
    (h ▸ hS'.eWord_flatMap_replicate hw))

/-- Two scaling maps of the same factor are equal if they agree at an element from which every
element is reached by a lowering word. -/
theorem eq_of_apply_eq_of_forall_exists_fWord_eq_some {S' : B → B'} (hS : IsScaling m c c' S)
    (hS' : IsScaling m c c' S') {x₀ : B} (h : S x₀ = S' x₀)
    (hx₀ : ∀ y, ∃ w, c.fWord w x₀ = some y) : S = S' := by
  funext y
  obtain ⟨w, hw⟩ := hx₀ y
  exact Option.some_injective _ ((hS.fWord_flatMap_replicate hw).symm.trans
    (h ▸ hS'.fWord_flatMap_replicate hw))

/-- The identity is a scaling map of factor `1`. -/
protected theorem id : IsScaling 1 c c id where
  wt_apply x := by simp
  ε_apply i x := by simp
  iterate_f_apply h := by simpa using h

/-- The composition of scaling maps is a scaling map, and the factors multiply. -/
protected theorem comp (hT : IsScaling n c' c'' T) (hS : IsScaling m c c' S) :
    IsScaling (m * n) c c'' (T ∘ S) where
  wt_apply x := by simp [hT.wt_apply, hS.wt_apply, mul_nsmul]
  ε_apply i x := by simp [hT.ε_apply, hS.ε_apply, mul_nsmul]
  iterate_f_apply h := hT.iterate_f_mul_apply (hS.iterate_f_apply h)

end IsScaling

/-! ### Tensor products

The scaling of `εᵢ` and `fᵢ` on `x ⊗ y` needs the scaling only at `x` and at `y`. These pointwise
forms are used for tensor products and, by induction on the length, for lists. -/

section Tensor

variable {i : ι} {x : B} {y : B₁}

/-- If `wt` and `εᵢ` scale by `m` from `x` to `x'`, and `εᵢ` from `y` to `y'`, then `εᵢ` scales by
`m` from `x ⊗ y` to `x' ⊗ y'`. -/
theorem tensor_ε_eq_nsmul {x' : B'} {y' : B₂} (hwt : c'.wt x' = m • c.wt x)
    (hx : c'.ε i x' = m • c.ε i x) (hy : d'.ε i y' = m • d.ε i y) :
    (c'.tensor d').ε i (x', y') = m • (c.tensor d).ε i (x, y) := by
  simp only [tensor_ε, hx, hy, hwt]
  rw [nsmul_max, nsmul_add, ← WithBot.coe_nsmul, smul_neg, map_nsmul,
    LinearMap.smul_apply]

/-- If `wt` and `φᵢ` scale by `m` from `y` to `y'`, and `φᵢ` from `x` to `x'`, then `φᵢ` scales by
`m` from `x ⊗ y` to `x' ⊗ y'`. -/
theorem tensor_φ_eq_nsmul {x' : B'} {y' : B₂} (hwt : d'.wt y' = m • d.wt y)
    (hx : c'.φ i x' = m • c.φ i x) (hy : d'.φ i y' = m • d.φ i y) :
    (c'.tensor d').φ i (x', y') = m • (c.tensor d).φ i (x, y) := by
  simp only [tensor_φ, hx, hy, hwt]
  rw [nsmul_max, nsmul_add, ← WithBot.coe_nsmul, map_nsmul, LinearMap.smul_apply]

private theorem iterate_tensor_f_eq_some {S : B → B'} {T : B₁ → B₂} {z : B × B₁}
    (hx : c'.φ i (S x) = m • c.φ i x) (hy : d'.ε i (T y) = m • d.ε i y)
    (hSx : ∀ u, c.f i x = some u → Option.iterate (c'.f i) m (S x) = some (S u))
    (hTy : ∀ u, d.f i y = some u → Option.iterate (d'.f i) m (T y) = some (T u))
    (h : (c.tensor d).f i (x, y) = some z) :
    Option.iterate ((c'.tensor d').f i) m (S x, T y) = some (S z.1, T z.2) := by
  rcases lt_or_ge (d.ε i y) (c.φ i x) with hxy | hxy
  · rw [tensor_f_of_lt hxy, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    rw [iterate_tensor_f_left, hSx u hu, Option.map_some]
    rw [hx, hy]
    exact WithBot.nsmul_add_natCast_le_nsmul_of_lt hxy m
  · rw [tensor_f_of_le hxy, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    rw [iterate_tensor_f_right, hTy u hu, Option.map_some]
    rw [hx, hy]
    exact nsmul_le_nsmul_right hxy m

/-- **Scaling maps of tensor products**: `x ⊗ y ↦ S x ⊗ T y` is a scaling map if `S` and `T` are
scaling maps of the same factor. -/
theorem IsScaling.tensor {S : B → B'} {T : B₁ → B₂} (hS : IsScaling m c c' S)
    (hT : IsScaling m d d' T) : IsScaling m (c.tensor d) (c'.tensor d') (Prod.map S T) where
  wt_apply x := by simp [hS.wt_apply, hT.wt_apply]
  ε_apply i x := tensor_ε_eq_nsmul (hS.wt_apply x.1) (hS.ε_apply i x.1) (hT.ε_apply i x.2)
  iterate_f_apply {i x _} h := iterate_tensor_f_eq_some (hS.φ_apply i x.1) (hT.ε_apply i x.2)
    (fun _ => hS.iterate_f_apply) (fun _ => hT.iterate_f_apply) h

end Tensor

/-! ### Lists -/

section List

variable {S : B → B'} {i : ι} {l l' : List B}

/-- If `S` multiplies the weights of the entries of a list by `m`, then it multiplies the weight of
the list by `m`. -/
theorem list_wt_map_eq_nsmul (hwt : ∀ u ∈ l, c'.wt (S u) = m • c.wt u) :
    c'.list.wt (l.map S) = m • c.list.wt l := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.forall_mem_cons] at hwt
    rw [List.map_cons, list_wt_cons, list_wt_cons, hwt.1, ih hwt.2, nsmul_add]

/-- If `S` multiplies the weights and the values of `εᵢ` of the entries of a list by `m`, then it
multiplies `εᵢ` of the list by `m`. -/
theorem list_ε_map_eq_nsmul (hwt : ∀ u ∈ l, c'.wt (S u) = m • c.wt u)
    (hε : ∀ u ∈ l, c'.ε i (S u) = m • c.ε i u) :
    c'.list.ε i (l.map S) = m • c.list.ε i l := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.forall_mem_cons] at hwt hε
    rw [List.map_cons, list_ε_cons, list_ε_cons]
    exact tensor_ε_eq_nsmul hwt.1 hε.1 (ih hwt.2 hε.2)

/-- If `S` multiplies the weights and the values of `εᵢ` of the entries of a list by `m`, then it
multiplies `φᵢ` of the list by `m`. -/
theorem list_φ_map_eq_nsmul (hwt : ∀ u ∈ l, c'.wt (S u) = m • c.wt u)
    (hε : ∀ u ∈ l, c'.ε i (S u) = m • c.ε i u) :
    c'.list.φ i (l.map S) = m • c.list.φ i l :=
  φ_eq_nsmul (list_wt_map_eq_nsmul hwt) (list_ε_map_eq_nsmul hwt hε)

section Iterate

variable {E : Set B} (hwt : ∀ u ∈ E, c'.wt (S u) = m • c.wt u)
  (hε : ∀ u ∈ E, c'.ε i (S u) = m • c.ε i u)
include hwt hε

/-- **Powers of `fᵢ` on lists under a map of the entries.** Let `S` multiply weights and `εᵢ` by `m`
on a set `E`, and let `fᵢᵖᵐ (S u) = S v` whenever `u` and `v` are in `E` and `fᵢᵖ u = v`. If
`fᵢⁿ l = l'` for lists `l` and `l'` with entries in `E`, then `fᵢⁿᵐ` carries `S l` to `S l'`, where
`S` is applied to every entry. -/
theorem iterate_list_f_mul_map
    (hf : ∀ u ∈ E, ∀ v ∈ E, ∀ p : ℕ, Option.iterate (c.f i) p u = some v →
      Option.iterate (c'.f i) (p * m) (S u) = some (S v))
    (hl : ∀ u ∈ l, u ∈ E) (hl' : ∀ u ∈ l', u ∈ E)
    (h : Option.iterate (c.list.f i) n l = some l') :
    Option.iterate (c'.list.f i) (n * m) (l.map S) = some (l'.map S) := by
  have hφ (u : B) (hu : u ∈ E) : c'.φ i (S u) = m • c.φ i u := φ_eq_nsmul (hwt u hu) (hε u hu)
  induction l generalizing n l' with
  | nil =>
    cases n with
    | zero => simp_all
    | succ n => simp [Option.iterate_succ] at h
  | cons u l ih =>
    rw [iterate_list_f_cons, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, t⟩, h, rfl⟩ := h
    rw [List.forall_mem_cons] at hl hl'
    obtain ⟨a, b, rfl, ha, hb, hac, hbc⟩ := iterate_tensor_f_eq_some_iff.1 h
    have hεl := list_ε_map_eq_nsmul (i := i) (fun u hu => hwt u (hl.2 u hu))
      fun u hu => hε u (hl.2 u hu)
    rw [List.map_cons, iterate_list_f_cons, Option.map_eq_some_iff]
    refine ⟨(S v, t.map S), iterate_tensor_f_eq_some_iff.2 ⟨a * m, b * m, (add_mul a b m).symm,
      hf u hl.1 v hl'.1 a ha, ih hl.2 hl'.2 hb, ?_, ?_⟩, by simp⟩
    · refine hac.imp (fun h => by rw [h, zero_mul]) fun h => ?_
      rw [hεl, hφ u hl.1, Nat.mul_comm, Nat.cast_mul_eq_nsmul, ← nsmul_add]
      exact nsmul_le_nsmul_right h m
    · refine hbc.imp (fun h => by rw [h, zero_mul]) fun h => ?_
      rw [hεl, hφ v hl'.1]
      exact nsmul_le_nsmul_right h m

/-- **Powers of `eᵢ` on lists under a map of the entries.** Let `S` multiply weights and `εᵢ` by `m`
on a set `E`, and let `eᵢᵖᵐ (S u) = S v` whenever `u` and `v` are in `E` and `eᵢᵖ u = v`. If
`eᵢⁿ l = l'` for lists `l` and `l'` with entries in `E`, then `eᵢⁿᵐ` carries `S l` to `S l'`, where
`S` is applied to every entry. -/
theorem iterate_list_e_mul_map
    (he : ∀ u ∈ E, ∀ v ∈ E, ∀ p : ℕ, Option.iterate (c.e i) p u = some v →
      Option.iterate (c'.e i) (p * m) (S u) = some (S v))
    (hl : ∀ u ∈ l, u ∈ E) (hl' : ∀ u ∈ l', u ∈ E)
    (h : Option.iterate (c.list.e i) n l = some l') :
    Option.iterate (c'.list.e i) (n * m) (l.map S) = some (l'.map S) :=
  c'.list.iterate_e_eq_some_iff.2 (iterate_list_f_mul_map hwt hε
    (fun u hu v hv p h => c'.iterate_e_eq_some_iff.1
      (he v hv u hu p (c.iterate_e_eq_some_iff.2 h)))
    hl' hl (c.list.iterate_e_eq_some_iff.1 h))

end Iterate

/-- **Scaling maps of lists**: applying a scaling map to every entry of a list is a scaling map. -/
theorem IsScaling.list (hS : IsScaling m c c' S) : IsScaling m c.list c'.list (List.map S) where
  wt_apply _ := list_wt_map_eq_nsmul fun u _ => hS.wt_apply u
  ε_apply i _ := list_ε_map_eq_nsmul (fun u _ => hS.wt_apply u) fun u _ => hS.ε_apply i u
  iterate_f_apply {i _ _} h := by
    simpa using iterate_list_f_mul_map (E := Set.univ) (n := 1) (fun u _ => hS.wt_apply u)
      (fun u _ => hS.ε_apply i u) (fun _ _ _ _ _ => hS.iterate_f_mul_apply)
      (fun u _ => Set.mem_univ u) (fun u _ => Set.mem_univ u) (by simpa using h)

end List

/-- **Concatenation is a scaling map of factor `1`** if the functions `εᵢ` have no negative values
on the crystal, as in an upper seminormal crystal. That it is strict is
`TauCeti.KashiwaraCrystal.list_e_flatten_of_nonneg` and
`TauCeti.KashiwaraCrystal.list_f_flatten_of_nonneg`. -/
theorem isScaling_flatten_of_nonneg (h : ∀ i x, 0 ≤ c.ε i x) :
    IsScaling 1 c.list.list c.list List.flatten where
  wt_apply L := by rw [list_wt_flatten, one_nsmul]
  ε_apply i L := by rw [list_ε_flatten_of_nonneg (h i), one_nsmul]
  iterate_f_apply {i _ _} hL := by
    rw [Option.iterate_one, list_f_flatten_of_nonneg (h i), hL, Option.map_some]

/-- In a seminormal crystal, concatenation is a scaling map of factor `1`. -/
theorem IsSeminormal.isScaling_flatten (hc : c.IsSeminormal) :
    IsScaling 1 c.list.list c.list List.flatten :=
  isScaling_flatten_of_nonneg hc.zero_le_ε

end KashiwaraCrystal

/-! ### Normal crystals -/

/-- A similarity morphism of normal crystals is a scaling map of the associated Kashiwara
crystals. -/
theorem NormalCrystal.SimilarityHom.isScaling {κ : Type*} {D : CartanDatum ι X Y}
    {P : RootDatum κ X Y} {b : P.Base} {c : NormalCrystal P b B} {d : NormalCrystal P b B'}
    (ψ : SimilarityHom m c d) (σ : D.BaseEquiv b) :
    KashiwaraCrystal.IsScaling m (c.toKashiwaraCrystal σ) (d.toKashiwaraCrystal σ) ψ where
  wt_apply x := by simp
  ε_apply i x := by simp [← WithBot.coe_nsmul]
  iterate_f_apply {i x y} h := by
    have hf : (d.toKashiwaraCrystal σ).f i = d.f (σ i) :=
      funext (d.toKashiwaraCrystal_f σ i)
    rw [toKashiwaraCrystal_f] at h
    rw [hf, ← fIter_eq_iterate, ψ.fIter_self, h, Option.map_some]

end TauCeti
