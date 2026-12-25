/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.List
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Normal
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
is not defined either, since then `φᵢ (S x) = m φᵢ x = 0`.

For normal crystals over a root datum the corresponding notion is
`TauCeti.NormalCrystal.SimilarityHom`. These are scaling maps of the associated Kashiwara crystals.

## Main definitions

* `TauCeti.KashiwaraCrystal.IsScaling`: scaling maps.

## Main results

* `TauCeti.KashiwaraCrystal.IsScaling.φ_apply`,
  `TauCeti.KashiwaraCrystal.IsScaling.iterate_e_apply`: a scaling map also multiplies `φᵢ` by `m`,
  and `eᵢᵐ (S x) = S (eᵢ x)` whenever `eᵢ x` is defined.
* `TauCeti.KashiwaraCrystal.IsScaling.comp`: the composition of scaling maps.
* `TauCeti.KashiwaraCrystal.IsScaling.tensor`: the product of scaling maps on a tensor product.
* `TauCeti.KashiwaraCrystal.IsScaling.list`: a scaling map applied to the entries of a list.
* `TauCeti.KashiwaraCrystal.IsSeminormal.isScaling_flatten`: concatenation of a list of lists is a
  scaling map of factor `1`.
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

namespace IsScaling

variable {S : B → B'} {T : B' → B''}

/-- A scaling map multiplies `φᵢ` by its factor. -/
theorem φ_apply (hS : IsScaling m c c' S) (i : ι) (x : B) : c'.φ i (S x) = m • c.φ i x := by
  rw [c'.φ_eq_ε_add, c.φ_eq_ε_add, hS.wt_apply, hS.ε_apply, nsmul_add, map_nsmul,
    LinearMap.smul_apply, WithBot.coe_nsmul]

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

private theorem tensor_ε_eq_nsmul {x' : B'} {y' : B₂} (hwt : c'.wt x' = m • c.wt x)
    (hx : c'.ε i x' = m • c.ε i x) (hy : d'.ε i y' = m • d.ε i y) :
    (c'.tensor d').ε i (x', y') = m • (c.tensor d).ε i (x, y) := by
  simp only [tensor_ε, hx, hy, hwt]
  rw [(nsmul_right_mono m).map_max, nsmul_add, ← WithBot.coe_nsmul, smul_neg, map_nsmul,
    LinearMap.smul_apply]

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
    rw [hx, hy, ← nsmul_one, ← nsmul_add]
    exact nsmul_le_nsmul_right (WithBot.add_one_le_of_lt hxy) m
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

/-- **Scaling maps of lists**: applying a scaling map to every entry of a list is a scaling map. -/
theorem IsScaling.list {S : B → B'} (hS : IsScaling m c c' S) :
    IsScaling m c.list c'.list (List.map S) := by
  have hε (i : ι) (l : List B) : c'.list.ε i (l.map S) = m • c.list.ε i l := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons, list_ε_cons, list_ε_cons]
      exact tensor_ε_eq_nsmul (hS.wt_apply x) (hS.ε_apply i x) ih
  refine ⟨fun l => ?_, hε, fun {i l l'} h => ?_⟩
  · induction l with
    | nil => simp
    | cons x l ih => simp [hS.wt_apply, ih]
  · induction l generalizing l' with
    | nil => simp at h
    | cons x l ih =>
      rw [list_f_cons, Option.map_eq_some_iff] at h
      obtain ⟨z, hz, rfl⟩ := h
      rw [List.map_cons, iterate_list_f_cons, iterate_tensor_f_eq_some (hS.φ_apply i x) (hε i l)
        (fun _ => hS.iterate_f_apply) (fun _ => ih) hz, Option.map_some, List.map_cons]

/-- **Concatenation is strict**: in a seminormal crystal, the concatenation of a list of lists
preserves weights and string functions and commutes with the lowering operators where these are
defined. -/
theorem IsSeminormal.isScaling_flatten (hc : c.IsSeminormal) :
    IsScaling 1 c.list.list c.list List.flatten := by
  have hε (i : ι) (L : List (List B)) : c.list.ε i L.flatten = c.list.list.ε i L := by
    induction L with
    | nil => simp
    | cons l L ih => rw [List.flatten_cons, hc.list_ε_append, list_ε_cons, tensor_ε, tensor_ε, ih]
  have hf (i : ι) (L : List (List B)) :
      c.list.f i L.flatten = (c.list.list.f i L).map List.flatten := by
    induction L with
    | nil => simp
    | cons l L ih =>
      rw [List.flatten_cons, hc.list_f_append, list_f_cons, tensor_f, tensor_f, hε, ih]
      split_ifs <;> simp [Option.map_map, Function.comp_def]
  refine ⟨fun L => ?_, fun i L => by rw [hε, one_nsmul], fun {i L L'} h => ?_⟩
  · rw [one_nsmul]
    induction L with
    | nil => simp
    | cons l L ih => rw [List.flatten_cons, list_wt_append, list_wt_cons, ih]
  · rw [Option.iterate_one, hf, h, Option.map_some]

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
