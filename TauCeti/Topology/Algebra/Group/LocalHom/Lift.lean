/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.UnitInterval

/-!
# Homotopy invariance of lifts along a local homomorphism

Let `G` be a topological group, let `W` be a neighbourhood of the identity, and let `f : G → L` be a
map into a group, without topology, which is a *local homomorphism on `W`*: `f (g h) = f g * f h`
whenever `g`, `h` and `g h` lie in `W`. A function `e : [0, 1] → L` *lifts* a path `p` in `G` along
`f` when `e y = f (p y * (p x)⁻¹) * e x` for all `x` and `y` close to each other. This file proves
the principle of monodromy: lifts starting at `1` of two paths which are homotopic with fixed ends
have the same end (`TauCeti.eq_of_homotopic_of_eventually_eq_map_mul_inv_mul`).

The typical `L` is a group of classes of nice paths in `G`, such as the smooth ones in a group of
diffeomorphisms, where `f g` is the class of a short path from `1` to `g` and `e x` is the class of
the initial part of the path up to the time `x`. The theorem then says that nice paths which are
homotopic through arbitrary paths have the same class.

## References

* C. Chevalley, *Theory of Lie groups I*, Princeton University Press (1946), Chapter II, § VII
  (the principle of monodromy).
-/

public section

open Set Filter Topology unitInterval

namespace TauCeti

variable {G L : Type*} [Group G] [Group L]

/-- The ordered product `f (u j * (u (j - 1))⁻¹) * ⋯ * f (u 1 * (u 0)⁻¹)` of the images of the
successive increments of a sequence `u` in a group. -/
private def incrementProd (f : G → L) (u : ℕ → G) : ℕ → L
  | 0 => 1
  | j + 1 => f (u (j + 1) * (u j)⁻¹) * incrementProd f u j

/-- A sequence in `L` which starts at `1` and changes by the images of the increments of `u`
consists of the products of these images. -/
private theorem incrementProd_eq {f : G → L} {u : ℕ → G} {e : ℕ → L} (h₀ : e 0 = 1)
    (he : ∀ j, e (j + 1) = f (u (j + 1) * (u j)⁻¹) * e j) (j : ℕ) :
    incrementProd f u j = e j := by
  induction j with
  | zero => rw [h₀, incrementProd]
  | succ j ih => rw [incrementProd, ih, he]

/-- For a local homomorphism `f` on `W`, the products of the increments of two sequences with the
same initial term, whose nearby terms differ by elements of `W`, differ by the image of the quotient
of their last terms. -/
private theorem incrementProd_eq_mul {W : Set G} {f : G → L}
    (hf : ∀ g ∈ W, ∀ h ∈ W, g * h ∈ W → f (g * h) = f g * f h) {u v : ℕ → G}
    (h1 : (1 : G) ∈ W) (h0 : u 0 = v 0) (huu : ∀ j, u (j + 1) * (u j)⁻¹ ∈ W)
    (hvv : ∀ j, v (j + 1) * (v j)⁻¹ ∈ W) (hvu : ∀ j, v j * (u j)⁻¹ ∈ W)
    (hvu' : ∀ j, v (j + 1) * (u j)⁻¹ ∈ W) (j : ℕ) :
    incrementProd f v j = f (v j * (u j)⁻¹) * incrementProd f u j := by
  induction j with
  | zero =>
    have hf1 : f 1 = 1 := by simpa using hf 1 h1 1 h1 (by simpa using h1)
    simp [incrementProd, h0, hf1]
  | succ j ih =>
    -- Both sides factor the increment from `u j` to `v (j + 1)`, through `v j` or `u (j + 1)`.
    have h₁ : f (v (j + 1) * (u j)⁻¹) = f (v (j + 1) * (v j)⁻¹) * f (v j * (u j)⁻¹) := by
      simpa using hf _ (hvv j) _ (hvu j) (by simpa using hvu' j)
    have h₂ : f (v (j + 1) * (u j)⁻¹) =
        f (v (j + 1) * (u (j + 1))⁻¹) * f (u (j + 1) * (u j)⁻¹) := by
      simpa using hf _ (hvu (j + 1)) _ (huu j) (by simpa using hvu' j)
    rw [incrementProd, incrementProd, ih, ← mul_assoc, ← h₁, h₂, mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every point of the square has a neighbourhood in which the values of a homotopy `F` from `p` to
`q` differ by elements of `W`, and the lifts `e` of `p` and `e'` of `q` satisfy their equation. -/
private theorem exists_isOpen_forall_mul_inv_mem {W : Set G} (hW : W ∈ 𝓝 1) {f : G → L} {a b : G}
    {p q : Path a b} (F : p.Homotopy q) {e e' : I → L}
    (he : ∀ t, ∀ᶠ x : I × I in 𝓝 (t, t), e x.2 = f (p x.2 * (p x.1)⁻¹) * e x.1)
    (he' : ∀ t, ∀ᶠ x : I × I in 𝓝 (t, t), e' x.2 = f (q x.2 * (q x.1)⁻¹) * e' x.1) (z : I × I) :
    ∃ O : Set (I × I), IsOpen O ∧ z ∈ O ∧ ∀ x ∈ O, ∀ y ∈ O,
      F y * (F x)⁻¹ ∈ W ∧ e y.2 = f (p y.2 * (p x.2)⁻¹) * e x.2 ∧
        e' y.2 = f (q y.2 * (q x.2)⁻¹) * e' x.2 := by
  have hF : ∀ᶠ x : (I × I) × (I × I) in 𝓝 (z, z), F x.2 * (F x.1)⁻¹ ∈ W :=
    (show Continuous fun x : (I × I) × (I × I) ↦ F x.2 * (F x.1)⁻¹ by fun_prop).continuousAt
      |>.preimage_mem_nhds (by simpa using hW)
  have hsnd : Tendsto (fun x : (I × I) × (I × I) ↦ (x.1.2, x.2.2)) (𝓝 (z, z)) (𝓝 (z.2, z.2)) :=
    Continuous.tendsto (by fun_prop) (z, z)
  obtain ⟨O, O', hO, hzO, hO', hzO', hsub⟩ := mem_nhds_prod_iff'.1
    (hF.and ((hsnd.eventually (he z.2)).and (hsnd.eventually (he' z.2))))
  exact ⟨O ∩ O', hO.inter hO', ⟨hzO, hzO'⟩, fun x hx y hy ↦ hsub (mk_mem_prod hx.1 hy.2)⟩

/-- **The principle of monodromy.** Let `f : G → L` be a map from a topological group to a group
with `f (g * h) = f g * f h` whenever `g`, `h` and `g * h` lie in a neighbourhood `W` of the
identity. Let `p` and `q` be paths in `G` from `a` to `b`, homotopic with fixed ends, and let
`e, e' : [0, 1] → L` be functions with value `1` at `0` such that `e y = f (p y * (p x)⁻¹) * e x`
and `e' y = f (q y * (q x)⁻¹) * e' x` for all `x` and `y` near each point of `[0, 1]`. Then
`e 1 = e' 1`. -/
theorem eq_of_homotopic_of_eventually_eq_map_mul_inv_mul {W : Set G} (hW : W ∈ 𝓝 1) {f : G → L}
    (hf : ∀ g ∈ W, ∀ h ∈ W, g * h ∈ W → f (g * h) = f g * f h) {a b : G} {p q : Path a b}
    (hpq : p.Homotopic q) {e e' : I → L} (he₀ : e 0 = 1) (he'₀ : e' 0 = 1)
    (he : ∀ t, ∀ᶠ x : I × I in 𝓝 (t, t), e x.2 = f (p x.2 * (p x.1)⁻¹) * e x.1)
    (he' : ∀ t, ∀ᶠ x : I × I in 𝓝 (t, t), e' x.2 = f (q x.2 * (q x.1)⁻¹) * e' x.1) :
    e 1 = e' 1 := by
  obtain ⟨F⟩ := hpq
  choose O hO hzO hOW using exists_isOpen_forall_mul_inv_mem hW F he he'
  -- Cut the square into small blocks.
  obtain ⟨t, ht₀, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    hO fun z _ ↦ mem_iUnion.2 ⟨z, hzO z⟩
  have hblock (i j : ℕ) {x y : I × I} (hx : x ∈ Icc (t i) (t (i + 1)) ×ˢ Icc (t j) (t (j + 1)))
      (hy : y ∈ Icc (t i) (t (i + 1)) ×ˢ Icc (t j) (t (j + 1))) :=
    let ⟨z, hz⟩ := ht i j
    hOW z x (hz hx) y (hz hy)
  have hl (i : ℕ) : t i ∈ Icc (t i) (t (i + 1)) := ⟨le_rfl, htm i.le_succ⟩
  have hr (i : ℕ) : t (i + 1) ∈ Icc (t i) (t (i + 1)) := ⟨htm i.le_succ, le_rfl⟩
  have h1 : (1 : G) ∈ W := mem_of_mem_nhds hW
  -- The product of the increments along the row `s = t i` does not depend on `i`.
  have hrow (i : ℕ) : incrementProd f (fun j ↦ F (t i, t j)) n =
      incrementProd f (fun j ↦ F (0, t j)) n := by
    induction i with
    | zero => rw [ht₀]
    | succ i ih =>
      have hf1 : f 1 = 1 := by simpa using hf 1 h1 1 h1 (by simpa using h1)
      rw [← ih, incrementProd_eq_mul hf (u := fun j ↦ F (t i, t j)) h1 (by simp [ht₀])
        (fun j ↦ (hblock i j ⟨hl i, hl j⟩ ⟨hl i, hr j⟩).1)
        (fun j ↦ (hblock i j ⟨hr i, hl j⟩ ⟨hr i, hr j⟩).1)
        (fun j ↦ (hblock i j ⟨hl i, hl j⟩ ⟨hr i, hl j⟩).1)
        fun j ↦ (hblock i j ⟨hl i, hl j⟩ ⟨hr i, hr j⟩).1]
      simp [hn n le_rfl, hf1]
  -- Along the rows `s = 0` and `s = 1` these products are the values of the two lifts.
  have hrow₀ := incrementProd_eq (f := f) (u := fun j ↦ F (0, t j)) (e := fun j ↦ e (t j))
    (by rw [ht₀, he₀]) (fun j ↦ by
      simpa using (hblock 0 j (x := (t 0, t j)) (y := (t 0, t (j + 1))) ⟨hl 0, hl j⟩
        ⟨hl 0, hr j⟩).2.1) n
  have hrow₁ := incrementProd_eq (f := f) (u := fun j ↦ F (1, t j)) (e := fun j ↦ e' (t j))
    (by rw [ht₀, he'₀]) (fun j ↦ by
      simpa using (hblock 0 j (x := (t 0, t j)) (y := (t 0, t (j + 1))) ⟨hl 0, hl j⟩
        ⟨hl 0, hr j⟩).2.2) n
  rw [← hn n le_rfl, ← hrow₀, ← hrow₁, ← hrow n, hn n le_rfl]

end TauCeti
