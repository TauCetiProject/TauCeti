/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Tuple.NatAntidiagonal
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Polynomial

/-!
# Polynomial interpolation on a simplex lattice

A polynomial of total degree at most `k` in finitely many variables is determined by
its values at the points indexed by nonnegative exponent vectors of degree at most
`k`. The coordinates may be taken from arbitrary sequences, provided the first
`k + 1` entries of each sequence are distinct.

This is the algebraic unisolvence argument for Lagrange interpolation on a simplex:
a monomial of highest total degree supplies a Cartesian subgrid of the simplex
lattice, to which the combinatorial Nullstellensatz applies. Counting the nodes
using the monomial basis of bounded-degree polynomials then gives existence as well
as uniqueness of interpolation.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021: Proposition 7.12 (source of the unisolvence statement; the proof here does not follow
  their factorization argument but applies the combinatorial Nullstellensatz on a subgrid).
* N. Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing
  **8** (1999), 7–29, Theorem 2 (via Mathlib's combinatorial Nullstellensatz).
-/

public section

open Finset Function

namespace MvPolynomial

variable {σ K : Type*} [Finite σ]

/-- A nonzero polynomial of total degree at most `k` takes a nonzero value at a
node of the simplex lattice. The coordinates of a node indexed by `s` are
`a i (s i)`, where each coordinate sequence is injective up to index `k`. -/
theorem exists_eval_ne_zero_on_simplex_lattice [CommRing K] [IsDomain K]
    {k : ℕ} (a : σ → ℕ → K) (ha : ∀ i, Set.InjOn (a i) (Set.Iic k))
    {p : MvPolynomial σ K} (hp : p ≠ 0) (hk : p.totalDegree ≤ k) :
    ∃ s : σ →₀ ℕ, s.degree ≤ k ∧ eval (fun i ↦ a i (s i)) p ≠ 0 := by
  classical
  let := Fintype.ofFinite σ
  obtain ⟨t, ht, htot⟩ : ∃ t ∈ p.support, p.totalDegree = t.degree :=
    p.support.exists_mem_eq_sup (support_nonempty.2 hp) Finsupp.degree
  let S (i : σ) := (Finset.range (t i + 1)).image (a i)
  have ht' (i : σ) : t i ≤ k := (Finsupp.le_degree i t).trans (htot ▸ hk)
  have hS (i : σ) : t i < (S i).card := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    · exact Nat.lt_succ_self _
    · exact (ha i).mono fun x hx ↦
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)).trans (ht' i)
  obtain ⟨x, hx, hp'⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero p t
    (mem_support_iff.mp ht) htot S hS
  choose b hb hbx using fun i ↦ Finset.mem_image.mp (hx i)
  let s : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm b
  have hs (i : σ) : s i ≤ t i := by
    simpa [s, Nat.lt_succ_iff] using Finset.mem_range.mp (hb i)
  refine ⟨s, ?_, ?_⟩
  · exact (Finsupp.degree_mono hs).trans (htot ▸ hk)
  · have heq : (fun i ↦ a i (s i)) = x := by
      funext i
      simpa [s] using hbx i
    rwa [heq]

/-- Evaluation on the simplex lattice is a bijection between polynomials of total degree
at most `k` and scalar data indexed by the exponent vectors of degree at most `k`. -/
theorem eval_simplex_lattice_bijective [Field K] (k : ℕ)
    (a : σ → ℕ → K) (ha : ∀ i, Set.InjOn (a i) (Set.Iic k)) :
    Bijective (fun p : restrictTotalDegree σ K k ↦
      fun s : {s : σ →₀ ℕ // s.degree ≤ k} ↦ eval (fun i ↦ a i (s.val i)) p.val) := by
  classical
  let := Fintype.ofFinite σ
  let e : restrictTotalDegree σ K k →ₗ[K] ({s : σ →₀ ℕ // s.degree ≤ k} → K) :=
    (LinearMap.funLeft K K fun s : {s : σ →₀ ℕ // s.degree ≤ k} ↦
      fun i ↦ a i (s.val i)).comp ((evalₗ K σ).comp (restrictTotalDegree σ K k).subtype)
  have he_apply : ⇑e = fun p s ↦ eval (fun i ↦ a i (s.val i)) p.val := by
    ext p s
    simp [e, LinearMap.funLeft_apply]
  have he : Injective e := by
    rw [← LinearMap.ker_eq_bot]
    refine LinearMap.ker_eq_bot'.mpr fun p hp ↦ ?_
    by_contra hn
    have hp' : p.val ≠ 0 := fun h ↦ hn (Subtype.ext h)
    obtain ⟨s, hs, hne⟩ := exists_eval_ne_zero_on_simplex_lattice a ha hp'
      ((mem_restrictTotalDegree σ k p.val).mp p.property)
    exact hne (by simpa [he_apply] using congrFun hp ⟨s, hs⟩)
  have hd : Module.finrank K (restrictTotalDegree σ K k) =
      Module.finrank K ({s : σ →₀ ℕ // s.degree ≤ k} → K) := by
    rw [Module.finrank_eq_card_basis (basisRestrictTotalDegree σ K k),
      Module.finrank_fintype_fun_eq_card]
  rw [← he_apply]
  exact ⟨he, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp he⟩

/-- Evaluation at the normalized lattice nodes of the reference simplex is bijective.
A node is indexed by a tuple of length `d + 1` summing to `k`; its coordinates
are the last `d` entries divided by `k`. At degree zero this evaluates constants
at the origin (the unique node). -/
theorem eval_antidiagonalTuple_bijective [Field K] [CharZero K] (d k : ℕ) :
    Bijective (fun p : restrictTotalDegree (Fin d) K k ↦
      fun α : Finset.Nat.antidiagonalTuple (d + 1) k ↦
        eval (fun i ↦ (α.val i.succ : K) / k) p.val) := by
  have ha (_ : Fin d) : Set.InjOn (fun n : ℕ ↦ (n : K) / k) (Set.Iic k) := by
    intro x hx y hy hxy
    by_cases hk : k = 0
    · simp [hk] at hx hy
      omega
    · exact Nat.cast_injective ((div_left_inj₀ (Nat.cast_ne_zero.mpr hk)).mp hxy)
  have h := eval_simplex_lattice_bijective k (fun _ : Fin d ↦ fun n : ℕ ↦ (n : K) / k) ha
  convert (Equiv.arrowCongr (Finset.Nat.antidiagonalTupleEquivDegreeLE d k).symm
    (Equiv.refl K)).bijective.comp h using 1
  ext p α
  simp

end MvPolynomial
