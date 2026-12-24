/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Fischer.Basic
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Orthogonal complements for the Fischer pairing in bounded degree

The polynomials of total degree at most `j` form a submodule `MvPolynomial.polyDegreeLE K j`,
indexed by an integer `j` so that degree bounds can be lowered without truncation; for `j : ℕ` it
is Mathlib's `MvPolynomial.restrictTotalDegree σ K j`, and for `j < 0` it is `⊥`.

Over `K = ℝ` or `ℂ`, for a submodule `G` of polynomials, `MvPolynomial.orthogonalDegreeLE j G`
is the space of polynomials of degree at most `j` that are orthogonal, for the real Fischer
pairing `MvPolynomial.fischerRe`, to the elements of `G` of degree at most `j`. It meets `G` only
in `0`, and it is nonzero as soon as `G` misses a polynomial of degree at most `j` and there are
finitely many variables. Two general steps of Fischer's argument are stated for abstract
operators:

* an operator that preserves degrees and is adjoint to an operator mapping `N` into `G` maps the
  orthogonal complement of `G` into that of `N`;
* an operator `D` adjoint to multiplication by a polynomial `r` kills every `P` in the orthogonal
  complement of `G` for which `r * D P` lies in `G` and has degree at most `j`.

## Main definitions

* `MvPolynomial.polyDegreeLE K j`: the polynomials of total degree at most `j : ℤ`.
* `MvPolynomial.orthogonalDegreeLE j G`: the orthogonal complement of `G` in degree at most `j`.

## Main results

* `MvPolynomial.polyDegreeLE_natCast`, `MvPolynomial.mem_polyDegreeLE_natCast`: the comparison
  with `restrictTotalDegree` and `totalDegree`.
* `MvPolynomial.orthogonalDegreeLE_ne_bot`: for finitely many variables, if `G` misses a
  polynomial of degree at most `j`, the orthogonal complement in degree at most `j` is not zero.
* `MvPolynomial.eq_zero_of_mem_orthogonalDegreeLE`: the complement meets `G` only in `0`.
* `MvPolynomial.mapsTo_orthogonalDegreeLE`: adjoint operators and orthogonal complements.
* `MvPolynomial.apply_eq_zero_of_mem_orthogonalDegreeLE`: the inductive step of Fischer's
  argument.

## References

* E. Fischer, *Über die Differentiationsprozesse der Algebra*, J. Reine Angew. Math. 148 (1918),
  1--78.
* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.

## Attribution

Adapted from `New.Fischer.polyDegreeLE`, `New.Fischer.perpInDegree`,
`New.Fischer.eq_zero_of_mem_perpInDegree` and `New.Fischer.mapsTo_perpInDegree` in
`src/Lib/DiscreteSeries/Theta/FockDualPair.lean`, and `New.Fischer.perpInDegree_ne_bot` in
`src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0). There
the pairing is the Fischer inner product of a Hilbert space structure; here it is the real
Fischer pairing, and the orthogonal complement in degree at most `j` is shown to be nonzero with
Mathlib's orthogonal complements for reflexive bilinear forms.
-/

public section

noncomputable section

namespace MvPolynomial

open Finset

variable {σ K : Type*}

/-! ### Polynomials of bounded degree -/

section CommRing

variable [CommRing K]

variable (K) in
/-- The polynomials of total degree at most `j`, for an integer `j`. -/
def polyDegreeLE (j : ℤ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {d : σ →₀ ℕ | (d.degree : ℤ) ≤ j}

theorem mem_polyDegreeLE {j : ℤ} {P : MvPolynomial σ K} :
    P ∈ polyDegreeLE K j ↔ ∀ d ∈ P.support, (d.degree : ℤ) ≤ j := by
  simp [polyDegreeLE, mem_restrictSupport_iff, Set.subset_def]

/-- For a natural number `n`, `polyDegreeLE K n` is `restrictTotalDegree σ K n`. -/
theorem polyDegreeLE_natCast (n : ℕ) :
    polyDegreeLE (σ := σ) K n = restrictTotalDegree σ K n := by
  ext P
  rw [mem_polyDegreeLE, mem_restrictTotalDegree, totalDegree, Finset.sup_le_iff]
  refine forall₂_congr fun d _ ↦ ?_
  rw [Finsupp.sum, ← Finsupp.degree_apply, Nat.cast_le]

@[simp]
theorem mem_polyDegreeLE_natCast {n : ℕ} {P : MvPolynomial σ K} :
    P ∈ polyDegreeLE K n ↔ P.totalDegree ≤ n := by
  rw [polyDegreeLE_natCast, mem_restrictTotalDegree]

/-- Every polynomial has degree at most its total degree. -/
theorem mem_polyDegreeLE_totalDegree (P : MvPolynomial σ K) :
    P ∈ polyDegreeLE K P.totalDegree :=
  mem_polyDegreeLE_natCast.2 le_rfl

theorem polyDegreeLE_mono {j k : ℤ} (h : j ≤ k) :
    polyDegreeLE (σ := σ) K j ≤ polyDegreeLE K k :=
  restrictSupport_mono K fun _ (hd : _ ≤ j) ↦ hd.trans h

/-- There are no nonzero polynomials of negative degree. -/
theorem polyDegreeLE_eq_bot {j : ℤ} (hj : j < 0) : polyDegreeLE (σ := σ) K j = ⊥ := by
  refine eq_bot_iff.2 fun P hP ↦ (Submodule.mem_bot K).2 ?_
  ext d
  by_contra hd
  have := mem_polyDegreeLE.1 hP d (mem_support_iff.2 (Ne.symm hd ∘ Eq.symm))
  omega

instance [Finite σ] [IsNoetherianRing K] {j : ℤ} :
    Module.Finite K (polyDegreeLE (σ := σ) K j) := by
  have h := polyDegreeLE_mono (σ := σ) (K := K) (Int.self_le_toNat j)
  rw [polyDegreeLE_natCast] at h
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- Multiplication by a variable raises the bound on the degree by one. -/
theorem X_mul_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial σ K}
    (hP : P ∈ polyDegreeLE K j) (i : σ) : X i * P ∈ polyDegreeLE K (j + 1) := by
  rw [mem_polyDegreeLE] at hP ⊢
  intro d hd
  obtain ⟨e, he, rfl⟩ : ∃ e ∈ P.support, d = Finsupp.single i 1 + e := by
    have := support_X_mul (R := K) i P ▸ hd
    simpa [Finset.mem_map, eq_comm, add_comm] using this
  have := hP e he
  simp only [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one]
  omega

/-- A partial derivative lowers the bound on the degree by one. -/
theorem pderiv_mem_polyDegreeLE {j : ℤ} {P : MvPolynomial σ K}
    (hP : P ∈ polyDegreeLE K j) (i : σ) : pderiv i P ∈ polyDegreeLE K (j - 1) := by
  rw [mem_polyDegreeLE] at hP ⊢
  intro d hd
  have hd' : d + Finsupp.single i 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at hd
    rw [mem_support_iff]
    intro h
    exact hd (by simp [h])
  have := hP _ hd'
  simp only [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one] at this
  omega

end CommRing

/-! ### Orthogonal complements in bounded degree -/

variable [RCLike K]

/-- The polynomials of degree at most `j` that are orthogonal, for the Fischer pairing, to the
elements of `G` of degree at most `j`. -/
def orthogonalDegreeLE (j : ℤ) (G : Submodule K (MvPolynomial σ K)) :
    Submodule K (MvPolynomial σ K) where
  carrier := {P | P ∈ polyDegreeLE K j ∧ ∀ Q ∈ polyDegreeLE K j ⊓ G, fischerRe Q P = 0}
  add_mem' {P P'} hP hP' := ⟨add_mem hP.1 hP'.1, fun Q hQ ↦ by
    rw [map_add, hP.2 Q hQ, hP'.2 Q hQ, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun Q _ ↦ map_zero _⟩
  smul_mem' c P hP := ⟨Submodule.smul_mem _ c hP.1, fun Q hQ ↦ by
    rw [fischerRe_smul_right]
    exact hP.2 _ (Submodule.smul_mem _ _ hQ)⟩

theorem mem_orthogonalDegreeLE {j : ℤ} {G : Submodule K (MvPolynomial σ K)}
    {P : MvPolynomial σ K} : P ∈ orthogonalDegreeLE j G ↔
      P ∈ polyDegreeLE K j ∧ ∀ Q ∈ polyDegreeLE K j ⊓ G, fischerRe Q P = 0 :=
  Iff.rfl

/-- A polynomial in `G` that is orthogonal to `G` in degree at most `j` is zero. -/
theorem eq_zero_of_mem_orthogonalDegreeLE {j : ℤ} {G : Submodule K (MvPolynomial σ K)}
    {P : MvPolynomial σ K} (hP : P ∈ orthogonalDegreeLE j G) (hG : P ∈ G) : P = 0 :=
  fischerRe_self_eq_zero.1 (hP.2 P ⟨hP.1, hG⟩)

/-- For finitely many variables, if `G` does not contain all polynomials of degree at most `j`,
then some nonzero polynomial of degree at most `j` is orthogonal to those in `G`. -/
theorem orthogonalDegreeLE_ne_bot [Finite σ] {j : ℤ} {G : Submodule K (MvPolynomial σ K)}
    (hj : ¬ polyDegreeLE K j ≤ G) : orthogonalDegreeLE j G ≠ ⊥ := by
  intro hbot
  -- the real Fischer pairing on the polynomials of degree at most `j`, and the part of `G`
  set V := (polyDegreeLE (σ := σ) K j).restrictScalars ℝ
  have : FiniteDimensional ℝ V :=
    Module.Finite.iff_fg.2 (Module.Finite.iff_fg.1 inferInstance).restrictScalars
  set B : LinearMap.BilinForm ℝ V := fischerRe.restrict V
  set W : Submodule ℝ V := (G.restrictScalars ℝ).comap V.subtype
  have hrefl : B.IsRefl := fun P Q h ↦ by
    simpa [B, fischerRe_comm (P : MvPolynomial σ K)] using h
  have hrefl' : (B.restrict W).IsRefl := fun P Q h ↦ hrefl _ _ h
  have hsep (P : W) (hP : ∀ Q : W, B.restrict W P Q = 0) : P = 0 := by
    have h := hP P
    simp only [B, LinearMap.BilinForm.restrict_apply] at h
    exact Subtype.ext (Subtype.ext (fischerRe_self_eq_zero.1 h))
  have hnd : (B.restrict W).Nondegenerate :=
    ⟨hsep, fun P hP ↦ hsep P fun Q ↦ hrefl' _ _ (hP Q)⟩
  have horth : B.orthogonal W = ⊥ := by
    refine eq_bot_iff.2 fun P hP ↦ ?_
    have hmem : (P : MvPolynomial σ K) ∈ orthogonalDegreeLE j G :=
      ⟨P.property, fun Q hQ ↦ hP ⟨Q, hQ.1⟩ hQ.2⟩
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℝ).2 (Subtype.ext ((Submodule.mem_bot K).1 hmem))
  have hW := LinearMap.BilinForm.eq_top_of_restrict_nondegenerate_of_orthogonal_eq_bot hrefl hnd
    horth
  exact hj fun P hP ↦ by
    have : (⟨P, hP⟩ : V) ∈ W := hW ▸ Submodule.mem_top
    exact this

/-- Let `T` and `T'` preserve the polynomials of degree at most `j`, with `T'` adjoint to `T` for
the Fischer pairing. If `T'` maps `N` into `G`, then `T` maps the orthogonal complement of `G` in
degree at most `j` into that of `N`. -/
theorem mapsTo_orthogonalDegreeLE {j : ℤ} {N G : Submodule K (MvPolynomial σ K)}
    {T T' : MvPolynomial σ K → MvPolynomial σ K}
    (hT : ∀ P ∈ polyDegreeLE K j, T P ∈ polyDegreeLE K j)
    (hT' : ∀ P ∈ polyDegreeLE K j, T' P ∈ polyDegreeLE K j)
    (hadj : ∀ Q P, fischerRe (T' Q) P = fischerRe Q (T P)) (hN : ∀ Q ∈ N, T' Q ∈ G) :
    Set.MapsTo T (orthogonalDegreeLE j G) (orthogonalDegreeLE j N) :=
  fun _ hP ↦ ⟨hT _ hP.1, fun Q hQ ↦ by
    rw [← hadj]
    exact hP.2 _ ⟨hT' _ hQ.1, hN Q hQ.2⟩⟩

/-- **The inductive step of Fischer's argument.** Let `D` be adjoint at `P`, for the Fischer
pairing, to multiplication by a polynomial `r`. If `P` is orthogonal to `G` in degree at most `j`
and `r * D P` lies in `G` and has degree at most `j`, then `D P = 0`. -/
theorem apply_eq_zero_of_mem_orthogonalDegreeLE {j : ℤ} {G : Submodule K (MvPolynomial σ K)}
    {D : MvPolynomial σ K → MvPolynomial σ K} {r P : MvPolynomial σ K}
    (hadj : ∀ Q, fischerRe Q (D P) = fischerRe (r * Q) P) (hP : P ∈ orthogonalDegreeLE j G)
    (hdeg : r * D P ∈ polyDegreeLE K j) (hG : r * D P ∈ G) : D P = 0 := by
  have h := hP.2 _ ⟨hdeg, hG⟩
  rwa [← hadj, fischerRe_self_eq_zero] at h

end MvPolynomial
