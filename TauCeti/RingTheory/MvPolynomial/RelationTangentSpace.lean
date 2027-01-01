/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.RingTheory.MvPolynomial.Size
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.MvPolynomial.TrivSqZeroExt

/-!
# Tangent spaces to the relations of bounded size

Let `y : σ → R` be a point with finitely many coordinates in a commutative ring, `S ⊆ R` a set of
allowed constants and `g` a natural number. The tangent space `𝒯_g(y; S)` is the set of vectors
`u : σ → R` with `∑ i, ∂P/∂X_i (y) * u i = 0` for every relation `P` of size at most `g` over `S`
of `y` (`TauCeti.IsRelationOfSize`). It is the kernel of the Jacobian matrix of the family of all
these relations at `y`, so the Zariski tangent space at `y` of the variety they cut out. The
tangent vectors of a point are measured against these spaces when small first-order deformations
of points with coordinates in a number field are counted.

Membership can be tested on dual numbers: `u ∈ 𝒯_g(y; S)` exactly when every such relation
vanishes at `y + ε u` in `TrivSqZeroExt R R`. The restriction property below is proved that way,
since it substitutes coordinates of `y` for the constants of a relation, which is a computation of
values rather than of derivatives.

## Main definitions

* `TauCeti.tangentSpaceOfRelations g S y`: the tangent space `𝒯_g(y; S)`.

## Main results

* `TauCeti.mem_tangentSpaceOfRelations_iff`: the defining equations.
* `TauCeti.mem_tangentSpaceOfRelations_iff_aeval`: the test on dual numbers.
* `TauCeti.tangentSpaceOfRelations_anti`: the space shrinks as the size bound and the set of
  constants grow.
* `TauCeti.apply_eq_zero_of_mem_tangentSpaceOfRelations`,
  `TauCeti.apply_eq_zero_of_mem_tangentSpaceOfRelations_of_apply_mem`: for `g ≥ 1`, tangent vectors
  vanish at the coordinates of `y` that are zero or constants.
* `TauCeti.tangentSpaceOfRelations_eq_top`: without a nonzero relation, every vector is tangent.
* `TauCeti.apply_eq_sub_of_mem_tangentSpaceOfRelations`: for `g ≥ 2`, a coordinate that is the
  difference of two others moves as their difference.
* `TauCeti.comp_mem_tangentSpaceOfRelations`: a tangent vector that does not move some coordinates
  of `y` restricts, along any map of index sets, to a tangent vector for relations allowing those
  coordinates as constants.

## References

The definitions and statements follow `Size.relationTangentSpace` and its properties in
`src/Lib/Elimination/Derivation/Tangent.lean` of Luke Sernau's
[abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16).
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] {g h : ℕ} {S T : Set R} {y u : σ → R}

/-- The tangent space `𝒯_g(y; S)`: the vectors `u` with `∑ i, ∂P/∂X_i (y) * u i = 0` for every
relation `P` of size at most `g` over `S` of `y`. It is the kernel of the Jacobian matrix of the
family of these relations at `y`. -/
noncomputable def tangentSpaceOfRelations (g : ℕ) (S : Set R) (y : σ → R) :
    Submodule R (σ → R) :=
  LinearMap.ker (jacobiMatrixAt
    (fun p : {p : MvPolynomial σ R // IsRelationOfSize g S y p} ↦ p.val) y).mulVecLin

/-- A vector is tangent when the derivative of every relation of size at most `g` over `S` at `y`
vanishes along it. -/
theorem mem_tangentSpaceOfRelations_iff :
    u ∈ tangentSpaceOfRelations g S y ↔
      ∀ p, IsRelationOfSize g S y p → ∑ i, eval y (pderiv i p) * u i = 0 := by
  simp only [tangentSpaceOfRelations, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff,
    Matrix.mulVec, dotProduct, jacobiMatrixAt_apply, Pi.zero_apply, Subtype.forall]

/-- **Tangency on dual numbers.** A vector `u` is tangent at `y` exactly when every relation of
size at most `g` over `S` of `y` vanishes at the point `y + ε u` with coordinates in the dual
numbers `TrivSqZeroExt R R`. -/
theorem mem_tangentSpaceOfRelations_iff_aeval :
    u ∈ tangentSpaceOfRelations g S y ↔ ∀ p, IsRelationOfSize g S y p →
      aeval (fun i ↦ TrivSqZeroExt.inl (y i) + TrivSqZeroExt.inr (u i) :
        σ → TrivSqZeroExt R R) p = 0 := by
  rw [mem_tangentSpaceOfRelations_iff]
  refine forall₂_congr fun p hp ↦ ?_
  rw [aeval_inl_add_inr, aeval_eq_eval, (isRelationOfSize_iff.mp hp).2, TrivSqZeroExt.inl_zero,
    zero_add, ← TrivSqZeroExt.inr_zero, TrivSqZeroExt.inr_injective.eq_iff]
  simp only [smul_eq_mul]

/-- The derivative along a tangent vector of a relation, read on dual numbers. -/
private theorem snd_aeval_eq_zero_of_mem (hu : u ∈ tangentSpaceOfRelations g S y)
    {p : MvPolynomial σ R} (hp : IsRelationOfSize g S y p) :
    (aeval (fun i ↦ TrivSqZeroExt.inl (y i) + TrivSqZeroExt.inr (u i) :
      σ → TrivSqZeroExt R R) p).snd = 0 := by
  rw [mem_tangentSpaceOfRelations_iff_aeval.mp hu p hp, TrivSqZeroExt.snd_zero]

/-- The tangent space shrinks when the size bound or the set of allowed constants grows, as there
are more relations. -/
theorem tangentSpaceOfRelations_anti (hgh : g ≤ h) (hST : S ⊆ T) :
    tangentSpaceOfRelations h T y ≤ tangentSpaceOfRelations g S y := fun _ hu ↦
  mem_tangentSpaceOfRelations_iff.mpr fun p hp ↦
    mem_tangentSpaceOfRelations_iff.mp hu p (hp.mono hgh hST)

/-- For `g ≥ 1`, a tangent vector vanishes at every coordinate where `y` vanishes, because of the
relation `X_l`. -/
theorem apply_eq_zero_of_mem_tangentSpaceOfRelations (hg : 1 ≤ g)
    (hu : u ∈ tangentSpaceOfRelations g S y) {l : σ} (hy : y l = 0) : u l = 0 := by
  simpa using snd_aeval_eq_zero_of_mem hu ((isRelationOfSize_X (S := S) hy).mono hg le_rfl)

/-- For `g ≥ 1`, a tangent vector vanishes at every coordinate where `y` takes an allowed constant
value, because of the relation `X_l - c`. -/
theorem apply_eq_zero_of_mem_tangentSpaceOfRelations_of_apply_mem (hg : 1 ≤ g)
    (hu : u ∈ tangentSpaceOfRelations g S y) {l : σ} (hy : y l ∈ S) : u l = 0 := by
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using
    snd_aeval_eq_zero_of_mem hu ((isRelationOfSize_X_sub_C hy rfl).mono hg le_rfl)

/-- If `y` has no nonzero relation of size at most `g` over `S`, then every vector is tangent: the
zero polynomial imposes no condition. -/
theorem tangentSpaceOfRelations_eq_top (hy : ¬ HasRelationOfSize g S y) :
    tangentSpaceOfRelations g S y = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun u ↦ mem_tangentSpaceOfRelations_iff.mpr fun p hp ↦ ?_
  obtain rfl : p = 0 := by_contra fun hp0 ↦ hy (hasRelationOfSize_iff.mpr ⟨p, hp0, hp⟩)
  simp

/-- **Differences.** For `g ≥ 2`, if the coordinate `y d` is the difference `y a - y b`, then
every tangent vector satisfies `u d = u a - u b`, because of the relation `X_d - X_a + X_b`. -/
theorem apply_eq_sub_of_mem_tangentSpaceOfRelations (hg : 2 ≤ g)
    (hu : u ∈ tangentSpaceOfRelations g S y) {d a b : σ} (hy : y d = y a - y b) :
    u d = u a - u b := by
  have hmem (i : σ) : X i ∈ C '' S ∪ Set.range (X : σ → MvPolynomial σ R) :=
    Or.inr (Set.mem_range_self i)
  have hrel : IsRelationOfSize g S y (X d - X a + X b) := isRelationOfSize_iff.mpr
    ⟨(((hasSizeOver_sub_of_mem (hmem d) (hmem a)).add (hasSizeOver_of_mem (hmem b) le_rfl))).mono
      hg subset_rfl, by simp [hy]⟩
  have h := snd_aeval_eq_zero_of_mem hu hrel
  simp only [map_add, map_sub, aeval_X, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h
  linear_combination h

/-- **Coordinates at rest become constants.** Let `u` be tangent to the relations of size at most
`g` of `x`, without constants, and let every allowed constant `s ∈ S` be a coordinate `x i` at
which `u i = 0`. Then for every map `φ` of index sets, `u ∘ φ` is tangent at `x ∘ φ` to the
relations of size at most `g` over `S`.

A relation of `x ∘ φ` over `S` is the value of an integer polynomial at constants and variables;
replacing each constant `s` by the variable of a coordinate `x i = s` at rest, and each variable
`X_k` by `X_(φ k)`, gives a relation of `x` without constants whose derivative along `u` is the
derivative of the original relation along `u ∘ φ`. -/
theorem comp_mem_tangentSpaceOfRelations {ι : Type*} [Fintype ι] {x : σ → R}
    (hu : u ∈ tangentSpaceOfRelations g ∅ x) (hS : ∀ s ∈ S, ∃ i, x i = s ∧ u i = 0)
    (φ : ι → σ) : u ∘ φ ∈ tangentSpaceOfRelations g S (x ∘ φ) := by
  choose c hc using hS
  let D : σ → TrivSqZeroExt R R := fun i ↦ TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr (u i)
  rw [mem_tangentSpaceOfRelations_iff_aeval] at hu ⊢
  intro p hp
  obtain ⟨q, hq, rfl, hqx⟩ := isRelationOfSize_iff_exists_aeval.mp hp
  -- Substitute the coordinates at rest for the constants and `X_(φ k)` for `X_k`.
  let e : S ⊕ ι → σ := Sum.elim (fun s ↦ c s s.property) φ
  have hxe : x ∘ e = Sum.elim Subtype.val (x ∘ φ) := by
    ext (s | k)
    exacts [(hc s s.property).1, rfl]
  have hDe : D ∘ e = Sum.elim (fun s : S ↦ algebraMap R (TrivSqZeroExt R R) s) (D ∘ φ) := by
    ext1 (s | k)
    · simp [D, e, (hc s s.property).1, (hc s s.property).2, TrivSqZeroExt.algebraMap_eq_inl]
    · rfl
  have hrel : IsRelationOfSize g ∅ x (map (Int.castRingHom R) (rename e q)) :=
    isRelationOfSize_empty_iff.mpr ⟨rename e q, hq.rename e, rfl, by rwa [aeval_rename, hxe]⟩
  have hint (z : σ → TrivSqZeroExt R R) (r : MvPolynomial σ ℤ) :
      aeval z (map (Int.castRingHom R) r) = aeval z r := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have hcomp : aeval (D ∘ φ) (aeval (Sum.elim (fun s : S ↦ C (s : R)) X) q) =
      aeval (D ∘ e) q := by
    refine (comp_aeval_apply_int (aeval (R := R) (D ∘ φ)).toRingHom _ q).trans ?_
    rw [hDe]
    refine congrArg (fun z ↦ aeval z q) ?_
    ext1 (s | k) <;> simp
  have := hu _ hrel
  rw [hint, aeval_rename] at this
  simpa only [Function.comp_def] using hcomp.trans this

end TauCeti
