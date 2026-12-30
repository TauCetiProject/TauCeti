/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Basic

/-!
# Tuples of Laurent series with different pole orders

Let `ι` be a finite type. The coordinate algebra `lim_N k[q_(i,j) : j ≥ -N]` of the `ι`-tuples of
Laurent series (`TauCeti.LaurentCoordinateAlgebra`) is the limit of the coordinate algebras of the
tuples whose members all have poles of order at most `N`. This file treats the tuples `(q_i)` for
which the bound `d i` on the order of the pole of `q_i` depends on `i`. They form a closed subspace
with the polynomial coordinate algebra `k[q_(i,j) : j ≥ -d i]`, and restriction to it is the
projection

`lim_N k[q_(i,j) : j ≥ -N] → k[q_(i,j) : j ≥ -d i]`

which kills the coordinates `q_(i,j)` with `j < -d i` and keeps the others
(`TauCeti.LaurentCoordinateAlgebra.multiProj`).

Such subspaces appear when the members of the tuple have different weights. For example, if `A` is
a matrix of Laurent series with poles of order at most `N`, then the coefficient of degree `n - w`
of the characteristic polynomial of `A`, for matrices of size `n`, has a pole of order at most
`w N`.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.MultiStageIndex`: the coordinates `q_(i,j)` with `j ≥ -d i`.
* `TauCeti.LaurentCoordinateAlgebra.multiProj`: the projection to the polynomials in them.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.multiProj_surjective`: the projections are surjective.
* `TauCeti.LaurentCoordinateAlgebra.multiProj_const`: for a constant bound `N` the projection is
  `TauCeti.LaurentCoordinateAlgebra.proj N`.
* `TauCeti.LaurentCoordinateAlgebra.multiProj_eq_zero_of_le`: the kernels decrease as the bounds
  grow.
* `TauCeti.LaurentCoordinateAlgebra.sub_aeval_multiProj_mem`: modulo a closed ideal containing the
  images of the coordinates `q_(i,j)` with `j < -d i`, a continuous homomorphism is a polynomial
  substitution after the projection.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.LaurentCoordinateAlgebra

variable {ι k : Type*} [CommRing k]

/-- The coordinates `q_(i,j)` with `j ≥ -d i` of a tuple of Laurent series whose `i`-th member has a
pole of order at most `d i`. -/
abbrev MultiStageIndex (d : ι → ℕ) : Type _ :=
  {p : ι × ℤ // -(d p.1 : ℤ) ≤ p.2}

variable [Finite ι]

/-- **The projection to the tuples with prescribed pole orders**: the homomorphism from the
coordinate algebra of tuples of Laurent series to `k[q_(i,j) : j ≥ -d i]` which kills the
coordinates `q_(i,j)` with `j < -d i` and keeps the others. It is evaluation at the generic tuple
whose `i`-th member has a pole of order at most `d i`. -/
def multiProj (d : ι → ℕ) : LaurentCoordinateAlgebra ι k →ₐ[k] MvPolynomial (MultiStageIndex d) k :=
  eval (fun i ↦ HahnSeries.ofSuppBddBelow
    (fun j ↦ if h : -(d i : ℤ) ≤ j then X ⟨(i, j), h⟩ else 0) <|
      bddBelow_def.2 ⟨-(d i : ℤ), fun _ hj ↦ not_lt.1 fun h ↦ hj (dite_eq_right (not_le.2 h))⟩)
    (exists_isPoleBound _)

@[simp]
theorem multiProj_coord (d : ι → ℕ) (i : ι) (j : ℤ) :
    multiProj (k := k) d (coord i j) = if h : -(d i : ℤ) ≤ j then X ⟨(i, j), h⟩ else 0 := by
  rw [multiProj, eval_coord, HahnSeries.coeff_ofSuppBddBelow]

theorem multiProj_coord_of_le {d : ι → ℕ} {i : ι} {j : ℤ} (h : -(d i : ℤ) ≤ j) :
    multiProj (k := k) d (coord i j) = X ⟨(i, j), h⟩ := by
  simp [h]

theorem multiProj_coord_of_lt {d : ι → ℕ} {i : ι} {j : ℤ} (h : j < -(d i : ℤ)) :
    multiProj (k := k) d (coord i j) = 0 := by
  simp [not_le.2 h]

/-- The projection is continuous, for every topology on the polynomial ring. -/
theorem continuous_multiProj (d : ι → ℕ) [TopologicalSpace (MvPolynomial (MultiStageIndex d) k)] :
    Continuous (multiProj (k := k) d) :=
  continuous_eval _

/-- The polynomials in the coordinates `q_(i,j)` with `j ≥ -d i` are a section of the
projection. -/
@[simp]
theorem multiProj_aeval_coord (d : ι → ℕ) (p : MvPolynomial (MultiStageIndex d) k) :
    multiProj d (aeval (fun p : MultiStageIndex d ↦ coord p.val.1 p.val.2) p) = p := by
  have h : (multiProj d).comp (aeval fun p : MultiStageIndex d ↦ coord p.val.1 p.val.2) =
      AlgHom.id k _ :=
    algHom_ext fun p ↦ by simp [multiProj_coord_of_le p.property]
  exact AlgHom.congr_fun h p

theorem multiProj_surjective (d : ι → ℕ) : Function.Surjective (multiProj (k := k) d) :=
  fun p ↦ ⟨_, multiProj_aeval_coord d p⟩

/-- **Homomorphisms modulo a closed ideal.** Let `φ` be a continuous homomorphism from the
coordinate algebra and let `U` be a closed ideal containing the images of the coordinates `q_(i,j)`
with `j < -d i`. Modulo `U`, the homomorphism `φ` is the projection to `k[q_(i,j) : j ≥ -d i]`
followed by a polynomial substitution. -/
theorem sub_aeval_multiProj_mem {S : Type*} [CommRing S] [Algebra k S] [TopologicalSpace S]
    [ContinuousSub S] {U : Ideal S} (hU : IsClosed (U : Set S))
    {φ : LaurentCoordinateAlgebra ι k →ₐ[k] S} (hφ : Continuous φ) {d : ι → ℕ}
    (h : ∀ i, ∀ j < -(d i : ℤ), φ (coord i j) ∈ U) (x : LaurentCoordinateAlgebra ι k) :
    φ x - aeval (fun p : MultiStageIndex d ↦ φ (coord p.val.1 p.val.2)) (multiProj d x) ∈ U := by
  let _ : TopologicalSpace (MvPolynomial (MultiStageIndex d) k) := ⊥
  have : DiscreteTopology (MvPolynomial (MultiStageIndex d) k) := ⟨rfl⟩
  refine sub_mem_of_forall_coord_sub_mem hU hφ
    (ψ := (aeval fun p : MultiStageIndex d ↦ φ (coord p.val.1 p.val.2)).comp (multiProj d))
    ((continuous_of_discreteTopology (f := aeval fun p : MultiStageIndex d ↦
      φ (coord p.val.1 p.val.2))).comp (continuous_multiProj d)) (fun i j ↦ ?_) x
  by_cases hj : -(d i : ℤ) ≤ j
  · simp [hj]
  · simpa [hj] using h i j (not_le.1 hj)

/-- An element killed by the projection for the bounds `d` is killed by the projection for all
smaller bounds. -/
theorem multiProj_eq_zero_of_le {d d' : ι → ℕ} (h : d ≤ d') {x : LaurentCoordinateAlgebra ι k}
    (hx : multiProj d' x = 0) : multiProj d x = 0 := by
  let _ : TopologicalSpace (MvPolynomial (MultiStageIndex d) k) := ⊥
  have : DiscreteTopology (MvPolynomial (MultiStageIndex d) k) := ⟨rfl⟩
  have key := sub_aeval_multiProj_mem (U := ⊥) (isClosed_discrete _) (continuous_multiProj d)
    (d := d') (fun i j hj ↦ multiProj_coord_of_lt
      (hj.trans_le (neg_le_neg (Int.ofNat_le.2 (h i))))) x
  simpa [hx] using key

/-- For a constant bound `N`, the projection is that to the stage `N`. -/
@[simp]
theorem multiProj_const (N : ℕ) : multiProj (ι := ι) (k := k) (fun _ ↦ N) = proj N :=
  algHom_ext_of_proj_eq_zero (N := N)
    (fun _ ↦ eval_eq_zero_of_proj_eq_zero _ (isPoleBound_iff.2 fun i j hj ↦ by
      simp [not_le.2 hj]))
    (fun _ hx ↦ hx) fun i j ↦ by simp

end TauCeti.LaurentCoordinateAlgebra
