/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HahnSeries.DualNumber
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Basic
public import TauCeti.RingTheory.LaurentSeries.ResiduePairing

/-!
# First-order variations of functions of Laurent series

Let `A = LaurentCoordinateAlgebra ι k` be the algebra of functions of a tuple `(q_i)_(i : ι)` of
Laurent series. For tuples `q` and `u` with coefficients in a commutative `k`-algebra `R`, a
function `f` in `A` can be evaluated at the first-order deformation `q + ε u`, with values in the
dual numbers `R[ε]`:

`f(q + ε u) = f(q) + ε (d_q f)(u)`.

This file defines this evaluation and computes the linear term `(d_q f)(u)`. The continuous linear
functionals on Laurent series are the residue pairings `u ↦ Res(g u dX)`, and correspondingly there
are Laurent series `∇_i f(q)`, the components of the **gradient** of `f` at `q`, with

`(d_q f)(u) = ∑ i, Res(∇_i f(q) u_i dX)`.

The coefficient of `X ^ n` in `∇_i f(q)` is the derivative of `f` at `q` in the direction
`X ^ (-1 - n)` of the `i`-th component. In terms of the coordinates this is the partial derivative
of `f` with respect to `q_(i,-1-n)`, so the gradient is the variational derivative of `f`.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.evalFirstOrder`: evaluation at `q + ε u`.
* `TauCeti.LaurentCoordinateAlgebra.derivationValue`: the value at `q` of a continuous derivation of
  the coordinate algebra, a tuple of Laurent series.
* `TauCeti.LaurentCoordinateAlgebra.gradient`: the gradient of a function at `q`.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.eval_add_C_mul`: evaluation at `q + e u` for a scalar `e` of
  square zero.
* `TauCeti.LaurentCoordinateAlgebra.snd_evalFirstOrder_eq`: the linear term is the only point
  derivation at `q` which factors through a stage and has the values `coeff_j(u_i)` on the
  coordinates `q_(i,j)`.
* `TauCeti.LaurentCoordinateAlgebra.evalFirstOrder_eq_of_derivation`: continuous derivations
  of the coordinate algebra are vector fields on tuples of Laurent series.
* `TauCeti.LaurentCoordinateAlgebra.evalFirstOrder_derivationValue`: a continuous derivation is the
  derivative along its value.
* `TauCeti.LaurentCoordinateAlgebra.evalFirstOrder_apply_eq_evalFirstOrder`: the first variations of
  the image of a function under a continuous homomorphism are determined by those of the images of
  the coordinates.
* `TauCeti.LaurentCoordinateAlgebra.snd_evalFirstOrder_eq_sum_residueProductPairing`: the linear
  term is the residue pairing with the gradient.
* `TauCeti.LaurentCoordinateAlgebra.gradient_mul`: the Leibniz rule for the gradient.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2 for the residue pairing on Laurent series.
* L. A. Dickey, *Soliton Equations and Hamiltonian Systems*, 2nd ed., Adv. Ser. Math. Phys. 26
  (2003), Chapter 1, for variational derivatives and residue pairings.
-/

public section

open Filter TrivSqZeroExt
open scoped LaurentSeries

namespace TauCeti.LaurentCoordinateAlgebra

variable {ι k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-! ### Evaluation at a first-order deformation -/

section EvalFirstOrder

/-- A common pole bound of `q` and `u` bounds the poles of the first-order deformation `q + ε u`. -/
theorem IsPoleBound.dualNumberEquiv_symm {q u : ι → R⸨X⸩} {N : ℕ} (hq : IsPoleBound q N)
    (hu : IsPoleBound u N) :
    IsPoleBound (fun i ↦ (HahnSeries.dualNumberEquiv (A := R) R).symm (inl (q i) + inr (u i))) N :=
  isPoleBound_iff.2 fun i j hj ↦ by
    simp [isPoleBound_iff.1 hq i j hj, isPoleBound_iff.1 hu i j hj]

variable (q u : ι → R⸨X⸩) (hq : ∃ N, IsPoleBound q N) (hu : ∃ N, IsPoleBound u N)

/-- Evaluation at the first-order deformation `q + ε u` of the tuple `q`, with values in the dual
numbers: the character with `q_(i,j) ↦ coeff_j(q_i) + ε coeff_j(u_i)`. The dual number `q_i + ε u_i`
over the Laurent series is read as a Laurent series over the dual numbers. -/
noncomputable def evalFirstOrder : LaurentCoordinateAlgebra ι k →ₐ[k] DualNumber R :=
  eval (fun i ↦ (HahnSeries.dualNumberEquiv (A := R) R).symm (inl (q i) + inr (u i))) <| by
    obtain ⟨M, hM⟩ := hq
    obtain ⟨N, hN⟩ := hu
    exact ⟨max M N, (hM.mono (le_max_left M N)).dualNumberEquiv_symm (hN.mono (le_max_right M N))⟩

variable {q u}

/-- The evaluation at `q + ε u` over `R`, as an evaluation at a tuple over the dual numbers. -/
theorem evalFirstOrder_eq_eval (hqu : ∃ N, IsPoleBound
      (fun i ↦ (HahnSeries.dualNumberEquiv (A := R) R).symm (inl (q i) + inr (u i))) N) :
    evalFirstOrder (k := k) q u hq hu =
      eval (fun i ↦ (HahnSeries.dualNumberEquiv (A := R) R).symm (inl (q i) + inr (u i))) hqu :=
  (rfl)

@[simp]
theorem evalFirstOrder_coord (i : ι) (j : ℤ) :
    evalFirstOrder (k := k) q u hq hu (coord i j) =
      inl ((q i).coeff j) + inr ((u i).coeff j) := by
  simp [evalFirstOrder]

/-- Evaluation at `q + ε u` kills the kernel of the projection to every stage bounding the poles of
both `q` and `u`. -/
theorem evalFirstOrder_eq_zero_of_proj_eq_zero {N : ℕ} (hqN : IsPoleBound q N)
    (huN : IsPoleBound u N) {f : LaurentCoordinateAlgebra ι k} (hf : proj N f = 0) :
    evalFirstOrder q u hq hu f = 0 :=
  eval_eq_zero_of_proj_eq_zero _ (hqN.dualNumberEquiv_symm huN) hf

/-- Modulo `ε`, evaluation at `q + ε u` is evaluation at `q`. -/
@[simp]
theorem fst_evalFirstOrder (f : LaurentCoordinateAlgebra ι k) :
    (evalFirstOrder q u hq hu f).fst = eval q hq f := by
  rw [← fstHom_apply k R R, evalFirstOrder, ← AlgHom.comp_apply, ← eval_map]
  congr 2
  ext i j
  simp

/-- **Evaluation at `q + e u` for a square-zero scalar `e`** is `f(q) + e (d_q f)(u)`. For the dual
numbers and `e = ε` this is `evalFirstOrder`, with the constant tuples `q` and `u`. -/
theorem eval_add_C_mul {e : R} (he : e * e = 0)
    (hqu : ∃ N, IsPoleBound (fun i ↦ q i + HahnSeries.C e * u i) N)
    (f : LaurentCoordinateAlgebra ι k) :
    eval (fun i ↦ q i + HahnSeries.C e * u i) hqu f =
      eval q hq f + e * (evalFirstOrder q u hq hu f).snd := by
  -- specialize the evaluation at `q + ε u` along `ε ↦ e`
  let φ : DualNumber R →ₐ[k] R := DualNumber.lift ⟨(AlgHom.id k R, e), he, fun _ ↦ .all _ _⟩
  have hφ (x : DualNumber R) : φ x = x.fst + e * x.snd := by
    simp [φ, DualNumber.lift_apply_apply, mul_comm]
  rw [← fst_evalFirstOrder hq hu, ← hφ, evalFirstOrder, ← AlgHom.comp_apply, ← eval_map]
  congr 2
  ext i j
  simp [hφ]

/-- The linear term of a product: `f ↦ (d_q f)(u)` is a derivation at the point `q`. -/
theorem snd_evalFirstOrder_mul (f g : LaurentCoordinateAlgebra ι k) :
    (evalFirstOrder q u hq hu (f * g)).snd =
      eval q hq f * (evalFirstOrder q u hq hu g).snd +
        eval q hq g * (evalFirstOrder q u hq hu f).snd := by
  simp [mul_comm]

/-- **The linear term of `f(q + ε u)`** is the only point derivation of the coordinate algebra at
`q` which factors through a stage and sends `q_(i,j)` to `coeff_j(u_i)`. -/
theorem snd_evalFirstOrder_eq (δ : LaurentCoordinateAlgebra ι k →ₗ[k] R)
    (hmul : ∀ f g, δ (f * g) = eval q hq f * δ g + eval q hq g * δ f)
    (hδ : ∃ N, ∀ f, proj N f = 0 → δ f = 0) (hcoord : ∀ i j, δ (coord i j) = (u i).coeff j)
    (f : LaurentCoordinateAlgebra ι k) : (evalFirstOrder q u hq hu f).snd = δ f := by
  have hone : δ 1 = 0 := by simpa using hmul 1 1
  let ψ : LaurentCoordinateAlgebra ι k →ₐ[k] DualNumber R :=
    .ofLinearMap ((inlAlgHom k R R).toLinearMap ∘ₗ (eval q hq).toLinearMap +
      (inrHom R R).restrictScalars k ∘ₗ δ) (by ext <;> simp [hone])
      fun f g ↦ by ext <;> simp [hmul, mul_comm]
  have hψ (f) : ψ f = inl (eval q hq f) + inr (δ f) := by simp [ψ]
  obtain ⟨M, hM⟩ := hq
  obtain ⟨N, hN⟩ := hu
  obtain ⟨L, hL⟩ := hδ
  have hML : M ≤ M + N + L := by omega
  have hNL : N ≤ M + N + L := by omega
  have key : evalFirstOrder q u ⟨M, hM⟩ ⟨N, hN⟩ = ψ := by
    refine algHom_ext_of_proj_eq_zero (N := M + N + L)
      (fun f ↦ evalFirstOrder_eq_zero_of_proj_eq_zero _ _ (hM.mono hML) (hN.mono hNL))
      (fun f hf ↦ ?_) fun i j ↦ by rw [evalFirstOrder_coord, hψ, eval_coord, hcoord]
    rw [hψ, eval_eq_zero_of_proj_eq_zero _ (hM.mono hML) hf,
      hL f (proj_eq_zero_of_le (by omega) hf), inl_zero, inr_zero, add_zero]
  simp [key, hψ]

/-- **Continuous derivations are vector fields.** If `u` is the value at `q` of the vector field of
a continuous derivation `D`, that is, `(D q_(i,j))(q) = coeff_j(u_i)` for all coordinates, then
`f(q + ε u) = f(q) + ε (D f)(q)` for every function `f`. -/
theorem evalFirstOrder_eq_of_derivation
    (D : Derivation k (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra ι k))
    (hD : Continuous D) (hcoord : ∀ i j, eval q hq (D (coord i j)) = (u i).coeff j)
    (f : LaurentCoordinateAlgebra ι k) :
    evalFirstOrder q u hq hu f = inl (eval q hq f) + inr (eval q hq (D f)) := by
  have hsnd := snd_evalFirstOrder_eq hq hu ((eval q hq).toLinearMap ∘ₗ D.toLinearMap)
    (fun f g ↦ by simp) (by
      let _ : TopologicalSpace R := ⊥
      have : DiscreteTopology R := ⟨rfl⟩
      exact (continuous_iff_exists_proj_eq_zero ((eval q hq).toLinearMap ∘ₗ D.toLinearMap)).1
        ((continuous_eval hq).comp hD)) hcoord f
  ext
  · simp
  · simpa using hsnd

/-- The linear term of `f(q + ε u)` factors through a stage. -/
private theorem exists_forall_snd_evalFirstOrder_eq_zero :
    ∃ N, ∀ f : LaurentCoordinateAlgebra ι k, proj N f = 0 →
      (evalFirstOrder q u hq hu f).snd = 0 := by
  obtain ⟨M, hM⟩ := id hq
  obtain ⟨N, hN⟩ := id hu
  exact ⟨max M N, fun f hf ↦ by
    rw [evalFirstOrder_eq_zero_of_proj_eq_zero hq hu (hM.mono (le_max_left M N))
      (hN.mono (le_max_right M N)) hf, snd_zero]⟩

/-- The linear term of `f(q + ε u)` is zero in the direction `u = 0`. -/
@[simp]
theorem snd_evalFirstOrder_zero_direction (h0 : ∃ N, IsPoleBound (0 : ι → R⸨X⸩) N)
    (f : LaurentCoordinateAlgebra ι k) : (evalFirstOrder q 0 hq h0 f).snd = 0 :=
  snd_evalFirstOrder_eq hq h0 0 (by simp) ⟨0, by simp⟩ (by simp) f

/-- The linear term of `f(q + ε u)` is additive in the direction `u`. -/
theorem snd_evalFirstOrder_add_direction {u' : ι → R⸨X⸩} (hu' : ∃ N, IsPoleBound u' N)
    (huu' : ∃ N, IsPoleBound (u + u') N) (f : LaurentCoordinateAlgebra ι k) :
    (evalFirstOrder q (u + u') hq huu' f).snd =
      (evalFirstOrder q u hq hu f).snd + (evalFirstOrder q u' hq hu' f).snd := by
  obtain ⟨M, hM⟩ := exists_forall_snd_evalFirstOrder_eq_zero (k := k) hq hu
  obtain ⟨N, hN⟩ := exists_forall_snd_evalFirstOrder_eq_zero (k := k) hq hu'
  refine snd_evalFirstOrder_eq hq huu' ((sndHom R R).restrictScalars k ∘ₗ
    ((evalFirstOrder q u hq hu).toLinearMap + (evalFirstOrder q u' hq hu').toLinearMap))
    (fun f g ↦ ?_) ⟨max M N, fun f hf ↦ ?_⟩ (fun i j ↦ by simp) f
  · simp
    ring
  · simp [hM f (proj_eq_zero_of_le (le_max_left M N) hf),
      hN f (proj_eq_zero_of_le (le_max_right M N) hf)]

/-- The linear term of `f(q + ε u)` is homogeneous in the direction `u`. -/
theorem snd_evalFirstOrder_smul_direction (c : R) (hcu : ∃ N, IsPoleBound (c • u) N)
    (f : LaurentCoordinateAlgebra ι k) :
    (evalFirstOrder q (c • u) hq hcu f).snd = c * (evalFirstOrder q u hq hu f).snd := by
  obtain ⟨N, hN⟩ := exists_forall_snd_evalFirstOrder_eq_zero (k := k) hq hu
  refine snd_evalFirstOrder_eq hq hcu ((LinearMap.mulLeft k c) ∘ₗ (sndHom R R).restrictScalars k ∘ₗ
    (evalFirstOrder q u hq hu).toLinearMap) (fun f g ↦ ?_) ⟨N, fun f hf ↦ by simp [hN f hf]⟩
    (fun i j ↦ by simp) f
  simp
  ring

/-- Evaluation at a first-order deformation is natural in the coefficients: for `φ : R → S`, the
linear term at the images of `q` and `u` is the image of the linear term. -/
theorem snd_evalFirstOrder_map {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (f : LaurentCoordinateAlgebra ι k) :
    (evalFirstOrder (fun i ↦ (q i).map φ) (fun i ↦ (u i).map φ) (hq.imp fun _ hN ↦ hN.map φ)
      (hu.imp fun _ hN ↦ hN.map φ) f).snd = φ (evalFirstOrder q u hq hu f).snd := by
  obtain ⟨N, hN⟩ := exists_forall_snd_evalFirstOrder_eq_zero (k := k) hq hu
  refine snd_evalFirstOrder_eq _ _ (φ.toLinearMap ∘ₗ (sndHom R R).restrictScalars k ∘ₗ
    (evalFirstOrder q u hq hu).toLinearMap) (fun f g ↦ ?_) ⟨N, fun f hf ↦ by simp [hN f hf]⟩
    (fun i j ↦ by simp) f
  simp [eval_map hq, mul_comm]

/-- Evaluation at a first-order deformation is continuous, for any topology on the dual numbers. -/
theorem continuous_evalFirstOrder [TopologicalSpace (DualNumber R)] :
    Continuous (evalFirstOrder (k := k) q u hq hu) :=
  continuous_eval _

/-- Let `φ` be a continuous homomorphism of coordinate algebras such that the values at `q + ε u` of
the images of the coordinates are the coefficients of `q' + ε u'`. Then the value of `φ f` at
`q + ε u` is the value of `f` at `q' + ε u'`. -/
theorem evalFirstOrder_apply_eq_evalFirstOrder {ι' : Type*} {q' u' : ι' → R⸨X⸩}
    (hq' : ∃ N, IsPoleBound q' N) (hu' : ∃ N, IsPoleBound u' N)
    {φ : LaurentCoordinateAlgebra ι' k →ₐ[k] LaurentCoordinateAlgebra ι k} (hφ : Continuous φ)
    (h : ∀ i j, evalFirstOrder q u hq hu (φ (coord i j)) =
      inl ((q' i).coeff j) + inr ((u' i).coeff j)) (f : LaurentCoordinateAlgebra ι' k) :
    evalFirstOrder q u hq hu (φ f) = evalFirstOrder q' u' hq' hu' f :=
  eval_apply_eq_eval _ _ hφ (fun i j ↦ (h i j).trans (by simp)) f

end EvalFirstOrder

/-! ### The value of a continuous derivation -/

section DerivationValue

variable (q : ι → R⸨X⸩) (hq : ∃ N, IsPoleBound q N)
  (D : Derivation k (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra ι k))
  (hD : Continuous D)

include hD in
/-- The values at `q` of the functions `D q_(i,j)` vanish for `j` small, uniformly in `i`. -/
private theorem exists_forall_eval_derivation_coord_eq_zero :
    ∃ N : ℕ, ∀ i, ∀ j < -(N : ℤ), eval q hq (D (coord i j)) = 0 := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  obtain ⟨N, hN⟩ := (continuous_iff_exists_proj_eq_zero
    ((eval q hq).toLinearMap ∘ₗ D.toLinearMap)).1 ((continuous_eval hq).comp hD)
  exact ⟨N, fun i j hj ↦ hN _ (proj_coord_of_lt i hj)⟩

/-- **The value at `q` of a continuous derivation** `D` of the coordinate algebra, read as a vector
field: the tuple `u` of Laurent series with `coeff_j (u i) = (D q_(i,j))(q)`. -/
noncomputable def derivationValue (i : ι) : R⸨X⸩ :=
  HahnSeries.ofSuppBddBelow (fun j ↦ eval q hq (D (coord i j))) <| by
    obtain ⟨N, hN⟩ := exists_forall_eval_derivation_coord_eq_zero q hq D hD
    exact ⟨-N, fun j hj ↦ not_lt.1 fun h ↦ hj (hN i j h)⟩

@[simp]
theorem coeff_derivationValue (i : ι) (j : ℤ) :
    (derivationValue q hq D hD i).coeff j = eval q hq (D (coord i j)) := by
  simp [derivationValue]

/-- The poles of the value of a continuous derivation are bounded, also for infinite `ι`. -/
theorem exists_isPoleBound_derivationValue : ∃ N, IsPoleBound (derivationValue q hq D hD) N := by
  obtain ⟨N, hN⟩ := exists_forall_eval_derivation_coord_eq_zero q hq D hD
  exact ⟨N, isPoleBound_iff.2 fun i j hj ↦ by rw [coeff_derivationValue, hN i j hj]⟩

/-- **A continuous derivation is the derivative along its value**:
`f(q + ε D(q)) = f(q) + ε (D f)(q)`. -/
@[simp]
theorem evalFirstOrder_derivationValue (f : LaurentCoordinateAlgebra ι k) :
    evalFirstOrder q (derivationValue q hq D hD) hq (exists_isPoleBound_derivationValue q hq D hD)
      f = inl (eval q hq f) + inr (eval q hq (D f)) :=
  evalFirstOrder_eq_of_derivation _ _ D hD (fun i j ↦ (coeff_derivationValue q hq D hD i j).symm) f

/-- The value of a continuous derivation is natural in the coefficients. -/
@[simp]
theorem derivationValue_map {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (i : ι) :
    derivationValue (fun i ↦ (q i).map φ) (hq.imp fun _ hN ↦ hN.map φ) D hD i =
      (derivationValue q hq D hD i).map φ := by
  ext j
  simp [eval_map hq]

end DerivationValue

/-! ### The gradient -/

section Gradient

variable [DecidableEq ι] (q : ι → R⸨X⸩) (hq : ∃ N, IsPoleBound q N)

/-- The derivative of `f` at `q` in the direction of the monomial `X ^ m` in the component `i`. -/
private noncomputable def partialDeriv (i : ι) (m : ℤ) : LaurentCoordinateAlgebra ι k →ₗ[k] R :=
  (sndHom R R).restrictScalars k ∘ₗ
    (evalFirstOrder q (Pi.single i (HahnSeries.single m 1)) hq
      ⟨(-m).toNat, isPoleBound_single i 1 (by omega)⟩).toLinearMap

private theorem partialDeriv_apply (i : ι) (m : ℤ) (f : LaurentCoordinateAlgebra ι k) :
    partialDeriv q hq i m f = (evalFirstOrder q (Pi.single i (HahnSeries.single m 1)) hq
      ⟨(-m).toNat, isPoleBound_single i 1 (by omega)⟩ f).snd := by
  simp [partialDeriv]

private theorem partialDeriv_mul (i : ι) (m : ℤ) (f g : LaurentCoordinateAlgebra ι k) :
    partialDeriv q hq i m (f * g) =
      eval q hq f * partialDeriv q hq i m g + eval q hq g * partialDeriv q hq i m f := by
  simp only [partialDeriv_apply, snd_evalFirstOrder_mul]

private theorem partialDeriv_coord (i i' : ι) (m j : ℤ) :
    partialDeriv (k := k) q hq i m (coord i' j) =
      ((Pi.single i (HahnSeries.single m 1) : ι → R⸨X⸩) i').coeff j := by
  rw [partialDeriv_apply, evalFirstOrder_coord]
  simp

private theorem partialDeriv_eq_zero {N : ℕ} (hN : IsPoleBound q N) (i : ι) {m : ℤ}
    (hm : -(N : ℤ) ≤ m) {f : LaurentCoordinateAlgebra ι k} (hf : proj N f = 0) :
    partialDeriv q hq i m f = 0 := by
  rw [partialDeriv_apply,
    evalFirstOrder_eq_zero_of_proj_eq_zero _ _ hN (isPoleBound_single i 1 hm) hf, snd_zero]

/-- A function involves only finitely many coordinates in each stage, so its derivatives in the
directions `X ^ m` vanish for large `m`. -/
private theorem eventually_partialDeriv_eq_zero (i : ι) (f : LaurentCoordinateAlgebra ι k) :
    ∀ᶠ m in atTop, partialDeriv q hq i m f = 0 := by
  obtain ⟨N, hN⟩ := id hq
  have hlift (p : Stage ι k N) : ∀ᶠ m in atTop, partialDeriv q hq i m (stageLift N p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      refine .of_forall fun m ↦ ?_
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, partialDeriv_apply, AlgHom.commutes]
      simp [algebraMap_eq_inl']
    | add p p' hp hp' =>
      filter_upwards [hp, hp'] with m h h'
      rw [map_add, map_add, h, h', add_zero]
    | mul_X p s hp =>
      filter_upwards [hp, eventually_gt_atTop s.val.2] with m h hm
      rw [map_mul, partialDeriv_mul, h, stageLift_X, partialDeriv_coord]
      obtain rfl | hi := eq_or_ne s.val.1 i
      · simp [HahnSeries.coeff_single_of_ne hm.ne]
      · simp [hi]
  filter_upwards [hlift (proj N f), eventually_ge_atTop 0] with m h hm
  have hf := partialDeriv_eq_zero q hq hN i (by omega : -(N : ℤ) ≤ m)
    (show proj N (f - stageLift N (proj N f)) = 0 by simp)
  rwa [map_sub, h, sub_zero] at hf

/-- The **gradient** of a function `f` of Laurent series at the tuple `q`. The coefficient of
`X ^ n` in its component `∇_i f(q)` is the derivative of `f` at `q` in the direction
`X ^ (-1 - n)` of the `i`-th component (`TauCeti.LaurentCoordinateAlgebra.coeff_gradient`). -/
noncomputable def gradient : LaurentCoordinateAlgebra ι k →ₗ[k] ι → R⸨X⸩ where
  toFun f i := HahnSeries.ofSuppBddBelow (fun n ↦ partialDeriv q hq i (-1 - n) f) <| by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_partialDeriv_eq_zero q hq i f)
    exact ⟨-1 - M, fun n hn ↦ not_lt.1 fun h ↦ hn (hM _ (by omega))⟩
  map_add' f g := by ext i n; simp
  map_smul' r f := by ext i n; simp

/-- The coefficients of the gradient are the derivatives in the directions of the monomials. -/
theorem coeff_gradient (f : LaurentCoordinateAlgebra ι k) (i : ι) (n : ℤ) :
    (gradient q hq f i).coeff n =
      (evalFirstOrder q (Pi.single i (HahnSeries.single (-1 - n) 1)) hq
        ⟨(1 + n).toNat, isPoleBound_single i 1 (by omega)⟩ f).snd := by
  simp only [gradient, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_ofSuppBddBelow,
    partialDeriv_apply]

/-- The gradient of the coordinate `q_(i,j)` is `X ^ (-1 - j)` in the component `i`. -/
@[simp]
theorem gradient_coord (i : ι) (j : ℤ) :
    gradient (k := k) q hq (coord i j) = Pi.single i (HahnSeries.single (-1 - j) 1) := by
  ext i' n
  rw [coeff_gradient, evalFirstOrder_coord]
  obtain rfl | hi := eq_or_ne i' i
  · obtain rfl | hn := eq_or_ne n (-1 - j)
    · simp
    · simp [HahnSeries.coeff_single_of_ne hn,
        HahnSeries.coeff_single_of_ne (show j ≠ -1 - n by omega)]
  · simp [hi, hi.symm]

/-- **The Leibniz rule for the gradient.** -/
theorem gradient_mul (f g : LaurentCoordinateAlgebra ι k) :
    gradient q hq (f * g) = eval q hq f • gradient q hq g + eval q hq g • gradient q hq f := by
  ext i n
  simp [coeff_gradient, mul_comm]

/-- Constants have zero gradient. -/
@[simp]
theorem gradient_algebraMap (r : k) :
    gradient (R := R) q hq (algebraMap k (LaurentCoordinateAlgebra ι k) r) = 0 := by
  ext i n
  rw [coeff_gradient, AlgHom.commutes]
  simp [algebraMap_eq_inl']

/-- If `N` bounds the poles of `q`, the gradients of the functions killed by the projection to the
stage `N` have order at least `N`. -/
theorem coeff_gradient_eq_zero_of_proj_eq_zero {N : ℕ} (hN : IsPoleBound q N)
    {f : LaurentCoordinateAlgebra ι k} (hf : proj N f = 0) (i : ι) {n : ℤ} (hn : n < N) :
    (gradient q hq f i).coeff n = 0 := by
  rw [coeff_gradient, evalFirstOrder_eq_zero_of_proj_eq_zero _ _ hN
    (isPoleBound_single i 1 (by omega)) hf, snd_zero]

variable {q}

/-- **The linear term of `f(q + ε u)` is the residue pairing with the gradient**:
`f(q + ε u) = f(q) + ε ∑ i, Res(∇_i f(q) u_i dX)`. -/
theorem snd_evalFirstOrder_eq_sum_residueProductPairing [Fintype ι] {u : ι → R⸨X⸩}
    (hu : ∃ N, IsPoleBound u N) (f : LaurentCoordinateAlgebra ι k) :
    (evalFirstOrder q u hq hu f).snd =
      ∑ i, LaurentSeries.residueProductPairing R (gradient q hq f i) (u i) := by
  refine snd_evalFirstOrder_eq hq hu
    ((∑ i, ((LaurentSeries.residueProductPairing R).flip (u i)).restrictScalars k ∘ₗ
      LinearMap.proj i) ∘ₗ gradient q hq) (fun f g ↦ ?_) ?_ (fun i j ↦ ?_) f |>.trans ?_
  · simp [gradient_mul, Finset.sum_add_distrib, Finset.mul_sum]
  · obtain ⟨M, hM⟩ := id hq
    obtain ⟨N, hN⟩ := hu
    refine ⟨M + N, fun f hf ↦ ?_⟩
    -- the gradient has order at least `M + N` and `u` has order at least `-N`
    have h (i : ι) : gradient q hq f i * u i ∈ LaurentSeries.lattice R R ((M + N : ℕ) + -(N : ℤ)) :=
      LaurentSeries.mul_mem_lattice
        (LaurentSeries.mem_lattice_iff.2 fun _ ↦
          coeff_gradient_eq_zero_of_proj_eq_zero q hq (hM.mono (by omega)) hf i)
        (LaurentSeries.mem_lattice_iff.2 (isPoleBound_iff.1 hN i))
    simp [LaurentSeries.residueProductPairing_apply,
      fun i ↦ LaurentSeries.mem_lattice_iff.1 (h i) (-1) (by omega)]
  · simp [LaurentSeries.residueProductPairing_apply, Pi.single_apply, ite_mul,
      apply_ite (HahnSeries.coeff · (-1)),
      HahnSeries.coeff_single_mul]
  · simp

end Gradient

end TauCeti.LaurentCoordinateAlgebra
