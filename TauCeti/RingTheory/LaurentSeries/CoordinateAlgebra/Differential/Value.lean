/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Basic
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.FirstOrder
import TauCeti.RingTheory.LaurentSeries.CoefficientDuality

/-!
# The value of a continuous differential at a tuple of Laurent series

Let `A = LaurentCoordinateAlgebra ι k` be the algebra of functions of a tuple `(q_i)_(i : ι)` of
Laurent series, with the coordinates `q_(i,j)`. A continuous differential `ξ = ∑ f_(i,j) dq_(i,j)`
of `A` has a value at a tuple `q` with coefficients in a commutative `k`-algebra `R`: a cotangent
vector at `q`. The cotangent vectors are the continuous linear functionals on the tuples `u` of
Laurent series, and through the residue pairing these are again tuples of Laurent series. So the
value of `ξ` at `q` is the tuple

`ξ(q)_i = ∑ j, f_(i,j)(q) X ^ (-1 - j)`,

and it acts on `u` by `∑ i, Res(ξ(q)_i u_i dX)`. The value of an exact differential `df` is the
gradient `∇f(q)` (`TauCeti.LaurentCoordinateAlgebra.gradient`).

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.valueAt`: the value at `q`, a map
  semilinear over the evaluation of functions at `q`.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.const`: the differential with constant
  coefficients whose value at every `q` is a given tuple of Laurent series over `k`.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.valueDeriv`: the derivative of the value
  at `q` in the direction of a tuple `u`.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.valueAt_map`: the value is natural in the
  coefficients.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.valueAt_d`: the value of `df` is the
  gradient of `f`.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.apply_eq_sum_residueProductPairing`: a
  continuous functional over the evaluation at `q` whose values on the `dq_(i,j)` are the
  coefficients of a tuple `u` of Laurent series is the residue pairing of the value at `q` with `u`.
  `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.eval_apply_eq_sum_residueProductPairing`
  is the case of the value at `q` of a continuous linear map to the functions.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.valueAt_surjective`: for finitely many
  Laurent series over `k`, every cotangent vector at `q` is the value of a continuous differential.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.valueAt_add_C_mul`: the value at a
  first-order deformation `q + e u` is `ξ(q) + e ∂_u ξ(q)`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2 for the residue pairing on Laurent series.
-/

public section

noncomputable section

open Filter Topology TrivSqZeroExt
open scoped LaurentSeries

namespace TauCeti.LaurentCoordinateAlgebra.CompletedDifferential

variable {ι k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
  (q : ι → R⸨X⸩) (hq : ∃ N, IsPoleBound q N)

/-- The value at `q` of the coefficients `f_(i,j)` of a continuous differential vanishes for large
`j`. -/
private theorem exists_forall_eval_coeff_eq_zero (ξ : CompletedDifferential ι k) (i : ι) :
    ∃ M : ℤ, ∀ j, M < j → eval q hq (coeff (i, j) ξ) = 0 := by
  obtain ⟨N, hN⟩ := id hq
  obtain ⟨M, hM⟩ := ((finite_setOf_proj_coeff_ne_zero ξ N).image Prod.snd).bddAbove
  refine ⟨max M (-N), fun j hj ↦ eval_eq_zero_of_proj_eq_zero hq hN (by_contra fun h ↦ ?_)⟩
  have := hM ⟨(i, j), ⟨by dsimp only; omega, h⟩, rfl⟩
  omega

/-- **The value of a continuous differential at a tuple `q` of Laurent series.** The value of
`∑ f_(i,j) dq_(i,j)` has the components `∑ j, f_(i,j)(q) X ^ (-1 - j)`. -/
def valueAt :
    CompletedDifferential ι k →ₛₗ[(eval (k := k) q hq : LaurentCoordinateAlgebra ι k →+* R)]
      (ι → R⸨X⸩) where
  toFun ξ i := HahnSeries.ofSuppBddBelow (fun n ↦ eval q hq (coeff (i, -1 - n) ξ)) <| by
    obtain ⟨M, hM⟩ := exists_forall_eval_coeff_eq_zero q hq ξ i
    exact ⟨-1 - M, fun n hn ↦ not_lt.1 fun h ↦ hn (hM _ (by omega))⟩
  map_add' ξ η := by ext i n; simp
  map_smul' f ξ := by ext i n; simp

/-- The coefficient of `X ^ n` in the component `i` of the value of `∑ f_(i,j) dq_(i,j)` at `q` is
the value of `f_(i,-1-n)`. -/
@[simp]
theorem coeff_valueAt (ξ : CompletedDifferential ι k) (i : ι) (n : ℤ) :
    (valueAt q hq ξ i).coeff n = eval q hq (coeff (i, -1 - n) ξ) := by
  simp [valueAt]

/-- If `N` bounds the poles of `q`, the values at `q` of the differentials which vanish in the stage
`N` have order at least `N`. -/
theorem coeff_valueAt_eq_zero_of_mem_stageKer {N : ℕ} (hN : IsPoleBound q N)
    {ξ : CompletedDifferential ι k} (hξ : ξ ∈ stageKer ι k N) (i : ι) {n : ℤ} (hn : n < N) :
    (valueAt q hq ξ i).coeff n = 0 := by
  rw [coeff_valueAt]
  exact eval_eq_zero_of_proj_eq_zero hq hN (mem_stageKer.1 hξ _ (by dsimp only; omega))

/-- The value at `q` depends on `q` only, not on the proof that its pole orders are bounded. -/
theorem valueAt_congr {q' : ι → R⸨X⸩} (hq' : ∃ N, IsPoleBound q' N) (h : q = q')
    (ξ : CompletedDifferential ι k) : valueAt q hq ξ = valueAt q' hq' ξ := by
  subst h
  rfl

/-- The value of a continuous differential is natural in the coefficients: for `f : R → S`, the
value at the image of `q` is the image of the value at `q`. -/
theorem valueAt_map {S : Type*} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (ξ : CompletedDifferential ι k) (i : ι) :
    valueAt (fun i ↦ (q i).map f) (hq.imp fun _ hN ↦ hN.map f) ξ i = (valueAt q hq ξ i).map f := by
  ext n
  rw [HahnSeries.map_coeff, coeff_valueAt, coeff_valueAt, eval_map hq, AlgHom.comp_apply]

/-- If `q` and `q'` agree up to the scalar `e`, so do the values of `ξ` at `q` and at `q'`. -/
theorem smul_valueAt_congr {e : R} {q' : ι → R⸨X⸩} (hq' : ∃ N, IsPoleBound q' N)
    (h : ∀ i, e • q i = e • q' i) (ξ : CompletedDifferential ι k) (i : ι) :
    e • valueAt q hq ξ i = e • valueAt q' hq' ξ i := by
  -- the values agree modulo the annihilator of `e`
  let π := Ideal.Quotient.mkₐ k (Submodule.annihilator (Ideal.span {e}))
  have hπ (x y : R⸨X⸩) : x.map π = y.map π ↔ e • x = e • y := by
    simp only [HahnSeries.ext_iff, funext_iff, HahnSeries.map_coeff, HahnSeries.coeff_smul, π,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.span,
      Submodule.mem_annihilator_span_singleton, smul_eq_mul, sub_mul, sub_eq_zero, mul_comm e]
  rw [← hπ, ← valueAt_map q hq, ← valueAt_map q' hq',
    valueAt_congr _ _ (hq'.imp fun _ hN ↦ hN.map π) (funext fun i ↦ (hπ _ _).2 (h i))]

/-- **The value of an exact differential** `df` at `q` is the gradient of `f` at `q`. -/
@[simp]
theorem valueAt_d [DecidableEq ι] (f : LaurentCoordinateAlgebra ι k) :
    valueAt q hq (d ι k f) = gradient q hq f := by
  ext i n
  rw [coeff_valueAt, coeff_gradient]
  -- both sides are point derivations at `q` with the same values on the coordinates
  refine (snd_evalFirstOrder_eq hq _ ((eval q hq).toLinearMap ∘ₗ
    ((coeff (i, -1 - n)).restrictScalars k) ∘ₗ (d ι k).toLinearMap) (fun f g ↦ by simp) ?_
      (fun i' j ↦ ?_) f).symm
  · obtain ⟨N, hN⟩ := id hq
    refine ⟨max N n.natAbs + 1, fun f hf ↦ ?_⟩
    exact eval_eq_zero_of_proj_eq_zero hq (hN.mono (by omega))
      (mem_stageKer.1 (d_mem_stageKer hf) (i, -1 - n) (by dsimp only; omega))
  · obtain rfl | hi := eq_or_ne i' i
    · obtain rfl | hn := eq_or_ne n (-1 - j)
      · simp
      · simp [HahnSeries.coeff_single_of_ne (show j ≠ -1 - n by omega),
          show -1 - n ≠ j by omega]
    · simp [hi, hi.symm]

variable {q}

/-- The residue pairing of a component of the value at `q` with a fixed Laurent series depends
continuously on the differential, for any topology on the coefficients. -/
theorem continuous_residueProductPairing_valueAt [TopologicalSpace R] (i : ι) (u : R⸨X⸩) :
    Continuous fun ξ : CompletedDifferential ι k ↦
      LaurentSeries.residueProductPairing R (valueAt q hq ξ i) u := by
  refine continuous_le_rng bot_le ?_
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let φ : CompletedDifferential ι k →+ R := .mk'
    (fun ξ ↦ LaurentSeries.residueProductPairing R (valueAt q hq ξ i) u) fun ξ η ↦ by simp
  refine continuous_of_continuousAt_zero φ ?_
  -- `ξ(q)` has order at least `M + N` if `ξ` vanishes in the stage `M + N`, and `u` at least `-N`
  obtain ⟨M, hM⟩ := id hq
  obtain ⟨N, hN⟩ := exists_isPoleBound fun _ : Unit ↦ u
  rw [ContinuousAt, map_zero, nhds_discrete R, tendsto_pure]
  filter_upwards [hasBasis_nhds_zero.mem_of_mem (i := M + N) trivial] with ξ hξ
  rw [AddMonoidHom.mk'_apply, LaurentSeries.residueProductPairing_apply,
    ← LaurentSeries.residueForm_apply]
  exact LaurentSeries.residueForm_eq_zero_of_mem_lattice
    (LaurentSeries.mem_lattice_iff.2 fun _ ↦
      coeff_valueAt_eq_zero_of_mem_stageKer q hq (hM.mono (by omega)) hξ i)
    (LaurentSeries.mem_lattice_iff.2 (isPoleBound_iff.1 hN ())) (by omega)

/-- The residue pairing of the value of the differential of the coordinate `q_(i,j)` with a tuple
`u` of Laurent series is the coefficient of `X ^ j` in the component `i` of `u`. -/
@[simp↓]
theorem sum_residueProductPairing_valueAt_d_coord [Fintype ι] (u : ι → R⸨X⸩) (i : ι) (j : ℤ) :
    ∑ l, LaurentSeries.residueProductPairing R (valueAt q hq (d ι k (coord i j)) l) (u l) =
      (u i).coeff j := by
  classical
  rw [valueAt_d, gradient_coord, Fintype.sum_eq_single i fun l hl ↦ by simp [hl]]
  simp [LaurentSeries.residueProductPairing_apply, HahnSeries.coeff_single_mul]

/-- **Cotangent vectors are given by the residue pairing.** Let `φ` be a continuous functional on
the continuous differentials over the evaluation at `q`, with values in a Hausdorff ring, and let
`u` be a tuple of Laurent series with the coefficients `φ (dq_(i,j))`. Then
`φ ξ = ∑ i, Res(ξ(q)_i u_i dX)`. -/
theorem apply_eq_sum_residueProductPairing [Fintype ι] [TopologicalSpace R] [T2Space R]
    {φ : CompletedDifferential ι k →ₛₗ[(eval (k := k) q hq : LaurentCoordinateAlgebra ι k →+* R)] R}
    (hφ : Continuous φ) {u : ι → R⸨X⸩} (hu : ∀ i j, φ (d ι k (coord i j)) = (u i).coeff j)
    (ξ : CompletedDifferential ι k) :
    φ ξ = ∑ i, LaurentSeries.residueProductPairing R (valueAt q hq ξ i) (u i) := by
  let ψ : CompletedDifferential ι k
      →ₛₗ[(eval (k := k) q hq : LaurentCoordinateAlgebra ι k →+* R)] R :=
    (∑ i, (LaurentSeries.residueProductPairing R).flip (u i) ∘ₗ LinearMap.proj i) ∘ₛₗ valueAt q hq
  have hψ (ξ) : ψ ξ = ∑ i, LaurentSeries.residueProductPairing R (valueAt q hq ξ i) (u i) := by
    simp [ψ]
  suffices h : φ = ψ by rw [h, hψ]
  -- `ψ` is continuous even for the discrete topology on `R`
  refine linearMap_ext_of_continuous hφ (continuous_le_rng bot_le ?_) fun i j ↦ ?_
  · let : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    rw [show ⇑ψ = _ from funext hψ]
    exact continuous_finsetSum _ fun i _ ↦ continuous_residueProductPairing_valueAt hq i (u i)
  · rw [hu, hψ, sum_residueProductPairing_valueAt_d_coord]

/-- Let `ψ` be a continuous linear map from the continuous differentials to the functions, and let
`u` be a tuple of Laurent series whose coefficients are the values of `ψ (dq_(i,j))` at `q`. Then
the value of `ψ ξ` at `q` is `∑ i, Res(ξ(q)_i u_i dX)`. -/
theorem eval_apply_eq_sum_residueProductPairing [Fintype ι]
    {ψ : CompletedDifferential ι k →ₗ[LaurentCoordinateAlgebra ι k] LaurentCoordinateAlgebra ι k}
    (hψ : Continuous ψ) {u : ι → R⸨X⸩}
    (hu : ∀ i j, eval q hq (ψ (d ι k (coord i j))) = (u i).coeff j)
    (ξ : CompletedDifferential ι k) :
    eval q hq (ψ ξ) = ∑ i, LaurentSeries.residueProductPairing R (valueAt q hq ξ i) (u i) := by
  -- with the discrete topology on `R`, which is Hausdorff, evaluation at `q` is continuous
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let φ := (eval (k := k) q hq : LaurentCoordinateAlgebra ι k →+* R).toSemilinearMap.comp ψ
  have hφ (ζ) : φ ζ = eval q hq (ψ ζ) := by simp [φ]
  rw [← hφ]
  exact apply_eq_sum_residueProductPairing hq
    (((continuous_eval hq).comp hψ).congr fun ζ ↦ (hφ ζ).symm) (fun i j ↦ (hφ _).trans (hu i j)) ξ

/-- **The differential with constant coefficients** `∑ v_(i,-1-j) dq_(i,j)` of a finite tuple `v` of
Laurent series over `k`. Its value at every tuple `q` is `v`
(`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.valueAt_const`). -/
def const [Finite ι] : (ι → k⸨X⸩) →ₗ[k] CompletedDifferential ι k where
  toFun v := ofCoeff (fun p ↦ algebraMap k _ ((v p.1).coeff (-1 - p.2))) <| by
    obtain ⟨B, hB⟩ := exists_isPoleBound v
    refine mem_completedDifferentialSubmodule.2 fun N ↦
      (Set.finite_univ.prod (Set.finite_Icc (-(N : ℤ)) B)).subset fun p ⟨hp, hne⟩ ↦
        ⟨trivial, hp, not_lt.1 fun h ↦ hne ?_⟩
    rw [isPoleBound_iff.1 hB _ _ (by omega), map_zero, map_zero]
  map_add' v w := by ext p; simp
  map_smul' c v := ext fun p ↦ by
    simp only [coeff_ofCoeff, RingHom.id_apply, ← algebraMap_smul (LaurentCoordinateAlgebra ι k) c,
      map_smul, smul_eq_mul, ← map_mul, Pi.smul_apply, HahnSeries.coeff_smul]

/-- The coefficients of the differential with constant coefficients `v`. -/
@[simp]
theorem coeff_const [Finite ι] (v : ι → k⸨X⸩) (p : ι × ℤ) :
    coeff p (const v) = algebraMap k _ ((v p.1).coeff (-1 - p.2)) := by
  simp [const]

/-- The value of the differential with constant coefficients `v` is `v`, at every tuple `q`. -/
@[simp]
theorem valueAt_const [Finite ι] (hq : ∃ N, IsPoleBound q N) (v : ι → k⸨X⸩) (i : ι) :
    valueAt q hq (const v) i = (v i).map (Algebra.ofId k R) := by
  ext n
  simp [Algebra.ofId_apply]

/-- For finitely many Laurent series over `k`, every tuple of Laurent series is the value at `q` of
a continuous differential. -/
theorem valueAt_surjective [Finite ι] {q : ι → k⸨X⸩} (hq : ∃ N, IsPoleBound q N) :
    Function.Surjective (valueAt (k := k) q hq) := fun v ↦
  ⟨const v, by ext; simp⟩

/-! ### The derivative of the value -/

section ValueDeriv

variable (q) (u : ι → R⸨X⸩) (hu : ∃ N, IsPoleBound u N)

/-- **The derivative at `q` in the direction `u` of the value of a continuous differential**: the
coefficient of `ε` in the value of `ξ` at `q + ε u`. For `ξ = ∑ f_(i,j) dq_(i,j)` it has the
components `∑ j, (d_q f_(i,j))(u) X ^ (-1 - j)`. -/
def valueDeriv : CompletedDifferential ι k →ₗ[k] ι → R⸨X⸩ where
  toFun ξ i := (valueAt (fun i ↦ (HahnSeries.dualNumberEquiv (A := R) R).symm
    (inl (q i) + inr (u i))) (by
      obtain ⟨M, hM⟩ := hq
      obtain ⟨N, hN⟩ := hu
      exact ⟨max M N, (hM.mono (le_max_left M N)).dualNumberEquiv_symm
        (hN.mono (le_max_right M N))⟩) ξ i).map (sndHom R R)
  map_add' ξ η := by ext i n; simp
  map_smul' r ξ := by ext i n; simp

/-- The coefficient of `X ^ n` in the component `i` of the derivative of the value of
`∑ f_(i,j) dq_(i,j)` is the derivative of `f_(i,-1-n)`. -/
@[simp]
theorem coeff_valueDeriv (ξ : CompletedDifferential ι k) (i : ι) (n : ℤ) :
    (valueDeriv q hq u hu ξ i).coeff n =
      (evalFirstOrder q u hq hu (coeff (i, -1 - n) ξ)).snd := by
  rw [evalFirstOrder_eq_eval, valueDeriv, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.map_coeff,
    coeff_valueAt, sndHom_apply]

/-- The derivative of the value is zero in the direction `0`. -/
@[simp]
theorem valueDeriv_zero_direction (h0 : ∃ N, IsPoleBound (0 : ι → R⸨X⸩) N)
    (ξ : CompletedDifferential ι k) : valueDeriv q hq 0 h0 ξ = 0 := by
  ext i n
  simp

/-- The derivative of the value is additive in the direction. -/
theorem valueDeriv_add_direction {u' : ι → R⸨X⸩} (hu' : ∃ N, IsPoleBound u' N)
    (huu' : ∃ N, IsPoleBound (u + u') N) (ξ : CompletedDifferential ι k) :
    valueDeriv q hq (u + u') huu' ξ = valueDeriv q hq u hu ξ + valueDeriv q hq u' hu' ξ := by
  ext i n
  simp [snd_evalFirstOrder_add_direction hq hu hu']

/-- The derivative of the value is homogeneous in the direction. -/
theorem valueDeriv_smul_direction (c : R) (hcu : ∃ N, IsPoleBound (c • u) N)
    (ξ : CompletedDifferential ι k) :
    valueDeriv q hq (c • u) hcu ξ = c • valueDeriv q hq u hu ξ := by
  ext i n
  simp [snd_evalFirstOrder_smul_direction hq hu]

/-- The derivative of the value is natural in the coefficients. -/
theorem valueDeriv_map {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (ξ : CompletedDifferential ι k) (i : ι) :
    valueDeriv (fun i ↦ (q i).map φ) (hq.imp fun _ hN ↦ hN.map φ) (fun i ↦ (u i).map φ)
      (hu.imp fun _ hN ↦ hN.map φ) ξ i = (valueDeriv q hq u hu ξ i).map φ := by
  ext n
  rw [HahnSeries.map_coeff, coeff_valueDeriv, coeff_valueDeriv, snd_evalFirstOrder_map hq hu]

/-- **The value at `q + e u` for a square-zero scalar `e`** is `ξ(q) + e ∂_u ξ(q)`. -/
theorem valueAt_add_C_mul {e : R} (he : e * e = 0)
    (hqu : ∃ N, IsPoleBound (fun i ↦ q i + HahnSeries.C e * u i) N)
    (ξ : CompletedDifferential ι k) (i : ι) :
    valueAt (fun i ↦ q i + HahnSeries.C e * u i) hqu ξ i =
      valueAt q hq ξ i + HahnSeries.C e * valueDeriv q hq u hu ξ i := by
  ext n
  rw [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, coeff_valueAt,
    coeff_valueAt, coeff_valueDeriv, eval_add_C_mul hq hu he, smul_eq_mul]

/-- **The Leibniz rule** `∂_u (f ξ)(q) = f(q) ∂_u ξ(q) + (d_q f)(u) ξ(q)`. -/
theorem valueDeriv_smul (f : LaurentCoordinateAlgebra ι k) (ξ : CompletedDifferential ι k) :
    valueDeriv q hq u hu (f • ξ) =
      eval q hq f • valueDeriv q hq u hu ξ + (evalFirstOrder q u hq hu f).snd • valueAt q hq ξ := by
  ext i n
  simp [mul_comm]

/-- The differentials of the coordinates have constant values. -/
@[simp]
theorem valueDeriv_d_coord (i : ι) (j : ℤ) :
    valueDeriv q hq u hu (d ι k (coord i j)) = 0 := by
  classical
  ext i' n
  rw [coeff_valueDeriv, coeff_d_coord]
  split_ifs <;> simp

end ValueDeriv

end TauCeti.LaurentCoordinateAlgebra.CompletedDifferential
