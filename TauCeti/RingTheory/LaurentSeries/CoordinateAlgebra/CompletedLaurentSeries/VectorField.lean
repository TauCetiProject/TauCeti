/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.Derivation
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.Topology
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Basic
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.FirstOrder

/-!
# Vector fields on the space of tuples of Laurent series

Let `ι` be a finite type and let `A = LaurentCoordinateAlgebra ι k` be the algebra of functions of
an `ι`-tuple `q` of Laurent series, with the coordinates `q_(i,j)`. A vector field on the space of
these tuples assigns to `q` a tangent vector, which is again an `ι`-tuple of Laurent series. Its
value at the universal tuple is a tuple `v` of completed Laurent series over `A`
(`TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries`). This file identifies these tuples with
the continuous derivations of `A` over `k`: the vector field `v` acts on functions by

`(D_v f)(q) = d/dε f(q + ε v(q))`,

and `D_v` is the only continuous derivation for which `D_v q_(i,j)` is the coefficient of `t ^ j` in
`v_i`.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.vectorField`: the derivation `D_v`, linear in `v` over `A`.
* `TauCeti.LaurentCoordinateAlgebra.residueFunctional`: the linear function `q ↦ Res(a q_i dt)`, for
  a Laurent series `a` over `k`.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.continuous_vectorField_uncurry`: `D_v f` is jointly continuous
  in `v` and `f`.
* `TauCeti.LaurentCoordinateAlgebra.vectorField_mapDerivation_universalTuple`: every continuous
  derivation is a vector field.
* `TauCeti.LaurentCoordinateAlgebra.evalFirstOrder_mapCoeff_eq`: the values of `D_v f`.
* `TauCeti.LaurentCoordinateAlgebra.lie_vectorField`: the commutator of two vector fields.
* `TauCeti.LaurentCoordinateAlgebra.gradient_residueFunctional` and
  `TauCeti.LaurentCoordinateAlgebra.vectorField_residueFunctional`: the function `Res(a q_i dt)` has
  the constant gradient `a` in the component `i`, and its derivative along `v` is `Res(a v_i dt)`.
-/

public section

noncomputable section

open Filter Topology TrivSqZeroExt
open scoped LaurentSeries

namespace TauCeti.LaurentCoordinateAlgebra

open CompletedLaurentSeries

variable {ι k : Type*} [CommRing k] [Finite ι]

local notation "𝒜" => LaurentCoordinateAlgebra ι k
local notation "ℱ" => CompletedLaurentSeries ι k

/-- The coefficients of `t ^ j` in the members of a finite tuple tend to zero as `j → -∞`, uniformly
in the member and locally uniformly in the tuple. -/
private theorem tendsto_coeff_uncurry (v₀ : ι → ℱ) :
    Tendsto (fun y : (ι × ℤ) × (ι → ℱ) ↦ coeff y.1.2 (y.2 y.1.1)) (comap Prod.snd atBot ×ˢ 𝓝 v₀)
      (𝓝 0) := by
  refine hasBasis_nhds_zero.tendsto_right_iff.2 fun N _ ↦ ?_
  choose M hM using fun i ↦ exists_mem_lattice N (v₀ i)
  obtain ⟨B, hB⟩ := (Set.finite_range M).bddBelow
  have hv : ∀ᶠ v in 𝓝 v₀, ∀ i, v i ∈ lattice ι k N B :=
    eventually_all.2 fun i ↦ ((continuous_apply i).tendsto v₀).eventually <|
      (isOpen_lattice N B).mem_nhds <| lattice_anti le_rfl (hB ⟨i, rfl⟩) (hM i)
  filter_upwards [((eventually_lt_atBot B).comap _).prod_mk hv] with ⟨p, v⟩ ⟨hp, hv⟩
  exact mem_lattice_iff.1 (hv p.1) _ hp

private theorem tendsto_coeff_comap_snd (v : ι → ℱ) :
    Tendsto (fun p : ι × ℤ ↦ coeff p.2 (v p.1)) (comap Prod.snd atBot) (𝓝 0) :=
  (tendsto_coeff_uncurry v).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The derivation of a vector field, before it is known to be linear in the vector field. -/
private def vectorFieldAux (v : ι → ℱ) : Derivation k 𝒜 𝒜 :=
  (CompletedDifferential.lift (.id 𝒜) (fun _ ↦ exists_nat_forall_mul_mem_of_mem_nhds_zero) _
    (tendsto_coeff_comap_snd v)).compDer (d ι k)

private theorem vectorFieldAux_apply (v : ι → ℱ) (f : 𝒜) :
    vectorFieldAux v f = CompletedDifferential.lift (.id 𝒜)
      (fun _ ↦ exists_nat_forall_mul_mem_of_mem_nhds_zero) _
        (tendsto_coeff_comap_snd v) (d ι k f) :=
  rfl

private theorem continuous_vectorFieldAux_uncurry :
    Continuous fun y : (ι → ℱ) × 𝒜 ↦ vectorFieldAux y.1 y.2 := by
  simp only [vectorFieldAux_apply]
  exact (CompletedDifferential.continuous_lift_uncurry _ tendsto_coeff_comap_snd
    tendsto_coeff_uncurry fun p ↦ (continuous_coeff p.2).comp (continuous_apply p.1)).comp
    (continuous_id.prodMap continuous_d)

private theorem continuous_vectorFieldAux (v : ι → ℱ) : Continuous (vectorFieldAux v) :=
  continuous_vectorFieldAux_uncurry.comp (.prodMk_right v)

private theorem vectorFieldAux_coord (v : ι → ℱ) (i : ι) (j : ℤ) :
    vectorFieldAux v (coord i j) = coeff j (v i) := by
  rw [vectorFieldAux_apply, CompletedDifferential.lift_d_coord]

/-- **The derivation of a vector field.** A finite tuple `v` of completed Laurent series over the
functions of tuples `q` of Laurent series is a vector field `q ↦ v(q)`. It defines the derivation
`f ↦ D_v f`, where `(D_v f)(q)` is the derivative of `f` at `q` in the direction `v(q)`
(`TauCeti.LaurentCoordinateAlgebra.evalFirstOrder_mapCoeff_eq`). -/
def vectorField : (ι → ℱ) →ₗ[𝒜] Derivation k 𝒜 𝒜 where
  toFun := vectorFieldAux
  map_add' v w := derivation_ext_of_continuous (continuous_vectorFieldAux _)
    ((continuous_vectorFieldAux v).add (continuous_vectorFieldAux w)) fun i j ↦ by
      simp only [vectorFieldAux_coord, _root_.add_apply, Pi.add_apply, map_add]
  map_smul' f v := derivation_ext_of_continuous (continuous_vectorFieldAux _)
    ((continuous_vectorFieldAux v).const_smul f) fun i j ↦ by
      simp only [vectorFieldAux_coord, _root_.smul_apply, Pi.smul_apply, map_smul, RingHom.id_apply]

/-- **The derivative of a function along a vector field is jointly continuous** in the vector field
and in the function. -/
theorem continuous_vectorField_uncurry :
    Continuous fun y : (ι → ℱ) × 𝒜 ↦ vectorField y.1 y.2 :=
  continuous_vectorFieldAux_uncurry

/-- The derivation of a vector field is continuous. -/
@[fun_prop]
theorem continuous_vectorField (v : ι → ℱ) : Continuous (vectorField v) :=
  continuous_vectorFieldAux v

/-- The derivative of the coordinate `q_(i,j)` along `v` is the coefficient of `t ^ j` in `v i`. -/
@[simp]
theorem vectorField_coord (v : ι → ℱ) (i : ι) (j : ℤ) :
    vectorField v (coord i j) = coeff j (v i) :=
  vectorFieldAux_coord v i j

/-- The derivative of the universal tuple along the vector field `v` is `v`. -/
@[simp]
theorem mapDerivation_vectorField_universalTuple (v : ι → ℱ) (i : ι) :
    mapDerivation (vectorField v) (continuous_vectorField v) (universalTuple k i) = v i :=
  CompletedLaurentSeries.ext fun j ↦ by simp

/-- A vector field is determined by its derivation. -/
theorem vectorField_injective : Function.Injective (vectorField (ι := ι) (k := k)) :=
  fun v w h ↦ funext fun i ↦ CompletedLaurentSeries.ext fun j ↦ by
    rw [← vectorField_coord, h, vectorField_coord]

/-- **Every continuous derivation is a vector field**, whose value at the universal tuple is the
derivative of this tuple. -/
@[simp]
theorem vectorField_mapDerivation_universalTuple (D : Derivation k 𝒜 𝒜) (hD : Continuous D) :
    vectorField (fun i ↦ mapDerivation D hD (universalTuple k i)) = D :=
  derivation_ext_of_continuous (continuous_vectorField _) hD fun i j ↦ by simp

/-- **The commutator of two vector fields** `v` and `w` is the derivative of `w` along `v` minus the
derivative of `v` along `w`. -/
theorem lie_vectorField (v w : ι → ℱ) :
    ⁅vectorField v, vectorField w⁆ =
      vectorField fun i ↦ mapDerivation (vectorField v) (continuous_vectorField v) (w i) -
        mapDerivation (vectorField w) (continuous_vectorField w) (v i) :=
  derivation_ext_of_continuous
    ((continuous_congr <| Derivation.commutator_apply (D1 := vectorField v)
        (D2 := vectorField w)).2 <|
      ((continuous_vectorField v).comp (continuous_vectorField w)).sub
        ((continuous_vectorField w).comp (continuous_vectorField v)))
    (continuous_vectorField _) fun i j ↦ by simp [Derivation.commutator_apply]

/-- **The values of the derivative along a vector field.** Let `v(q)` be the value at `q` of the
vector field `v`. Then `f(q + ε v(q)) = f(q) + ε (D_v f)(q)`. -/
theorem evalFirstOrder_mapCoeff_eq {R : Type*} [CommRing R] [Algebra k R] {q : ι → R⸨X⸩}
    (hq : ∃ N, IsPoleBound q N) (v : ι → ℱ) (f : 𝒜) :
    evalFirstOrder q (fun i ↦ mapCoeff (eval (k := k) q hq)
        (hq.imp fun _ hN _ ↦ eval_eq_zero_of_proj_eq_zero hq hN) (v i)) hq
        (exists_isPoleBound _) f =
      inl (eval q hq f) + inr (eval q hq (vectorField v f)) :=
  evalFirstOrder_eq_of_derivation _ _ _ (continuous_vectorField v) (fun i j ↦ by simp) f

/-! ### The linear functions -/

section ResidueFunctional

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

omit [Finite ι]

/-- **The linear function `q ↦ Res(a q_i dt)`** of the `i`-th member of a tuple `q`, for a Laurent
series `a` over `k`. It is the convergent sum of the functions `a_j q_(i,-1-j)`
(`TauCeti.LaurentCoordinateAlgebra.hasSum_residueFunctional`). For functions of connections with
values in a Lie algebra, the corresponding linear functions are
`TauCeti.CurrentAlgebra.hamiltonian`. -/
def residueFunctional (i : ι) : k⸨X⸩ →ₗ[k] 𝒜 :=
  ((coeff (-1)).restrictScalars k ∘ₗ LinearMap.mulRight k (universalTuple k i)) ∘ₗ
    (ofLaurentSeries ι k).toLinearMap

theorem residueFunctional_apply (i : ι) (a : k⸨X⸩) :
    residueFunctional i a = coeff (-1) (ofLaurentSeries ι k a * universalTuple k i) :=
  (rfl)

/-- The expansion of the function `Res(a q_i dt)` in the coordinates. -/
theorem hasSum_residueFunctional (i : ι) (a : k⸨X⸩) :
    HasSum (fun j : ℤ ↦ a.coeff j • coord i (-1 - j)) (residueFunctional i a) := by
  simpa [residueFunctional_apply, ← Algebra.smul_def] using
    hasSum_coeff_mul (ofLaurentSeries ι k a) (universalTuple k i) (-1)

/-- For a monomial `a`, the function `Res(a q_i dt)` is a coordinate. -/
@[simp]
theorem residueFunctional_single (i : ι) (n : ℤ) (c : k) :
    residueFunctional i (HahnSeries.single n c) = c • coord i (-1 - n) := by
  rw [residueFunctional_apply, coeff_ofLaurentSeries_single_mul, coeff_universalTuple]

/-- The function `Res(a q_i dt)` depends continuously on `a`. -/
theorem continuous_residueFunctional (i : ι) :
    Continuous fun a : HahnModule ℤ k k ↦ residueFunctional i ((HahnModule.of k).symm a) := by
  simp only [residueFunctional_apply]
  exact (continuous_coeff (-1)).comp ((continuous_ofLaurentSeries ι k).mul continuous_const)

section Value

variable {R : Type*} [CommRing R] [Algebra k R] {q u : ι → R⸨X⸩} (hq : ∃ N, IsPoleBound q N)
  (hu : ∃ N, IsPoleBound u N) (i : ι) (a : k⸨X⸩)

/-- The value of the function `Res(a q_i dt)`. -/
@[simp]
theorem eval_residueFunctional :
    eval q hq (residueFunctional i a) =
      LaurentSeries.residueProductPairing R (HahnSeries.mapAlgHom (Algebra.ofId k R) a) (q i) := by
  rw [residueFunctional_apply, ← coeff_mapCoeff (eval (k := k) q hq)
      (hq.imp fun _ hN _ ↦ eval_eq_zero_of_proj_eq_zero hq hN), map_mul, mapCoeff_ofLaurentSeries,
    mapCoeff_eval_universalTuple, LaurentSeries.residueProductPairing_apply]

/-- The function `Res(a q_i dt)` is linear: its value at `q + ε u` is
`Res(a q_i dt) + ε Res(a u_i dt)`. -/
@[simp]
theorem evalFirstOrder_residueFunctional :
    evalFirstOrder q u hq hu (residueFunctional i a) =
      inl (LaurentSeries.residueProductPairing R
          (HahnSeries.mapAlgHom (Algebra.ofId k R) a) (q i)) +
        inr (LaurentSeries.residueProductPairing R
          (HahnSeries.mapAlgHom (Algebra.ofId k R) a) (u i)) := by
  have ha : HahnSeries.mapAlgHom (Algebra.ofId k (DualNumber R)) a =
      (HahnSeries.dualNumberEquiv (A := R) R).symm
        (inl (HahnSeries.mapAlgHom (Algebra.ofId k R) a)) := by
    ext j <;> simp [Algebra.ofId_apply, algebraMap_eq_inl']
  rw [evalFirstOrder_eq_eval _ _ (by
    obtain ⟨M, hM⟩ := hq
    obtain ⟨N, hN⟩ := hu
    exact ⟨M ⊔ N, (hM.mono le_sup_left).dualNumberEquiv_symm (hN.mono le_sup_right)⟩),
    eval_residueFunctional, LaurentSeries.residueProductPairing_apply, ha,
    ← map_mul (HahnSeries.dualNumberEquiv (A := R) R).symm, HahnSeries.coeff_dualNumberEquiv_symm]
  simp [LaurentSeries.residueProductPairing_apply]

/-- **The gradient of the function `Res(a q_i dt)`** is the constant `a` in the component `i`. -/
@[simp]
theorem gradient_residueFunctional [DecidableEq ι] :
    gradient q hq (residueFunctional i a) =
      Pi.single i (HahnSeries.mapAlgHom (Algebra.ofId k R) a) := by
  ext i' n
  rw [coeff_gradient, evalFirstOrder_residueFunctional]
  obtain rfl | hi := eq_or_ne i' i
  · have h := HahnSeries.coeff_mul_single_add (r := (1 : R))
      (x := HahnSeries.mapAlgHom (Algebra.ofId k R) a) (a := n) (b := -1 - n)
    rw [add_sub_cancel] at h
    simp [LaurentSeries.residueProductPairing_apply, h, Algebra.algebraMap_eq_smul_one]
  · simp [hi, hi.symm]

end Value

/-- The derivative of the linear function `Res(a q_i dt)` along a vector field `v` is
`Res(a v_i dt)`. -/
@[simp]
theorem vectorField_residueFunctional [Finite ι] (v : ι → ℱ) (i : ι) (a : k⸨X⸩) :
    vectorField v (residueFunctional i a) = coeff (-1) (ofLaurentSeries ι k a * v i) := by
  rw [residueFunctional_apply, ← coeff_mapDerivation _ (continuous_vectorField v),
    Derivation.leibniz]
  simp

end ResidueFunctional

end TauCeti.LaurentCoordinateAlgebra
