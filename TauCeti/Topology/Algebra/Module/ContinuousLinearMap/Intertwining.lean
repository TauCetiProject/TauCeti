/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.End.Aeval
public import TauCeti.LinearAlgebra.End.Split
import Mathlib.Algebra.Polynomial.Div
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Intertwining linear maps

A linear map `T : E →ₗ[R] F` between topological modules, possibly discontinuous, is
intertwined by continuous linear maps `Q` on `F` and `P` on `E` up to a continuous error when
`Q ∘ T - T ∘ P` is continuous. This file shows that such intertwining pairs are closed under
taking products. Exact intertwiners also intertwine the spectral operators `1 - a • u`, their
powers, and polynomials in the intertwined operators (`Function.Semiconj.aeval`). Polynomial
evaluation with zero constant coefficient commutes with extending an endomorphism along a
continuous linear retract, polynomial evaluation with constant coefficient `1` agrees with
`LinearMap.splitEnd`, and for any polynomial with invertible constant coefficient the
retraction and inclusion identify the kernels of the extended and original evaluations; no
complement is needed. Along a splitting `i r + j s = id` for which an operator is upper
triangular, the inclusion `i` intertwines its diagonal block with the operator. Maps
intertwining two operators and their perturbations intertwine the segments between them.

## Main results

* `LinearMap.continuous_comp_sub_comp_of_continuous_sub`: products of maps intertwining `T`
  up to continuous errors again intertwine `T` up to a continuous error.
* `Function.Semiconj.aeval`: a linear intertwiner intertwines every polynomial in the intertwined
  continuous endomorphisms; `ContinuousLinearMap.comp_aeval_eq_aeval_comp` is its composition
  form for continuous intertwiners.
* `ContinuousLinearMap.semiconj_of_split`: along a splitting, the inclusion of the first summand
  intertwines the diagonal block of an upper triangular operator with the operator.
* `ContinuousLinearMap.semiconj_left_of_retract`, `ContinuousLinearMap.semiconj_right_of_retract`:
  along a retract, the retraction and inclusion intertwine `i ∘ u ∘ r` and `u`.
* `ContinuousLinearMap.add_smul_comp_eq_comp_add_smul`: maps intertwining `A` with `A'` and
  `A + K` with `A' + K'` intertwine the segment `A + t K` with the segment `A' + t K'`.
* `ContinuousLinearMap.aeval_comp_comp_of_retract`: polynomial evaluation with zero constant
  coefficient commutes with extension along a retract.
* `ContinuousLinearMap.toLinearMap_aeval_comp_comp_eq_splitEnd`: along a retract, polynomial
  evaluation with constant coefficient `1` at `i ∘ u ∘ r` agrees as a linear map with
  `LinearMap.splitEnd` of its evaluation at `u`.
* `ContinuousLinearMap.kerAevalEquivOfRetract`: along a retract, the retraction and inclusion
  identify `ker P(i ∘ u ∘ r)` with `ker P(u)` whenever `P.coeff 0` is a unit.
-/

public section

namespace Function.Semiconj

variable {R M N : Type*} [CommRing R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N]
  {f : M →ₗ[R] N} {u : M →L[R] M} {v : N →L[R] N}

/-- A linear intertwiner also intertwines the associated spectral operators. -/
theorem one_sub_smul (hf : Function.Semiconj f u v) (a : R) :
    Function.Semiconj f (1 - a • u : M →L[R] M) (1 - a • v : N →L[R] N) := by
  intro x
  simp only [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul, hf x]

/-- A linear intertwiner intertwines every power of the associated spectral operators. -/
theorem one_sub_smul_pow (hf : Function.Semiconj f u v) (a : R) (n : ℕ) :
    Function.Semiconj f ((1 - a • u) ^ n : M →L[R] M)
      ((1 - a • v) ^ n : N →L[R] N) := by
  simpa only [FunLike.coe_pow_eq_iterate] using (hf.one_sub_smul a).iterate_right n

end Function.Semiconj

namespace LinearMap

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- If continuous linear maps `Q n` on `F` intertwine `T` with continuous linear maps `P n` on
`E` up to continuous errors `Q n ∘ T - T ∘ P n`, then so do the products
`V n = Q 0 ∘ ⋯ ∘ Q (n - 1)` and `U n = P 0 ∘ ⋯ ∘ P (n - 1)`. -/
theorem continuous_comp_sub_comp_of_continuous_sub (T : E →ₗ[R] F) (P : ℕ → E →L[R] E)
    (Q : ℕ → F →L[R] F)
    (hPQ : ∀ n, Continuous ((Q n : F →ₗ[R] F) ∘ₗ T - T ∘ₗ (P n : E →ₗ[R] E)))
    {U : ℕ → E →L[R] E} (hU0 : U 0 = ContinuousLinearMap.id R E)
    (hU : ∀ n, U (n + 1) = (U n).comp (P n)) {V : ℕ → F →L[R] F}
    (hV0 : V 0 = ContinuousLinearMap.id R F) (hV : ∀ n, V (n + 1) = (V n).comp (Q n)) (n : ℕ) :
    Continuous ((V n : F →ₗ[R] F) ∘ₗ T - T ∘ₗ (U n : E →ₗ[R] E)) := by
  induction n with
  | zero =>
    have : (V 0 : F →ₗ[R] F) ∘ₗ T - T ∘ₗ (U 0 : E →ₗ[R] E) = 0 := by
      ext
      simp [hV0, hU0]
    rw [this]
    exact continuous_zero
  | succ n ih =>
    have : (V (n + 1) : F →ₗ[R] F) ∘ₗ T - T ∘ₗ (U (n + 1) : E →ₗ[R] E) =
        (V n : F →ₗ[R] F) ∘ₗ ((Q n : F →ₗ[R] F) ∘ₗ T - T ∘ₗ (P n : E →ₗ[R] E)) +
          ((V n : F →ₗ[R] F) ∘ₗ T - T ∘ₗ (U n : E →ₗ[R] E)) ∘ₗ (P n : E →ₗ[R] E) := by
      ext
      simp [hV, hU]
    have h₁ : Continuous ((V n : F →ₗ[R] F) ∘ₗ
        ((Q n : F →ₗ[R] F) ∘ₗ T - T ∘ₗ (P n : E →ₗ[R] E))) :=
      (V n).continuous.comp (hPQ n)
    have h₂ : Continuous (((V n : F →ₗ[R] F) ∘ₗ T - T ∘ₗ (U n : E →ₗ[R] E)) ∘ₗ
        (P n : E →ₗ[R] E)) :=
      ih.comp (P n).continuous
    rw [this]
    exact h₁.add h₂

end LinearMap

namespace ContinuousLinearMap

/-- If `u` is upper triangular for a splitting `i r + j s = id`, that is `s u i = 0`, then `i`
intertwines the diagonal block `r u i` with `u`. -/
theorem semiconj_of_split {K M F N : Type*} [Semiring K] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] [Module K M] [AddCommMonoid F] [TopologicalSpace F]
    [Module K F] [AddCommMonoid N] [TopologicalSpace N] [Module K N] {u : M →L[K] M}
    (i : F →L[K] M) (r : M →L[K] F) (j : N →L[K] M) (s : M →L[K] N)
    (hsplit : i.comp r + j.comp s = .id K M) (htri : s.comp (u.comp i) = 0) :
    Function.Semiconj (i : F →ₗ[K] M) (r.comp (u.comp i)) u := fun x ↦ by
  simpa [show s (u (i x)) = 0 from congr($htri x)] using congr($hsplit (u (i x)))

/-- Along a continuous linear retract `r ∘ i = id`, the retraction `r` intertwines the
extended endomorphism `i ∘ u ∘ r` with `u`. -/
theorem semiconj_left_of_retract {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [TopologicalSpace M] [Module R M]
    [AddCommMonoid N] [TopologicalSpace N] [Module R N]
    {i : M →L[R] N} {r : N →L[R] M} (hri : r.comp i = .id R M) (u : M →L[R] M) :
    Function.Semiconj (r : N →ₗ[R] M) (i.comp (u.comp r)) u := fun y ↦ by
  have hri' : r (i (u (r y))) = u (r y) := DFunLike.congr_fun hri (u (r y))
  simpa only [coe_coe, comp_apply] using hri'

/-- Along a continuous linear retract `r ∘ i = id`, the inclusion `i` intertwines `u` with the
extended endomorphism `i ∘ u ∘ r`. -/
theorem semiconj_right_of_retract {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [TopologicalSpace M] [Module R M]
    [AddCommMonoid N] [TopologicalSpace N] [Module R N]
    {i : M →L[R] N} {r : N →L[R] M} (hri : r.comp i = .id R M) (u : M →L[R] M) :
    Function.Semiconj (i : M →ₗ[R] N) u (i.comp (u.comp r)) := fun x ↦ by
  have hri' : r (i x) = x := DFunLike.congr_fun hri x
  simpa only [coe_coe, comp_apply] using congrArg (fun z ↦ i (u z)) hri'.symm

variable {R M N : Type*} [CommSemiring R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N]

/-- Forgetting continuity commutes with polynomial evaluation. -/
@[simp]
theorem toLinearMap_aeval (u : M →L[R] M) (p : Polynomial R) :
    (Polynomial.aeval u p).toLinearMap = Polynomial.aeval u.toLinearMap p := by
  simpa only [Polynomial.map_id, toLinearMapRingHom_apply] using
    Polynomial.map_aeval_eq_aeval_map (ψ := toLinearMapRingHom)
      (φ := RingHom.id R) (by ext x; rfl) p u

/-- Scaling a polynomial by a unit of the coefficient ring preserves the kernel of its evaluation
at a continuous linear endomorphism. -/
theorem ker_toLinearMap_aeval_units_smul (u : M →L[R] M) (c : Rˣ) (P : Polynomial R) :
    LinearMap.ker (Polynomial.aeval u (c • P)).toLinearMap =
      LinearMap.ker (Polynomial.aeval u P).toLinearMap := by
  rw [Units.smul_def, map_smul, toLinearMap_smul, ← Units.smul_def, LinearMap.ker_units_smul]

end ContinuousLinearMap

namespace Function.Semiconj

variable {R M N : Type*} [CommSemiring R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N]
  {f : M →ₗ[R] N} {u : M →L[R] M} {v : N →L[R] N}

/-- A linear intertwiner intertwines every polynomial in the intertwined endomorphisms. -/
theorem aeval (hf : Function.Semiconj f u v) (P : Polynomial R) :
    Function.Semiconj f (Polynomial.aeval u P) (Polynomial.aeval v P) := by
  have hP : (Polynomial.aeval v P).toLinearMap.comp f =
      f.comp (Polynomial.aeval u P).toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_aeval, ContinuousLinearMap.toLinearMap_aeval]
    exact Module.End.aeval_comp_of_comp_eq (LinearMap.ext fun x ↦ (hf x).symm) P
  intro x
  exact (LinearMap.congr_fun hP x).symm

end Function.Semiconj

namespace ContinuousLinearMap

variable {R M N : Type*} [CommSemiring R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N]

/-- **Polynomials in intertwined operators**, in composition form: if `A ∘ u = v ∘ A`, then
`A ∘ P(u) = P(v) ∘ A` for every polynomial `P` (`Function.Semiconj.aeval`). -/
theorem comp_aeval_eq_aeval_comp {A : M →L[R] N} {u : M →L[R] M} {v : N →L[R] N}
    (h : A.comp u = v.comp A) (P : Polynomial R) :
    A.comp (Polynomial.aeval u P) = (Polynomial.aeval v P).comp A :=
  ext <| Function.Semiconj.aeval (f := (A : M →ₗ[R] N)) (DFunLike.congr_fun h) P

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {R M N : Type*} [CommSemiring R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N]

/-- Extending an endomorphism along a retract commutes with evaluating a polynomial whose
constant coefficient is zero. The condition ensures that the polynomial also vanishes on the
kernel of the retraction. -/
theorem aeval_comp_comp_of_retract {i : M →L[R] N} {r : N →L[R] M}
    (hri : r.comp i = .id R M) (u : M →L[R] M) {B : Polynomial R} (hB0 : B.coeff 0 = 0) :
    Polynomial.aeval (i.comp (u.comp r)) B = i.comp ((Polynomial.aeval u B).comp r) := by
  obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 hB0
  have hQ : (Polynomial.aeval u Q).comp r =
      r.comp (Polynomial.aeval (i.comp (u.comp r)) Q) := by
    ext y
    exact ((semiconj_left_of_retract hri u).aeval Q y).symm
  simp only [map_mul, Polynomial.aeval_X, mul_def, comp_assoc]
  rw [← hQ]

/-- Along a continuous linear retract `r ∘ i = id`, evaluating a polynomial with constant
coefficient `1` at the extended endomorphism `i ∘ u ∘ r` agrees as a linear map with
`LinearMap.splitEnd` of its evaluation at `u`. -/
theorem toLinearMap_aeval_comp_comp_eq_splitEnd {i : M →L[R] N} {r : N →L[R] M}
    (hri : r.comp i = .id R M) (u : M →L[R] M) {Q : Polynomial R} (hQ0 : Q.coeff 0 = 1) :
    (Polynomial.aeval (i.comp (u.comp r)) Q).toLinearMap =
      LinearMap.splitEnd r.toLinearMap i.toLinearMap
        ((toLinearMap_comp r i).symm.trans (ContinuousLinearMap.coe_eq_id.mpr hri))
        (Polynomial.aeval u Q).toLinearMap := by
  have hQ : Q = Polynomial.X * Q.divX + 1 := by
    simpa [hQ0] using (Polynomial.X_mul_divX_add Q).symm
  have hB : (Polynomial.aeval (i.comp (u.comp r)) (Polynomial.X * Q.divX)).toLinearMap =
      i.toLinearMap ∘ₗ (Polynomial.aeval u (Polynomial.X * Q.divX)).toLinearMap ∘ₗ
        r.toLinearMap := by
    simpa only [toLinearMap_comp] using congrArg ContinuousLinearMap.toLinearMap
      (aeval_comp_comp_of_retract hri u (B := Polynomial.X * Q.divX) (by simp))
  have hu : (Polynomial.aeval u (Polynomial.X * Q.divX)).toLinearMap =
      (Polynomial.aeval u Q).toLinearMap - 1 := by
    apply eq_sub_of_add_eq
    simpa only [map_add, map_one, toLinearMap_add, toLinearMap_one] using
      (congrArg (fun p : Polynomial R ↦ (Polynomial.aeval u p).toLinearMap) hQ).symm
  have hN : (Polynomial.aeval (i.comp (u.comp r)) Q).toLinearMap =
      1 + i.toLinearMap ∘ₗ ((Polynomial.aeval u Q).toLinearMap - 1) ∘ₗ r.toLinearMap := by
    conv_lhs => rw [hQ]
    rw [map_add, map_one, toLinearMap_add, toLinearMap_one, hB, hu, add_comm]
  rw [hN, LinearMap.splitEnd_eq_one_add]

/-- Along a continuous linear retract `r ∘ i = id`, if a polynomial `P` has invertible constant
coefficient, then `r` and `i` identify `ker P(i ∘ u ∘ r)` with `ker P(u)` as topological
modules. -/
noncomputable def kerAevalEquivOfRetract {i : M →L[R] N} {r : N →L[R] M}
    (hri : r.comp i = .id R M) (u : M →L[R] M) {P : Polynomial R} (hP : IsUnit (P.coeff 0)) :
    LinearMap.ker ((Polynomial.aeval (i.comp (u.comp r)) P : N →L[R] N) : N →ₗ[R] N) ≃L[R]
      LinearMap.ker ((Polynomial.aeval u P : M →L[R] M) : M →ₗ[R] M) :=
  have hQ0 : (hP.unit⁻¹ • P).coeff 0 = 1 := by simp [Units.smul_def, smul_eq_mul]
  let e :=
    ((LinearEquiv.ofEq _ _
        ((ker_toLinearMap_aeval_units_smul (i.comp (u.comp r)) hP.unit⁻¹ P).symm.trans
          (congrArg LinearMap.ker (toLinearMap_aeval_comp_comp_eq_splitEnd hri u hQ0)))).trans
      (LinearMap.kerSplitEndEquiv r.toLinearMap i.toLinearMap
        ((toLinearMap_comp r i).symm.trans (ContinuousLinearMap.coe_eq_id.mpr hri))
        ((Polynomial.aeval u (hP.unit⁻¹ • P) : M →L[R] M) : M →ₗ[R] M))).trans
      (LinearEquiv.ofEq _ _ (ker_toLinearMap_aeval_units_smul u hP.unit⁻¹ P))
  have he (x) : (e x : M) = r x := by simp [e, LinearMap.coe_kerSplitEndEquiv_apply]
  have he_symm (y) : (e.symm y : N) = i y := by
    simp [e, LinearMap.coe_kerSplitEndEquiv_symm_apply]
  have hr : ∀ x ∈ LinearMap.ker ((Polynomial.aeval (i.comp (u.comp r)) P : N →L[R] N) :
      N →ₗ[R] N), r x ∈ LinearMap.ker ((Polynomial.aeval u P : M →L[R] M) : M →ₗ[R] M) :=
    fun x hx ↦ he ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).property
  have hi : ∀ y ∈ LinearMap.ker ((Polynomial.aeval u P : M →L[R] M) : M →ₗ[R] M),
      i y ∈ LinearMap.ker ((Polynomial.aeval (i.comp (u.comp r)) P : N →L[R] N) :
        N →ₗ[R] N) :=
    fun y hy ↦ he_symm ⟨y, hy⟩ ▸ (e.symm ⟨y, hy⟩).property
  ContinuousLinearEquiv.ofContinuousLinearMap (r.restrict hr) (i.restrict hi)
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext (by simpa using DFunLike.congr_fun hri (y : M)))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
      have hx := congrArg Subtype.val (e.symm_apply_apply x)
      rwa [he_symm, he] at hx)

/-- The forward map of `kerAevalEquivOfRetract` applies the retraction `r`. -/
@[simp]
theorem coe_kerAevalEquivOfRetract_apply {i : M →L[R] N} {r : N →L[R] M}
    (hri : r.comp i = .id R M) (u : M →L[R] M) {P : Polynomial R} (hP : IsUnit (P.coeff 0))
    (x : LinearMap.ker ((Polynomial.aeval (i.comp (u.comp r)) P : N →L[R] N) : N →ₗ[R] N)) :
    (kerAevalEquivOfRetract hri u hP x : M) = r x := by
  simp [kerAevalEquivOfRetract]

/-- The inverse map of `kerAevalEquivOfRetract` applies the inclusion `i`. -/
@[simp]
theorem coe_kerAevalEquivOfRetract_symm_apply {i : M →L[R] N} {r : N →L[R] M}
    (hri : r.comp i = .id R M) (u : M →L[R] M) {P : Polynomial R} (hP : IsUnit (P.coeff 0))
    (x : LinearMap.ker ((Polynomial.aeval u P : M →L[R] M) : M →ₗ[R] M)) :
    ((kerAevalEquivOfRetract hri u hP).symm x : N) = i x := by
  simp [kerAevalEquivOfRetract]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {R G H G' H' : Type*} [CommRing R]
  [AddCommGroup G] [Module R G] [TopologicalSpace G]
  [AddCommGroup H] [Module R H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [ContinuousConstSMul R H]
  [AddCommGroup G'] [Module R G'] [TopologicalSpace G']
  [AddCommGroup H'] [Module R H'] [TopologicalSpace H'] [IsTopologicalAddGroup H']
  [ContinuousConstSMul R H']

/-- If `e₁` and `e₂` intertwine `A` with `A'` and `A + K` with `A' + K'`, they intertwine the
segment `A + t K` with the segment `A' + t K'` at every time `t`. -/
theorem add_smul_comp_eq_comp_add_smul {A K : G →L[R] H} {A' K' : G' →L[R] H'}
    (e₁ : G →L[R] G') (e₂ : H →L[R] H') (hAe : A' ∘L e₁ = e₂ ∘L A)
    (hBe : (A' + K') ∘L e₁ = e₂ ∘L (A + K)) (t : R) :
    (A' + t • K') ∘L e₁ = e₂ ∘L (A + t • K) := by
  have hK : K' ∘L e₁ = e₂ ∘L K := by
    rw [add_comp, comp_add, hAe] at hBe
    exact add_left_cancel hBe
  rw [add_comp, smul_comp, hK, hAe, comp_add, comp_smul]

end ContinuousLinearMap
