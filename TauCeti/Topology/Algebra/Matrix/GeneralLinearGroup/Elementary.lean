/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.Topology.Homotopy.HomotopyClassGroup.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Elementary matrices of continuous functions are nullhomotopic

Let `R` be a topological ring and `X` a topological space. An invertible matrix `g` over the ring
`C(X, R)` of continuous functions is a family of invertible matrices over `R` depending
continuously on a point of `X`: evaluating its entries at `x` gives the continuous map
`ContinuousMap.evalGL g : C(X, GL n R)`, and `ContinuousMap.evalGL` is a group homomorphism.

When `R` is a topological real vector space, as for `ℝ` or `ℂ`, scaling the coefficient of an
elementary matrix `1 + a Eᵢⱼ` gives the homotopy `(t, x) ↦ 1 + (1 - t) a(x) Eᵢⱼ` from its
evaluation to the constant map `1`. Since pointwise products and inverses of nullhomotopic maps
into the topological group `GL n R` are nullhomotopic, the evaluation of every matrix in the
elementary subgroup `E n C(X, R)` is nullhomotopic. Since ring maps carry elementary matrices to
elementary matrices, the same holds for elementary matrices over any ring mapping to `C(X, R)`.
If moreover the evaluation equals `1` at a basepoint `x₀`, the nullhomotopy can be chosen
relative to `x₀`.

Contrapositively, an invertible matrix over a ring of continuous functions whose evaluation is not
nullhomotopic is not elementary. For `X` the circle this is how loops of matrices detect
nontrivial classes in algebraic `K₁`, as for the rotation matrix over the coordinate ring of the
real circle.

## Main definitions

* `ContinuousMap.evalGL`: the homomorphism `GL n C(X, R) →* C(X, GL n R)` evaluating the entries
  pointwise.

## Main results

* `TauCeti.continuous_transvectionUnit`: the elementary matrix `1 + a Eᵢⱼ` depends continuously
  on `a`.
* `TauCeti.elementarySubgroup_le_of_normal_of_isOpen`: over a nondiscrete topological division
  ring, an open normal subgroup of `GL n D` contains the elementary matrices.
* `ContinuousMap.exists_evalGL_prodMk_eq`: over a weakly locally compact `X`, a continuous family of
  invertible matrices over `C(X, R)` with parameter in `T`, for instance a path, is the family of
  slices of an invertible matrix over `C(X × T, R)`.
* `ContinuousMap.evalGL_homotopic_one_of_mem_elementarySubgroup`: the evaluation of an elementary
  matrix over `C(X, R)` is homotopic to the constant map `1`.
* `ContinuousMap.evalGL_homotopicRel_one_of_mem_elementarySubgroup`: if moreover it equals `1`
  at `x₀`, it is homotopic to `1` relative to `x₀`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Example 1.5.4.
-/

public section

open Matrix
open scoped Topology

namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [TopologicalSpace R] [ContinuousNeg R]

/-- The elementary matrix `1 + a Eᵢⱼ` depends continuously on its coefficient `a`. -/
@[fun_prop]
theorem continuous_transvectionUnit {i j : n} (hij : i ≠ j) :
    Continuous (transvectionUnit hij : R → GL n R) := by
  -- every entry of `1 ± a Eᵢⱼ` is constant, `a` or `-a`
  refine Units.continuous_iff.2
    ⟨continuous_matrix fun k l ↦ ?_, continuous_matrix fun k l ↦ ?_⟩ <;>
  · simp only [Function.comp_def, transvectionUnit_inv, coe_transvectionUnit_eq_one_add_single,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases h : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h
      simp only [hij, ite_false, and_self, ite_true, zero_add]
      fun_prop
    · simp only [h, ite_false, add_zero]
      fun_prop

/-- A ring homomorphism with dense range approximates every elementary matrix by invertible
matrices over its source ring. -/
theorem _root_.DenseRange.elementarySubgroup_le_topologicalClosure_range_map {A : Type*} [Ring A]
    {S : Type*} [Ring S] [TopologicalSpace S] [IsTopologicalRing S] {f : A →+* S}
    (hf : DenseRange f) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    elementarySubgroup ι S ≤
      (Units.map (f.mapMatrix (m := ι)).toMonoidHom).range.topologicalClosure := by
  refine elementarySubgroup_le_iff.2 fun i j hij c ↦
    map_mem_closure (continuous_transvectionUnit hij) (hf c) ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨transvectionUnit hij a, f.unitsMap_mapMatrix_transvectionUnit hij a⟩

/-- **An open normal subgroup of `GLₙ` over a nondiscrete topological division ring contains the
elementary subgroup.** It contains `1 + a Eᵢⱼ` for `a` near `0`, and conjugation by diagonal
matrices rescales `a`. -/
theorem elementarySubgroup_le_of_normal_of_isOpen {D : Type*} [DivisionRing D] [TopologicalSpace D]
    [ContinuousNeg D] [SeparatelyContinuousMul D] [(𝓝[≠] (0 : D)).NeBot]
    {N : Subgroup (GL n D)} [N.Normal] (hN : IsOpen (N : Set (GL n D))) :
    elementarySubgroup n D ≤ N := by
  refine elementarySubgroup_le_iff.2 fun i j hij c ↦ ?_
  have hc : Continuous fun t : D ↦ transvectionUnit hij (t * c) :=
    (continuous_transvectionUnit hij).comp (continuous_mul_const c)
  have hnhds : ∀ᶠ t in 𝓝[≠] (0 : D), transvectionUnit hij (t * c) ∈ N :=
    nhdsWithin_le_nhds ((hN.preimage hc).mem_nhds (by simp))
  obtain ⟨t, ht, ht0 : t ≠ 0⟩ := (hnhds.and self_mem_nhdsWithin).exists
  have h := ‹N.Normal›.conj_mem _ ht
    (GeneralLinearGroup.diagonal (Pi.mulSingle i (Units.mk0 t ht0)⁻¹))
  rwa [diagGL_mul_transvectionUnit_mul_inv, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij.symm,
    inv_one, Units.val_one, mul_one, Units.val_inv_eq_inv_val, Units.val_mk0,
    inv_mul_cancel_left₀ ht0] at h

end TauCeti

namespace ContinuousMap

open TauCeti

variable {X R n : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace X] [Ring R]
  [TopologicalSpace R] [IsTopologicalRing R]

/-- An invertible matrix of continuous functions on `X` evaluates to a continuous map from `X` to
invertible matrices: its value at `x` is obtained by evaluating every entry at `x`. This is a
homomorphism for pointwise multiplication of maps into `GL n R`. -/
def evalGL : GL n C(X, R) →* C(X, GL n R) where
  toFun g :=
    { toFun x :=
        Units.map ((Pi.evalRingHom _ x).comp (FunLike.coeRingHom C(X, R))).mapMatrix.toMonoidHom g
      continuous_toFun := Units.continuous_iff.2
        ⟨g.val.continuous_map_evalRingHom.congr fun x ↦ by ext; simp,
          g⁻¹.val.continuous_map_evalRingHom.congr fun x ↦ by ext; simp⟩ }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

/-- The entries of the evaluation of an invertible matrix of continuous functions are the values
of its entries. -/
@[simp]
theorem coe_evalGL_apply (g : GL n C(X, R)) (x : X) (i j : n) :
    (evalGL g x : Matrix n n R) i j = (g : Matrix n n C(X, R)) i j x :=
  (rfl)

/-- The entries of the inverse of the evaluation are the values of the entries of the inverse. -/
@[simp]
theorem coe_inv_evalGL_apply (g : GL n C(X, R)) (x : X) (i j : n) :
    (((evalGL g x)⁻¹ : GL n R) : Matrix n n R) i j =
      ((g⁻¹ : GL n C(X, R)) : Matrix n n C(X, R)) i j x :=
  (rfl)

/-- The evaluation of an invertible matrix of continuous functions at `x` is its image under
evaluation of functions at `x`. This is not a simp lemma, because `ContinuousMap.coe_evalGL_apply`
is. -/
theorem coe_evalGL (g : GL n C(X, R)) (x : X) :
    (evalGL g x : Matrix n n R) = g.val.map (FunLike.evalRingHom C(X, R) x) := by
  ext
  simp

/-- The inverse of the evaluation at `x` is the image of the inverse matrix under evaluation of
functions at `x`. -/
theorem coe_inv_evalGL (g : GL n C(X, R)) (x : X) :
    ((evalGL g x)⁻¹ : GL n R).val = g⁻¹.val.map (FunLike.evalRingHom C(X, R) x) := by
  ext
  simp

/-- **Uncurrying a family of invertible matrices.** Let `X` be weakly locally compact. A
continuous family of invertible matrices of functions on `X` with parameter in `T`, for instance a
path, comes from an invertible matrix of functions on `X × T`. -/
theorem exists_evalGL_prodMk_eq [WeaklyLocallyCompactSpace X] {T : Type*} [TopologicalSpace T]
    (γ : C(T, GL n C(X, R))) :
    ∃ w : GL n C(X × T, R), ∀ x t, evalGL w (x, t) = evalGL (γ t) x := by
  have hc (v : C(T, Matrix n n C(X, R))) (i j : n) :
      Continuous fun p : X × T ↦ v p.2 i j p.1 := by fun_prop
  refine ⟨⟨.of fun i j ↦ ⟨_, hc ⟨_, Units.continuous_val.comp γ.continuous⟩ i j⟩,
    .of fun i j ↦ ⟨_, hc ⟨_, Units.continuous_coe_inv.comp γ.continuous⟩ i j⟩,
    Matrix.ext_map_evalRingHom fun p ↦ ?_, Matrix.ext_map_evalRingHom fun p ↦ ?_⟩,
    fun x t ↦ by ext; simp⟩ <;>
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  · exact (congrArg₂ (· * ·) (by ext; simp) (by ext; simp)).trans (evalGL (γ p.2) p.1).mul_inv
  · exact (congrArg₂ (· * ·) (by ext; simp) (by ext; simp)).trans (evalGL (γ p.2) p.1).inv_mul

/-- An elementary matrix of continuous functions evaluates to the elementary matrix of the value
of its coefficient. -/
@[simp]
theorem evalGL_transvectionUnit_apply {i j : n} (hij : i ≠ j) (a : C(X, R)) (x : X) :
    -- the ascription avoids a slow unification of the unknown coefficient ring
    evalGL (transvectionUnit hij a : GL n C(X, R)) x = transvectionUnit hij (a x) := by
  ext k l
  rw [coe_evalGL_apply]
  simp only [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, add_apply,
    Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- **Elementary matrices of continuous functions are nullhomotopic.** If `R` is a topological
real vector space, the evaluation of a matrix in the elementary subgroup of `GL n C(X, R)` is
homotopic to the constant map `1`. -/
theorem evalGL_homotopic_one_of_mem_elementarySubgroup [Module ℝ R] [ContinuousSMul ℝ R]
    {g : GL n C(X, R)} (hg : g ∈ elementarySubgroup n C(X, R)) : (evalGL g).Homotopic 1 := by
  rw [elementarySubgroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, j, hij, a, rfl⟩ := hg
    -- shrink the coefficient: `(t, x) ↦ 1 + (1 - t) a(x) Eᵢⱼ`
    exact ⟨{ toFun := fun p ↦ transvectionUnit hij ((1 - (p.1 : ℝ)) • a p.2)
             continuous_toFun := by fun_prop
             map_zero_left := fun x ↦ by simp
             map_one_left := fun x ↦ by simp }⟩
  | one => simpa using Homotopic.refl 1
  | mul g h _ _ hg hh => simpa using hg.mul hh
  | inv g _ hg => simpa using hg.inv

/-- **Elementary loops of continuous functions are based nullhomotopic.** If `R` is a topological
real vector space and the evaluation of a matrix in the elementary subgroup of `GL n C(X, R)` is
`1` at `x₀`, then it is homotopic to the constant map `1` relative to `x₀`. -/
theorem evalGL_homotopicRel_one_of_mem_elementarySubgroup [Module ℝ R] [ContinuousSMul ℝ R]
    {g : GL n C(X, R)} (hg : g ∈ elementarySubgroup n C(X, R)) {x₀ : X}
    (hx₀ : evalGL g x₀ = 1) : (evalGL g).HomotopicRel 1 {x₀} :=
  (homotopicRel_singleton_iff_homotopic_of_apply_eq hx₀).2 <|
    evalGL_homotopic_one_of_mem_elementarySubgroup hg

end ContinuousMap
