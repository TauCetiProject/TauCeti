/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
public import Mathlib.Analysis.Complex.Circle

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Laurent polynomial families of bundle maps over a circle

Let `A` and `D` be complex bundle atlases over a space `X`. A finitely supported family
`a : ℤ →₀ (A ⟶ D)` of bundle maps gives a bundle map between the pullbacks of `A` and `D` to
`X × S¹`, the Laurent polynomial `∑ zᵏ aₖ` in the coordinate `z` of the circle
(`TauCeti.FiniteRankAtlas.laurentHom`). Bijective Laurent polynomials are the clutching functions
from which the periodicity theorem for complex bundles starts.

Laurent polynomials are determined by their coefficients (`laurentHom_injective`). They multiply by
convolution of the coefficients (`laurentHom_comp`), are compatible with pullback in `X`
(`pullbackMap_laurentHom`), and multiplication by a power of `z` shifts the coefficients
(`circlePow_smul_laurentHom`), which turns a Laurent polynomial into a polynomial in `z`.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math.
  112 (1964), 229–247.
* A. Hatcher, *Vector Bundles and K-Theory*, §2.1.
-/

public section

open Bundle CategoryTheory

namespace TauCeti.FiniteRankAtlas

universe u w

variable {X : Type u} [TopologicalSpace X] {A D C : FiniteRankAtlas ℂ X}

variable (X) in
/-- The function `(x, z) ↦ zᵏ` on `X × S¹`, for an integer `k`. -/
noncomputable def circlePow (k : ℤ) : C(X × Circle, ℂ) := ⟨fun p ↦ (p.2 : ℂ) ^ k, by
  simpa only [Circle.coe_zpow] using
    (by fun_prop : Continuous fun p : X × Circle ↦ ((p.2 ^ k : Circle) : ℂ))⟩

@[simp] theorem circlePow_apply (k : ℤ) (p : X × Circle) : circlePow X k p = (p.2 : ℂ) ^ k := (rfl)

@[simp] theorem circlePow_zero : circlePow X 0 = 1 := ContinuousMap.ext fun _ ↦ zpow_zero _

/-- Exponents add in products of powers of the circle coordinate. -/
theorem circlePow_add (k l : ℤ) : circlePow X (k + l) = circlePow X k * circlePow X l :=
  ContinuousMap.ext fun p ↦ zpow_add₀ p.2.coe_ne_zero k l

/-- The Laurent polynomial `∑ zᵏ aₖ` with coefficients the bundle maps `aₖ : A ⟶ D`, as a bundle map
between the pullbacks of `A` and `D` to `X × S¹`, where `z` is the coordinate of the circle. -/
noncomputable def laurentHom : (ℤ →₀ (A ⟶ D)) →+
    (A.pullback (ContinuousMap.fst : C(X × Circle, X)) ⟶ D.pullback ContinuousMap.fst) :=
  Finsupp.liftAddHom fun k ↦
    AddMonoidHom.mk' (fun f ↦ circlePow X k • pullbackMap .fst f) fun f g ↦ by
      rw [pullbackMap_add, smul_add]

/-- A Laurent polynomial as the sum of its monomials. -/
theorem laurentHom_apply (a : ℤ →₀ (A ⟶ D)) :
    laurentHom a = a.sum fun k f ↦ circlePow X k • pullbackMap .fst f := (rfl)

@[simp] theorem laurentHom_single (k : ℤ) (f : A ⟶ D) :
    laurentHom (.single k f) = circlePow X k • pullbackMap .fst f :=
  Finsupp.liftAddHom_apply_single _ k f

/-- The fibre map of a Laurent polynomial over `(x, z)` is its value at `z`. -/
theorem fiberMap_laurentHom (a : ℤ →₀ (A ⟶ D)) (x : X) (z : Circle) :
    (laurentHom a).fiberMap (x, z) = a.sum fun k f ↦ (z : ℂ) ^ k • f.fiberMap x := by
  rw [laurentHom_apply, Finsupp.sum, fiberMap_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (fiberMap_smul _ _ _).trans <|
    congrArg₂ (· • ·) (circlePow_apply k (x, z)) (fiberMap_pullbackMap .fst (a k) (x, z))

/-- The value of a Laurent polynomial can be computed by a sum over any finite set of exponents that
contains all those with nonzero coefficients. -/
theorem fiberMap_laurentHom_eq_sum {a : ℤ →₀ (A ⟶ D)} {s : Finset ℤ} (hs : a.support ⊆ s) (x : X)
    (z : Circle) :
    (laurentHom a).fiberMap (x, z) = ∑ k ∈ s, (z : ℂ) ^ k • (a k).fiberMap x :=
  (fiberMap_laurentHom a x z).trans <|
    Finsupp.sum_of_support_subset a hs (fun k f ↦ (z : ℂ) ^ k • f.fiberMap x) fun k _ ↦
      smul_zero ((z : ℂ) ^ k)

/-- The product of a bundle map `f` with a scalar Laurent polynomial `p` is `p(z) f` over
`(x, z)`. -/
theorem fiberMap_laurentHom_mapRange_smul (p : ℤ →₀ ℂ) (f : A ⟶ D) (x : X) (z : Circle) :
    (laurentHom (p.mapRange (fun a ↦ algebraMap ℂ C(X, ℂ) a • f)
        ((congrArg (· • f) (map_zero _)).trans (zero_smul _ f)))).fiberMap (x, z) =
      (p.sum fun k a ↦ a * (z : ℂ) ^ k) • f.fiberMap x := by
  refine (fiberMap_laurentHom _ x z).trans ?_
  rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ (congrArg ((z : ℂ) ^ k • ·) (fiberMap_smul _ f x)).trans <|
    (smul_smul _ _ _).trans (congrArg (· • f.fiberMap x) (mul_comm _ _))

/-- Composing a Laurent polynomial with a bundle map from `X` composes its coefficients. -/
theorem laurentHom_comp_pullbackMap (a : ℤ →₀ (A ⟶ D)) (g : D ⟶ C) :
    laurentHom a ≫ pullbackMap .fst g =
      laurentHom (a.mapRange (· ≫ g) Limits.zero_comp) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, Preadditive.add_comp, ha, hb, ← map_add, ← Finsupp.mapRange_add]
    exact fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
  | single k f => simp

/-- Precomposing a Laurent polynomial with a bundle map from `X` precomposes its coefficients. -/
theorem pullbackMap_comp_laurentHom (g : C ⟶ A) (a : ℤ →₀ (A ⟶ D)) :
    pullbackMap .fst g ≫ laurentHom a =
      laurentHom (a.mapRange (g ≫ ·) Limits.comp_zero) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, Preadditive.comp_add, ha, hb, ← map_add, ← Finsupp.mapRange_add]
    exact fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
  | single k f => simp

/-- The composite of two Laurent polynomials is the Laurent polynomial of the convolution of their
coefficients. -/
theorem laurentHom_comp (a : ℤ →₀ (A ⟶ D)) (b : ℤ →₀ (D ⟶ C)) :
    laurentHom a ≫ laurentHom b =
      laurentHom (a.sum fun k f ↦ b.sum fun l g ↦ .single (k + l) (f ≫ g)) := by
  simp only [Finsupp.sum, map_sum, laurentHom_single, circlePow_add]
  conv_lhs => rw [← a.sum_single, ← b.sum_single]
  simp only [Finsupp.sum, map_sum, laurentHom_single, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, pullbackMap_comp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]

/-- Multiplying a Laurent polynomial by `zⁿ` shifts its coefficients by `n`. -/
theorem circlePow_smul_laurentHom (n : ℤ) (a : ℤ →₀ (A ⟶ D)) :
    circlePow X n • laurentHom a = laurentHom (a.mapDomain (n + ·)) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, smul_add, ha, hb, Finsupp.mapDomain_add, map_add]
  | single k f => simp [circlePow_add, mul_smul]

/-- Pulling a Laurent polynomial back along a map `h : X' → X` pulls back its coefficients. -/
theorem pullbackMap_laurentHom {X' : Type w} [TopologicalSpace X'] (h : C(X', X))
    (a : ℤ →₀ (A ⟶ D)) :
    pullbackMap (h.prodMap (.id Circle)) (laurentHom a) =
      laurentHom (a.mapRange (pullbackMap h) ((pullbackFunctor ℂ h).map_zero _ _)) := by
  refine hom_ext fun ⟨x, z⟩ ↦ ?_
  have hr := fiberMap_laurentHom_eq_sum (a := a.mapRange (pullbackMap h)
    ((pullbackFunctor ℂ h).map_zero _ _)) Finsupp.support_mapRange x z
  refine (fiberMap_pullbackMap _ _ _).trans <| (fiberMap_laurentHom a (h x) z).trans <|
    Eq.trans ?_ hr.symm
  exact Finset.sum_congr rfl fun k _ ↦
    congrArg ((z : ℂ) ^ k • ·) (fiberMap_pullbackMap h (a k) x).symm

/-- **The coefficients of a Laurent polynomial are unique.** -/
theorem laurentHom_injective : Function.Injective (laurentHom (A := A) (D := D)) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ Finsupp.ext fun k ↦ hom_ext fun x ↦
    LinearMap.ext fun v ↦ funext fun i ↦ ?_
  -- The characters `z ↦ zᵏ` of the circle are distinct, hence linearly independent.
  have hli := (linearIndependent_monoidHom Circle ℂ).comp
    (fun k : ℤ ↦ Circle.coeHom.comp (zpowGroupHom k)) fun k l hkl ↦ by
      obtain ⟨z, hz⟩ := Circle.exists_not_isOfFinOrder
      exact injective_zpow_iff_not_isOfFinOrder.2 hz
        (Circle.coe_injective (DFunLike.congr_fun hkl z))
  have h (z : Circle) : ((a.sum fun k f ↦ (z : ℂ) ^ k • f.fiberMap x) v) i = 0 :=
    congrFun (LinearMap.congr_fun ((fiberMap_laurentHom a x z).symm.trans
      (congrArg (Hom.fiberMap · (x, z)) ha)) v) i
  by_cases hk : k ∈ a.support
  · refine linearIndependent_iff'.1 hli a.support (fun k ↦ (a k).fiberMap x v i)
      (funext fun z ↦ (Eq.trans ?_ (h z))) k hk
    have hz : Circle.coeHom z = (z : ℂ) := rfl
    simp [hz, Finsupp.sum, LinearMap.sum_apply, mul_comm]
  · simp [Finsupp.notMem_support_iff.1 hk]

end TauCeti.FiniteRankAtlas
