/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
public import Mathlib.Analysis.Complex.Circle

import TauCeti.Analysis.Fourier.AddCircle

/-!
# Laurent polynomial families of bundle maps over a circle

Let `A` and `D` be complex bundle atlases over a space `X`. A finitely supported family
`a : ℤ →₀ (A ⟶ D)` of bundle maps gives a bundle map between the pullbacks of `A` and `D` to
`X × S¹`, the Laurent polynomial `∑ zᵏ aₖ` in the coordinate `z` of the circle
(`TauCeti.FiniteRankAtlas.laurentHom`). Bijective Laurent polynomials are the clutching functions
from which the periodicity theorem for complex bundles starts.

Laurent polynomials are determined by their coefficients (`laurentHom_injective`). They multiply by
convolution of the coefficients (`laurentHom_comp_laurentHom`), are compatible with pullback in `X`
(`pullbackMap_laurentHom`), and restrict to their values at points of the circle
(`sliceHom_laurentHom`). Multiplication by a power of `z` shifts the coefficients
(`circlePow_smul_laurentHom`), which turns a Laurent polynomial into a polynomial in `z`. It is an
automorphism of every bundle over `X × S¹` (`circlePowIso`).

## Implementation notes

The fibre over `(x, z)` of the pullback of `A` to `X × S¹` is that of `A` over `x`, and iterated
pullbacks are pullbacks along composites, in both cases literally, but only after unfolding
`pullback`. Statements and proofs below use this where they compare fibre maps over `X × S¹` with
fibre maps over `X`; there, lemmas are applied by unification, as terms, rather than by `rw`.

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

/-- The powers of the circle coordinate are pulled back to such powers along maps of `X`. -/
@[simp] theorem circlePow_comp_prodMap {X' : Type w} [TopologicalSpace X'] (h : C(X', X)) (k : ℤ) :
    (circlePow X k).comp (h.prodMap (.id Circle)) = circlePow X' k :=
  ContinuousMap.ext fun p ↦ by simp

/-- Multiplication by `zᵏ`, as an automorphism of a bundle over `X × S¹`. -/
noncomputable def circlePowIso (B : FiniteRankAtlas ℂ (X × Circle)) (k : ℤ) : B ≅ B where
  hom := circlePow X k • 𝟙 B
  inv := circlePow X (-k) • 𝟙 B
  hom_inv_id := by simp [smul_smul, ← circlePow_add]
  inv_hom_id := by simp [smul_smul, ← circlePow_add]

@[simp] theorem circlePowIso_hom (B : FiniteRankAtlas ℂ (X × Circle)) (k : ℤ) :
    (circlePowIso B k).hom = circlePow X k • 𝟙 B := (rfl)

@[simp] theorem circlePowIso_inv (B : FiniteRankAtlas ℂ (X × Circle)) (k : ℤ) :
    (circlePowIso B k).inv = circlePow X (-k) • 𝟙 B := (rfl)

@[simp] theorem circlePowIso_zero (B : FiniteRankAtlas ℂ (X × Circle)) :
    circlePowIso B 0 = Iso.refl B := by
  ext1; simp

@[simp] theorem circlePowIso_symm (B : FiniteRankAtlas ℂ (X × Circle)) (k : ℤ) :
    (circlePowIso B k).symm = circlePowIso B (-k) := by
  ext1; simp

/-- Multiplication by `zᵏ` commutes with bundle maps. -/
@[reassoc]
theorem circlePowIso_hom_naturality {B B' : FiniteRankAtlas ℂ (X × Circle)} (f : B ⟶ B') (k : ℤ) :
    f ≫ (circlePowIso B' k).hom = (circlePowIso B k).hom ≫ f := by
  simp

/-- Multiplication by `zᵏ` commutes with pullback along maps of `X`. -/
theorem pullbackMap_circlePowIso_hom {X' : Type w} [TopologicalSpace X'] (h : C(X', X))
    (B : FiniteRankAtlas ℂ (X × Circle)) (k : ℤ) :
    pullbackMap (h.prodMap (.id Circle)) (circlePowIso B k).hom =
      (circlePowIso (B.pullback (h.prodMap (.id Circle))) k).hom := by
  simp

/-- Exponents add in composites of multiplications by powers of the circle coordinate. -/
@[simp] theorem circlePowIso_trans (B : FiniteRankAtlas ℂ (X × Circle)) (k l : ℤ) :
    circlePowIso B k ≪≫ circlePowIso B l = circlePowIso B (k + l) := by
  ext1; simp [smul_smul, circlePow_add, mul_comm]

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

/-- Multiplying the coefficients of a Laurent polynomial by a function on `X` multiplies the Laurent
polynomial by this function. -/
@[simp] theorem laurentHom_smul (c : C(X, ℂ)) (a : ℤ →₀ (A ⟶ D)) :
    laurentHom (c • a) = c.comp (ContinuousMap.fst : C(X × Circle, X)) • laurentHom a := by
  let P (f : A ⟶ D) := pullbackMap (ContinuousMap.fst : C(X × Circle, X)) f
  have h₀ (k : ℤ) : circlePow X k • pullbackMap (ContinuousMap.fst : C(X × Circle, X))
      (0 : A ⟶ D) = 0 := by
    rw [pullbackMap_zero]
    exact smul_zero (circlePow X k)
  rw [laurentHom_apply, laurentHom_apply, Finsupp.smul_sum, Finsupp.sum_smul_index'
    (h := fun k f ↦ circlePow X k • P f) h₀]
  simp only [P, pullbackMap_smul, smul_smul, mul_comm]

/-- The restriction of a Laurent polynomial to the slice `X × {z}` is its value at `z`. -/
@[simp] theorem sliceHom_laurentHom (z : Circle) (a : ℤ →₀ (A ⟶ D)) :
    sliceHom z (laurentHom a) = a.sum fun k f ↦ algebraMap ℂ C(X, ℂ) ((z : ℂ) ^ k) • f := by
  simp only [laurentHom_apply, Finsupp.sum, map_sum, sliceHom_smul, sliceHom_pullbackMap]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • a k) (ContinuousMap.ext fun x ↦ ?_)
  simp

/-- The fibre map of a Laurent polynomial over `(x, z)` is its value at `z`. -/
@[simp] theorem fiberMap_laurentHom (a : ℤ →₀ (A ⟶ D)) (x : X) (z : Circle) :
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

/-- Composing a Laurent polynomial with a bundle map from `X` composes its coefficients. -/
@[simp] theorem laurentHom_comp_pullbackMap (a : ℤ →₀ (A ⟶ D)) (g : D ⟶ C) :
    laurentHom a ≫ pullbackMap .fst g =
      laurentHom (a.mapRange (· ≫ g) Limits.zero_comp) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, Preadditive.add_comp, ha, hb, ← map_add, ← Finsupp.mapRange_add]
    exact fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
  | single k f => simp

/-- Precomposing a Laurent polynomial with a bundle map from `X` precomposes its coefficients. -/
@[simp] theorem pullbackMap_comp_laurentHom (g : C ⟶ A) (a : ℤ →₀ (A ⟶ D)) :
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
theorem laurentHom_comp_laurentHom (a : ℤ →₀ (A ⟶ D)) (b : ℤ →₀ (D ⟶ C)) :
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
@[simp] theorem pullbackMap_laurentHom {X' : Type w} [TopologicalSpace X'] (h : C(X', X))
    (a : ℤ →₀ (A ⟶ D)) :
    pullbackMap (h.prodMap (.id Circle)) (laurentHom a) =
      laurentHom (a.mapRange (pullbackMap h) (pullbackMap_zero h)) := by
  -- Both sides are maps between the pullbacks of `A` and `D` along `(x', z) ↦ h x'`, which agree
  -- literally by `pullback_comp`.
  refine hom_ext fun ⟨x, z⟩ ↦ ?_
  have hr := fiberMap_laurentHom_eq_sum (a := a.mapRange (pullbackMap h)
    (pullbackMap_zero h)) Finsupp.support_mapRange x z
  refine (fiberMap_pullbackMap _ _ _).trans <| (fiberMap_laurentHom a (h x) z).trans <|
    Eq.trans ?_ hr.symm
  exact Finset.sum_congr rfl fun k _ ↦
    congrArg ((z : ℂ) ^ k • ·) (fiberMap_pullbackMap h (a k) x).symm

/-- **The coefficients of a Laurent polynomial are unique.** -/
theorem laurentHom_injective : Function.Injective (laurentHom (A := A) (D := D)) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ Finsupp.ext fun k ↦ hom_ext fun x ↦
    LinearMap.ext fun v ↦ funext fun i ↦ ?_
  have h (θ : AddCircle (1 : ℝ)) :
      ((a.sum fun k f ↦ (θ.toCircle : ℂ) ^ k • f.fiberMap x) v) i = 0 :=
    congrFun (LinearMap.congr_fun ((fiberMap_laurentHom a x θ.toCircle).symm.trans
      (congrArg (Hom.fiberMap · (x, θ.toCircle)) ha)) v) i
  by_cases hk : k ∈ a.support
  · -- The characters `z ↦ zᵏ` of the circle are linearly independent.
    refine linearIndependent_iff'.1 (linearIndependent_fourier (T := 1) one_ne_zero) a.support
      (fun k ↦ (a k).fiberMap x v i) (funext fun θ ↦ Eq.trans ?_ (h θ)) k hk
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, fourier_apply_eq_coe_toCircle_zpow, mul_comm]
  · simp [Finsupp.notMem_support_iff.1 hk]

end TauCeti.FiniteRankAtlas
