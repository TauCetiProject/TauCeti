/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Base change of braided tensor products

Let `A` and `B` be graded algebras over a commutative semiring `R`, let `χ` be a bicharacter with
values in `R`, and let `S` be a commutative `R`-algebra. If `χ'` is the bicharacter with values in
`S` obtained from `χ`, then `S ⊗ (A ⊗_χ B)` is the braided tensor product of `S ⊗ A` and `S ⊗ B`
for `χ'`. Hence a graded homomorphism `C → A ⊗_χ B`, for instance a braided coproduct, has a base
change `S ⊗ C → (S ⊗ A) ⊗_χ' (S ⊗ B)`.

## Main definitions

* `TauCeti.BraidedTensorProduct.baseChangeEquiv`: the isomorphism of `S`-algebras
  `S ⊗ (A ⊗_χ B) ≃ (S ⊗ A) ⊗_χ' (S ⊗ B)`.
* `TauCeti.GradedAlgHom.baseChange`: the base change of a homomorphism of graded algebras.
* `TauCeti.BraidedTensorProduct.baseChangeHom`: the base change of a graded homomorphism to a
  braided tensor product.

## Main results

* `TauCeti.BraidedTensorProduct.exists_baseChangeHom_eq`: a graded homomorphism over an extension
  of the base ring descends when its values on homogeneous generators do.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

section GradedAlgHom

variable {R G A B : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddMonoid G] [DecidableEq G] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]

/-- The base change `S ⊗ A → S ⊗ B` of a homomorphism `A → B` of graded `R`-algebras. -/
def GradedAlgHom.baseChange (f : 𝒜 →ₐᵍ[R] ℬ) :
    (fun i ↦ (𝒜 i).baseChange S) →ₐᵍ[S] fun i ↦ (ℬ i).baseChange S where
  toAlgHom := Algebra.TensorProduct.map (AlgHom.id S S) f.toAlgHom
  map_mem {i x} hx := by
    refine (Submodule.span_le (p := ((ℬ i).baseChange S).comap
      (Algebra.TensorProduct.map (AlgHom.id S S) f.toAlgHom).toLinearMap)).mpr ?_
      (Submodule.baseChange_eq_span S (𝒜 i) ▸ hx)
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (f.map_mem ha)

@[simp]
theorem GradedAlgHom.baseChange_tmul (f : 𝒜 →ₐᵍ[R] ℬ) (s : S) (a : A) :
    GradedAlgHom.baseChange S f (s ⊗ₜ a) = s ⊗ₜ f a :=
  Algebra.TensorProduct.map_tmul _ _ _ _

end GradedAlgHom

namespace BraidedTensorProduct

section Equiv

variable {R S G₁ G₂ A B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddMonoid G₁] [AddMonoid G₂] [DecidableEq G₁] [DecidableEq G₂]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  (𝒜 : G₁ → Submodule R A) [GradedAlgebra 𝒜] (ℬ : G₂ → Submodule R B) [GradedAlgebra ℬ]
  {χ : AddChar G₂ (AddChar G₁ R)} {χ' : AddChar G₂ (AddChar G₁ S)}
  (hχ : ∀ j i, χ' j i = algebraMap R S (χ j i))

variable (χ χ') in
/-- The linear isomorphism underlying `baseChangeEquiv`. -/
private def baseChangeLinearEquiv :
    S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ ≃ₗ[S]
      BraidedTensorProduct S (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' :=
  ((ofLinearEquiv 𝒜 ℬ χ).symm.baseChange R S _ _).trans
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R S A B).trans
      (ofLinearEquiv (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ'))

omit [DecidableEq G₁] [DecidableEq G₂] [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
private theorem baseChangeLinearEquiv_tmul (s : S) (a : A) (b : B) :
    baseChangeLinearEquiv 𝒜 ℬ χ χ' (s ⊗ₜ tmul 𝒜 ℬ χ a b) = tmul _ _ χ' (s ⊗ₜ a) (1 ⊗ₜ b) := by
  simp [baseChangeLinearEquiv]

include hχ in
private theorem baseChangeLinearEquiv_mul (x y : S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ) :
    baseChangeLinearEquiv 𝒜 ℬ χ χ' (x * y) =
      baseChangeLinearEquiv 𝒜 ℬ χ χ' x * baseChangeLinearEquiv 𝒜 ℬ χ χ' y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul s x =>
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
  | tmul t y =>
  induction x using BraidedTensorProduct.inductionOn with
  | add x x' hx hx' => simp only [TensorProduct.tmul_add, add_mul, map_add, hx, hx']
  | tmul a b =>
  induction y using BraidedTensorProduct.inductionOn with
  | add y y' hy hy' => simp only [TensorProduct.tmul_add, mul_add, map_add, hy, hy']
  | tmul c d =>
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | add b b' hb hb' =>
    simp only [tmul_add, TensorProduct.tmul_add, add_mul, map_add, hb, hb']
  | @homogeneous j b =>
  induction c using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add c c' hc hc' =>
    simp only [add_tmul, TensorProduct.tmul_add, mul_add, map_add, hc, hc']
  | @homogeneous i c =>
  rw [Algebra.TensorProduct.tmul_mul_tmul, tmul_mul_tmul_of_mem 𝒜 ℬ χ a b.property c.property d,
    baseChangeLinearEquiv_tmul, baseChangeLinearEquiv_tmul,
    tmul_mul_tmul_of_mem _ _ χ' _ (Submodule.tmul_mem_baseChange_of_mem 1 b.property)
      (Submodule.tmul_mem_baseChange_of_mem t c.property), hχ, TensorProduct.tmul_smul,
    ← algebraMap_smul S (χ j i), map_smul, baseChangeLinearEquiv_tmul]
  simp

/-- Base change of braided tensor products: `S ⊗ (A ⊗_χ B) ≃ (S ⊗ A) ⊗_χ' (S ⊗ B)` for the
bicharacter `χ'` with values in `S` obtained from `χ`. -/
def baseChangeEquiv :
    S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ ≃ₐ[S]
      BraidedTensorProduct S (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' :=
  AlgEquiv.ofLinearEquiv (baseChangeLinearEquiv 𝒜 ℬ χ χ') (baseChangeLinearEquiv_mul 𝒜 ℬ hχ)

@[simp]
theorem baseChangeEquiv_tmul (s : S) (a : A) (b : B) :
    baseChangeEquiv 𝒜 ℬ hχ (s ⊗ₜ tmul 𝒜 ℬ χ a b) = tmul _ _ χ' (s ⊗ₜ a) (1 ⊗ₜ b) :=
  baseChangeLinearEquiv_tmul 𝒜 ℬ s a b

@[simp]
theorem baseChangeEquiv_symm_tmul (s t : S) (a : A) (b : B) :
    (baseChangeEquiv 𝒜 ℬ hχ).symm (tmul _ _ χ' (s ⊗ₜ a) (t ⊗ₜ b)) =
      (s * t) ⊗ₜ tmul 𝒜 ℬ χ a b := by
  rw [AlgEquiv.symm_apply_eq, baseChangeEquiv_tmul, ← mul_one t, ← smul_eq_mul t,
    ← TensorProduct.smul_tmul', tmul_smul, ← smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    smul_eq_mul, mul_one, mul_comm]

end Equiv

section Hom

variable {R S G A B C : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid G] [DecidableEq G] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]
  {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {𝒞 : G → Submodule R C} [GradedAlgebra 𝒞]
  {χ : AddChar G (AddChar G R)} {χ' : AddChar G (AddChar G S)}
  (hχ : ∀ j i, χ' j i = algebraMap R S (χ j i))

/-- `baseChangeEquiv` preserves the total degree. -/
theorem baseChangeEquiv_mem_grading {k : G} {x : BraidedTensorProduct R 𝒜 ℬ χ}
    (hx : x ∈ grading 𝒜 ℬ χ k) (s : S) :
    baseChangeEquiv 𝒜 ℬ hχ (s ⊗ₜ x) ∈
      grading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' k := by
  refine grading_induction hx (fun i j hij a ha b hb ↦ ?_) (by simp) fun y z hy hz ↦ ?_
  · rw [baseChangeEquiv_tmul, ← hij]
    exact tmul_mem_grading _ _ χ' (Submodule.tmul_mem_baseChange_of_mem s ha)
      (Submodule.tmul_mem_baseChange_of_mem 1 hb)
  · rw [TensorProduct.tmul_add, map_add]
    exact add_mem hy hz

/-- The base change `S ⊗ C → (S ⊗ A) ⊗_χ' (S ⊗ B)` of a graded homomorphism `C → A ⊗_χ B`. -/
def baseChangeHom (Δ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ) :
    (fun i ↦ (𝒞 i).baseChange S) →ₐᵍ[S]
      grading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ' where
  toAlgHom := (baseChangeEquiv 𝒜 ℬ hχ).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id S S) Δ.toAlgHom)
  map_mem {k x} hx := by
    refine (Submodule.span_le (p := (grading (fun i ↦ (𝒜 i).baseChange S)
      (fun j ↦ (ℬ j).baseChange S) χ' k).comap ((baseChangeEquiv 𝒜 ℬ hχ).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S) Δ.toAlgHom)).toLinearMap)).mpr ?_
      (Submodule.baseChange_eq_span S (𝒞 k) ▸ hx)
    rintro _ ⟨c, hc, rfl⟩
    exact baseChangeEquiv_mem_grading hχ (Δ.map_mem hc) 1

@[simp]
theorem baseChangeHom_tmul (Δ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ) (s : S) (c : C) :
    baseChangeHom hχ Δ (s ⊗ₜ c) = baseChangeEquiv 𝒜 ℬ hχ (s ⊗ₜ Δ c) :=
  congrArg (baseChangeEquiv 𝒜 ℬ hχ) (Algebra.TensorProduct.map_tmul _ _ _ _)

/-- Base change commutes with the functoriality of braided tensor products. -/
theorem mapGraded_baseChangeEquiv {A' B' : Type*} [Semiring A'] [Algebra R A'] [Semiring B']
    [Algebra R B'] {𝒜' : G → Submodule R A'} [GradedAlgebra 𝒜'] {ℬ' : G → Submodule R B'}
    [GradedAlgebra ℬ'] (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ') (s : S)
    (x : BraidedTensorProduct R 𝒜 ℬ χ) :
    mapGraded χ' (GradedAlgHom.baseChange S f) (GradedAlgHom.baseChange S g)
        (baseChangeEquiv 𝒜 ℬ hχ (s ⊗ₜ x)) =
      baseChangeEquiv 𝒜' ℬ' hχ (s ⊗ₜ mapGraded χ f g x) := by
  induction x using BraidedTensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- **Descent of a coproduct.** Let `R → S` be injective and `A ⊗ B` flat over `R`, and let `Δ` be a
graded homomorphism from `S ⊗ C` to the braided tensor product of `S ⊗ A` and `S ⊗ B`. If `C` is
generated by homogeneous elements `x i` such that `Δ (1 ⊗ x i)` comes from an element `y i` of
`A ⊗_χ B` of the same degree, then `Δ` is the base change of a graded homomorphism `C → A ⊗_χ B`,
which sends `x i` to `y i`. -/
theorem exists_baseChangeHom_eq (hinj : Function.Injective (algebraMap R S))
    [Module.Flat R (A ⊗[R] B)]
    (Δ : (fun i ↦ (𝒞 i).baseChange S) →ₐᵍ[S]
      grading (fun i ↦ (𝒜 i).baseChange S) (fun j ↦ (ℬ j).baseChange S) χ')
    {κ : Type*} {x : κ → C} (hx : Algebra.adjoin R (Set.range x) = ⊤) {deg : κ → G}
    (hdeg : ∀ i, x i ∈ 𝒞 (deg i)) {y : κ → BraidedTensorProduct R 𝒜 ℬ χ}
    (hy : ∀ i, y i ∈ grading 𝒜 ℬ χ (deg i))
    (h : ∀ i, Δ (1 ⊗ₜ x i) = baseChangeEquiv 𝒜 ℬ hχ (1 ⊗ₜ y i)) :
    ∃ Δ₀ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ, baseChangeHom hχ Δ₀ = Δ ∧ ∀ i, Δ₀ (x i) = y i := by
  have : Module.Flat R (BraidedTensorProduct R 𝒜 ℬ χ) :=
    Module.Flat.of_linearEquiv (ofLinearEquiv 𝒜 ℬ χ).symm
  let j : BraidedTensorProduct R 𝒜 ℬ χ →ₐ[R] S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ :=
    Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective hinj
  let f : C →ₐ[R] S ⊗[R] BraidedTensorProduct R 𝒜 ℬ χ :=
    (((baseChangeEquiv 𝒜 ℬ hχ).symm.toAlgHom.comp Δ.toAlgHom).restrictScalars R).comp
      Algebra.TensorProduct.includeRight
  have hf (c : C) : baseChangeEquiv 𝒜 ℬ hχ (f c) = Δ (1 ⊗ₜ c) :=
    (baseChangeEquiv 𝒜 ℬ hχ).apply_symm_apply _
  have hfx (i : κ) : f (x i) = j (y i) :=
    (baseChangeEquiv 𝒜 ℬ hχ).injective ((hf _).trans (h i))
  have hrange (c : C) : f c ∈ j.range := by
    have : (⊤ : Subalgebra R C) ≤ j.range.comap f := by
      rw [← hx, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨y i, (hfx i).symm⟩
    exact this Algebra.mem_top
  let g : C →ₐ[R] BraidedTensorProduct R 𝒜 ℬ χ :=
    (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (f.codRestrict j.range hrange)
  have hg (c : C) : j (g c) = f c :=
    congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply (f.codRestrict _ hrange c))
  have hgx (i : κ) : g (x i) = y i := hj ((hg _).trans (hfx i))
  refine ⟨GradedAlgHom.ofAdjoinRangeEqTop g hx hdeg fun i ↦ by rw [hgx]; exact hy i, ?_, ?_⟩
  · refine GradedAlgHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add, map_add, hz, hw]
    | tmul s c =>
      have hc : (s ⊗ₜ[R] c : S ⊗[R] C) = s • 1 ⊗ₜ c := by simp [TensorProduct.smul_tmul']
      rw [hc, map_smul, map_smul, baseChangeHom_tmul, GradedAlgHom.coe_ofAdjoinRangeEqTop, ← hf]
      exact congrArg (fun t ↦ s • baseChangeEquiv 𝒜 ℬ hχ t) (hg c)
  · intro i
    rw [GradedAlgHom.coe_ofAdjoinRangeEqTop, hgx]

end Hom

end BraidedTensorProduct

end TauCeti
