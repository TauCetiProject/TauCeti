/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildHomology.Functoriality
public import TauCeti.RingTheory.HochschildHomology.InnerBimodule
public import TauCeti.Algebra.TensorProduct.Module
import TauCeti.AlgebraicTopology.SimplicialObject.Augment
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# The two-sided bar construction of an algebra

Let `A` be an algebra over a commutative ring `k` and `Aᵉ = A ⊗[k] Aᵐᵒᵖ` its enveloping algebra. The
bar construction of `A` is the simplicial `Aᵉ`-module with terms `Bₙ(A) = A ⊗ A^{⊗n} ⊗ A`, on which
`Aᵉ` acts through the two outer factors, whose faces multiply two adjacent factors and whose
degeneracies insert the unit. The multiplication `A ⊗ A → A` augments it to `A`.

The bar construction is the Hochschild simplicial module of `A` with coefficients in `A ⊗ A`, for
the inner bimodule structure `c (a ⊗ b) d = a d ⊗ c b`: in `(a ⊗ b) ⊗ a₁ ⊗ ⋯ ⊗ aₙ`, the first and
last Hochschild faces form the products `a a₁` and `aₙ b`. It is defined in this way here, with
coefficients in `TauCeti.InnerBimodule k A`, so the simplicial identities are those of
`TauCeti.hochschildSimplicial`; the faces and degeneracies are linear over `Aᵉ` because `Aᵉ` acts on
the coefficients by bimodule endomorphisms (`TauCeti.hochschildSimplicialOver`).

Prepending the unit, `h(a₀ ⊗ ⋯ ⊗ aₙ₊₁) = 1 ⊗ a₀ ⊗ ⋯ ⊗ aₙ₊₁`, contracts the augmented bar
construction over `k`. The map `h` commutes with the right action of `A` and not with the left one.

## Main definitions

* `TauCeti.hochschildBarChains`: the terms `Bₙ(A)`.
* `TauCeti.hochschildBarChainsEquiv`: `Bₙ(A) ≃ Aᵉ ⊗[k] A^{⊗n}`.
* `TauCeti.hochschildBarSimplicial`: the bar construction as a simplicial `Aᵉ`-module.
* `TauCeti.hochschildBarFace`, `TauCeti.hochschildBarDegeneracy`: its faces and degeneracies.
* `TauCeti.hochschildBarBoundary`: the alternating sum `b'` of the faces.
* `TauCeti.hochschildBarAugmentation`, `TauCeti.hochschildBarAugmented`: the augmentation to `A`.
* `TauCeti.hochschildBarSection`, `TauCeti.hochschildBarHomotopy`: the contracting homotopy.

## Main results

* `TauCeti.hochschildBarBoundary_hochschildBarHomotopy_add_hochschildBarSection`,
  `TauCeti.hochschildBarBoundary_hochschildBarHomotopy_add_hochschildBarHomotopy`: `b' h + h μ = id`
  in degree zero and `b' h + h b' = id` in positive degrees, where `b'` is the alternating sum of
  the faces.
* `TauCeti.hochschildBarHomotopy_one_tmul_smul`: `h` commutes with the right action of `A`.
* `TauCeti.exact_rTensor_hochschildBarBoundary`: the bar complex stays exact in positive degrees
  after tensoring over `k` with any `k`-module.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Chapter IX.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
* J.-L. Loday, *Cyclic Homology*, §1.1.
* V. Ginzburg, *Lectures on noncommutative geometry*, §4.2.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct Simplicial

namespace TauCeti

universe u

variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]

/-- The terms `Bₙ(A) = A ⊗ A^{⊗n} ⊗ A` of the bar complex of `A`, as the Hochschild chains
`InnerBimodule k A ⊗[k] A^{⊗n}`: the tensor `a ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ b` is
`.of (a ⊗ₜ op b) ⊗ₜ tprod k ![a₁, …, aₙ]`. The enveloping algebra acts through the outer factors,
`(c ⊗ op d) • (a ⊗ ⋯ ⊗ b) = c a ⊗ ⋯ ⊗ b d`. -/
abbrev hochschildBarChains (n : ℕ) : Type u := hochschildChains k A (InnerBimodule k A) n

/-- The two-sided bar construction of `A` as a simplicial module over the enveloping algebra. Its
underlying simplicial `k`-module is the Hochschild simplicial module with coefficients in
`InnerBimodule k A`. -/
-- Exposed so that its terms unfold to the bar chains in the statements below.
@[expose] noncomputable def hochschildBarSimplicial :
    SimplicialObject (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) :=
  hochschildSimplicialOver k A (InnerBimodule k A) (A ⊗[k] Aᵐᵒᵖ)

/-- The faces of the bar construction, linear over the enveloping algebra. The `i`-th face of
`a₀ ⊗ ⋯ ⊗ aₙ₊₂` multiplies `aᵢ` by `aᵢ₊₁`. -/
noncomputable def hochschildBarFace (n : ℕ) (i : Fin (n + 2)) :
    hochschildBarChains k A (n + 1) →ₗ[A ⊗[k] Aᵐᵒᵖ] hochschildBarChains k A n :=
  ((hochschildBarSimplicial k A).δ i).hom

/-- The faces of the simplicial module are the faces of the bar construction. -/
@[simp]
theorem hochschildBarSimplicial_δ {n : ℕ} (i : Fin (n + 2)) :
    (hochschildBarSimplicial k A).δ i = ModuleCat.ofHom (hochschildBarFace k A n i) :=
  (rfl)

/-- The faces of the bar construction are the Hochschild faces. -/
theorem hochschildBarFace_apply (n : ℕ) (i : Fin (n + 2)) (x : hochschildBarChains k A (n + 1)) :
    hochschildBarFace k A n i x = hochschildChainFace k A (InnerBimodule k A) n i x :=
  -- `hochschildBarFace k A n i` is `(hochschildSimplicialOver _ _ _ _).δ i`, whose underlying
  -- map is `hochschildSimplicialStructureMapₗ _ (SimplexCategory.δ i).op` by
  -- `hochschildSimplicialOver_map` and `ModuleCat.hom_ofHom`. Rewriting with these is not
  -- type-correct, since the terms of `hochschildSimplicialOver` are only definitionally
  -- `ModuleCat.of` the chains; the first step uses these definitional equalities instead.
  (hochschildSimplicialStructureMapₗ_apply _ (SimplexCategory.δ i).op x).trans
    congr($(hochschildSimplicial_δ k A (InnerBimodule k A) i).hom x)

/-- The degeneracies of the bar construction, which insert the unit, linear over the enveloping
algebra. -/
noncomputable def hochschildBarDegeneracy (n : ℕ) (i : Fin (n + 1)) :
    hochschildBarChains k A n →ₗ[A ⊗[k] Aᵐᵒᵖ] hochschildBarChains k A (n + 1) :=
  ((hochschildBarSimplicial k A).σ i).hom

/-- The degeneracies of the simplicial module are the degeneracies of the bar construction. -/
@[simp]
theorem hochschildBarSimplicial_σ {n : ℕ} (i : Fin (n + 1)) :
    (hochschildBarSimplicial k A).σ i = ModuleCat.ofHom (hochschildBarDegeneracy k A n i) :=
  (rfl)

/-- The degeneracies of the bar construction are the Hochschild degeneracies. -/
theorem hochschildBarDegeneracy_apply (n : ℕ) (i : Fin (n + 1)) (x : hochschildBarChains k A n) :
    hochschildBarDegeneracy k A n i x = hochschildChainDegeneracy k A (InnerBimodule k A) n i x :=
  -- As for `TauCeti.hochschildBarFace_apply`, the first step uses `hochschildSimplicialOver_map`
  -- and `ModuleCat.hom_ofHom` definitionally.
  (hochschildSimplicialStructureMapₗ_apply _ (SimplexCategory.σ i).op x).trans
    congr($(hochschildSimplicial_σ k A (InnerBimodule k A) i).hom x)

/-- The boundary `b' = ∑ᵢ (-1)ⁱ dᵢ : Bₙ₊₁(A) → Bₙ(A)` of the bar construction, linear over the
enveloping algebra. -/
noncomputable def hochschildBarBoundary (n : ℕ) :
    hochschildBarChains k A (n + 1) →ₗ[A ⊗[k] Aᵐᵒᵖ] hochschildBarChains k A n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildBarFace k A n i

/-- The boundary of the bar construction is the alternating sum of its faces. -/
theorem hochschildBarBoundary_def (n : ℕ) :
    hochschildBarBoundary k A n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildBarFace k A n i := (rfl)

/-- The boundary of the bar construction is the Hochschild boundary with coefficients in
`InnerBimodule k A`. -/
theorem hochschildBarBoundary_apply (n : ℕ) (x : hochschildBarChains k A (n + 1)) :
    hochschildBarBoundary k A n x = hochschildBoundary k A (InnerBimodule k A) n x := by
  simp only [hochschildBarBoundary_def, LinearMap.sum_apply, LinearMap.smul_apply,
    hochschildBarFace_apply, hochschildBoundary_apply]

section Tensors

variable {k A}

/-- An additive predicate on the bar chains holds once it holds on pure tensors. -/
@[elab_as_elim]
theorem hochschildBarChains_induction {n : ℕ} {P : hochschildBarChains k A n → Prop}
    (tmul : ∀ (a b : A) (v : Fin n → A), P (.of (a ⊗ₜ op b) ⊗ₜ tprod k v))
    (add : ∀ x y, P x → P y → P (x + y)) (x : hochschildBarChains k A n) : P x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add x y hx hy
  | tmul e t =>
    induction t using PiTensorProduct.induction_on with
    | add t u ht hu => rw [TensorProduct.tmul_add]; exact add _ _ ht hu
    | smul_tprod r v =>
      rw [← TensorProduct.smul_tmul]
      suffices h : ∀ e : A ⊗[k] Aᵐᵒᵖ, P (.of e ⊗ₜ tprod k v) from h (r • e).toEnveloping
      intro e
      induction e using TensorProduct.inductionOn with
      | tmul a b => exact tmul a b.unop v
      | add e f he hf => rw [InnerBimodule.of_add, TensorProduct.add_tmul]; exact add _ _ he hf

/-- Two `k`-linear maps out of the bar chains agree once they agree on pure tensors. -/
theorem hochschildBarChains_hom_ext {N : Type*} [AddCommGroup N] [Module k N] {n : ℕ}
    {f g : hochschildBarChains k A n →ₗ[k] N}
    (h : ∀ (a b : A) (v : Fin n → A), f (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      g (.of (a ⊗ₜ op b) ⊗ₜ tprod k v)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using hochschildBarChains_induction with
  | tmul a b v => exact h a b v
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The zeroth face multiplies the first two factors. -/
@[simp]
theorem hochschildBarFace_zero_tmul_tprod {n : ℕ} (a b : A) (v : Fin (n + 1) → A) :
    hochschildBarFace k A n 0 (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      .of ((a * v 0) ⊗ₜ op b) ⊗ₜ tprod k (Fin.tail v) := by
  simp [hochschildBarFace_apply]

/-- The last face multiplies the last two factors. -/
@[simp]
theorem hochschildBarFace_last_tmul_tprod {n : ℕ} (a b : A) (v : Fin (n + 1) → A) :
    hochschildBarFace k A n (Fin.last (n + 1)) (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      .of (a ⊗ₜ op (v (Fin.last n) * b)) ⊗ₜ tprod k (Fin.init v) := by
  simp [hochschildBarFace_apply]

/-- The last face `B₁(A) → B₀(A)`: `a ⊗ a₁ ⊗ b ↦ a ⊗ a₁ b`. -/
@[simp]
theorem hochschildBarFace_one_tmul_tprod (a b : A) (v : Fin 1 → A) :
    hochschildBarFace k A 0 1 (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      .of (a ⊗ₜ op (v 0 * b)) ⊗ₜ tprod k (Fin.init v) :=
  hochschildBarFace_last_tmul_tprod a b v

/-- The inner faces multiply two adjacent inner factors. -/
@[simp]
theorem hochschildBarFace_castSucc_succ_tmul_tprod {n : ℕ} (j : Fin n) (a b : A)
    (v : Fin (n + 1) → A) :
    hochschildBarFace k A n j.castSucc.succ (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      .of (a ⊗ₜ op b) ⊗ₜ tprod k (Fin.contractNth j.castSucc (· * ·) v) := by
  rw [hochschildBarFace_apply, hochschildChainFace_castSucc_succ_tmul_tprod]

/-- The degeneracies insert the unit. -/
@[simp]
theorem hochschildBarDegeneracy_tmul_tprod {n : ℕ} (i : Fin (n + 1)) (a b : A) (v : Fin n → A) :
    hochschildBarDegeneracy k A n i (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      .of (a ⊗ₜ op b) ⊗ₜ tprod k (i.insertNth 1 v) := by
  rw [hochschildBarDegeneracy_apply, hochschildChainDegeneracy_tmul_tprod]

end Tensors

/-- The terms of the bar complex are extended from `k`: `Bₙ(A) ≃ Aᵉ ⊗[k] A^{⊗n}`, sending
`a₀ ⊗ ⋯ ⊗ aₙ₊₁` to `(a₀ ⊗ op aₙ₊₁) ⊗ (a₁ ⊗ ⋯ ⊗ aₙ)`. -/
noncomputable def hochschildBarChainsEquiv (n : ℕ) :
    hochschildBarChains k A n ≃ₗ[A ⊗[k] Aᵐᵒᵖ] (A ⊗[k] Aᵐᵒᵖ) ⊗[k] ⨂[k]^n A :=
  TensorProduct.AlgebraTensorModule.congr (InnerBimodule.linearEquiv k A) (LinearEquiv.refl k _)

/-- The equivalence `Bₙ(A) ≃ Aᵉ ⊗[k] A^{⊗n}` on pure tensors. -/
@[simp]
theorem hochschildBarChainsEquiv_tmul (n : ℕ) (x : InnerBimodule k A) (y : ⨂[k]^n A) :
    hochschildBarChainsEquiv k A n (x ⊗ₜ y) = x.toEnveloping ⊗ₜ y :=
  congrArg (· ⊗ₜ y) (InnerBimodule.linearEquiv_apply x)

/-- The inverse equivalence `Aᵉ ⊗[k] A^{⊗n} ≃ Bₙ(A)` on pure tensors. -/
@[simp]
theorem hochschildBarChainsEquiv_symm_tmul (n : ℕ) (e : A ⊗[k] Aᵐᵒᵖ) (y : ⨂[k]^n A) :
    (hochschildBarChainsEquiv k A n).symm (e ⊗ₜ y) = .of e ⊗ₜ y := by
  simp [LinearEquiv.symm_apply_eq]

-- The action `(c ⊗ op d) • a = c * a * d` of the enveloping algebra on `A`.
attribute [local instance] instModuleTensorProductMop

/-- The augmentation `B₀(A) = A ⊗ A → A` of the bar complex, the multiplication `a ⊗ b ↦ a b`. It is
linear over the enveloping algebra, acting on `A` by `(c ⊗ op d) • a = c a d`. -/
noncomputable def hochschildBarAugmentation :
    hochschildBarChains k A 0 →ₗ[A ⊗[k] Aᵐᵒᵖ] A :=
  LinearMap.toSpanSingleton (A ⊗[k] Aᵐᵒᵖ) A 1 ∘ₗ
    (TensorProduct.AlgebraTensorModule.rid k (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] Aᵐᵒᵖ)).toLinearMap ∘ₗ
      (TensorProduct.AlgebraTensorModule.congr (InnerBimodule.linearEquiv k A)
        (PiTensorProduct.isEmptyEquiv (Fin 0))).toLinearMap

variable {k A}

/-- The augmentation multiplies. -/
@[simp]
theorem hochschildBarAugmentation_tmul_tprod (a b : A) (v : Fin 0 → A) :
    hochschildBarAugmentation k A (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) = a * b := by
  simp [hochschildBarAugmentation, TensorProduct.Algebra.smul_def]

attribute [local instance] Algebra.TensorProduct.isScalarTower_enveloping_self

/-- The augmentation coequalizes the two faces `B₁(A) → B₀(A)`, by associativity. -/
theorem hochschildBarAugmentation_comp_hochschildBarFace :
    hochschildBarAugmentation k A ∘ₗ hochschildBarFace k A 0 0 =
      hochschildBarAugmentation k A ∘ₗ hochschildBarFace k A 0 1 := by
  refine LinearMap.restrictScalars_injective k (hochschildBarChains_hom_ext fun a b v ↦ ?_)
  simp [mul_assoc, -op_mul]

variable (k A)

/-- The bar construction, augmented to `A` by the multiplication. -/
-- Exposed so that its terms unfold to those of the bar construction.
@[expose] noncomputable def hochschildBarAugmented :
    SimplicialObject.Augmented (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) :=
  (hochschildBarSimplicial k A).augment (.of _ A) (ModuleCat.ofHom (hochschildBarAugmentation k A))
    (by
      exact SimplicialObject.map_op_comp_eq_of_δ_comp_eq (hochschildBarSimplicial k A)
        (ModuleCat.hom_ext hochschildBarAugmentation_comp_hochschildBarFace))

/-- The augmentation of the bar construction is the multiplication in degree zero. -/
theorem hochschildBarAugmented_hom_app_zero :
    (hochschildBarAugmented k A).hom.app (Opposite.op ⦋0⦌) =
      ModuleCat.ofHom (hochschildBarAugmentation k A) :=
  SimplicialObject.augment_hom_zero _ _ _ _

/-! ### The contracting homotopy -/

/-- The inclusion `a ↦ 1 ⊗ a` of `Aᵐᵒᵖ` in the enveloping algebra. -/
private noncomputable def innerRight : Aᵐᵒᵖ →ₗ[k] InnerBimodule k A :=
  ((InnerBimodule.linearEquiv k A).restrictScalars k).symm.toLinearMap ∘ₗ
    (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := Aᵐᵒᵖ)).toLinearMap

private theorem innerRight_apply (a : Aᵐᵒᵖ) : innerRight k A a = .of (1 ⊗ₜ a) := by
  simp [innerRight]

/-- The section `A → B₀(A)`, `a ↦ 1 ⊗ a`, of the augmentation. It is linear over `k`, and not over
the enveloping algebra. -/
noncomputable def hochschildBarSection : A →ₗ[k] hochschildBarChains k A 0 :=
  (hochschildChainsZeroEquiv k A (InnerBimodule k A)).symm.toLinearMap ∘ₗ
    innerRight k A ∘ₗ (opLinearEquiv k (M := A)).toLinearMap

variable {k A} in
/-- The section is `a ↦ 1 ⊗ a`. -/
@[simp]
theorem hochschildBarSection_apply (a : A) :
    hochschildBarSection k A a = .of (1 ⊗ₜ op a) ⊗ₜ tprod k isEmptyElim := by
  simp [hochschildBarSection, innerRight_apply]

variable {k A} in
/-- The section is `a ↦ 1 ⊗ a`, with any function `v : Fin 0 → A` as the empty tuple of inner
factors. -/
theorem hochschildBarSection_eq_tmul_tprod (a : A) (v : Fin 0 → A) :
    hochschildBarSection k A a = .of (1 ⊗ₜ op a) ⊗ₜ tprod k v := by
  rw [hochschildBarSection_apply, Subsingleton.elim v isEmptyElim]

/-- The contracting homotopy `h : Bₙ(A) → Bₙ₊₁(A)`, `a₀ ⊗ ⋯ ⊗ aₙ₊₁ ↦ 1 ⊗ a₀ ⊗ ⋯ ⊗ aₙ₊₁`. It is
linear over `k` and commutes with the right action of `A`
(`TauCeti.hochschildBarHomotopy_one_tmul_smul`), but not with the left action. -/
noncomputable def hochschildBarHomotopy (n : ℕ) :
    hochschildBarChains k A n →ₗ[k] hochschildBarChains k A (n + 1) :=
  TensorProduct.map (innerRight k A)
      (finConsEquiv k fun _ : Fin (n + 1) ↦ A).toLinearMap ∘ₗ
    (TensorProduct.assoc k Aᵐᵒᵖ A (⨂[k]^n A)).toLinearMap ∘ₗ
    LinearMap.rTensor (⨂[k]^n A) ((TensorProduct.comm k A Aᵐᵒᵖ).toLinearMap ∘ₗ
      ((InnerBimodule.linearEquiv k A).restrictScalars k).toLinearMap)

variable {k A} in
/-- The contracting homotopy on pure tensors. -/
@[simp]
theorem hochschildBarHomotopy_tmul_tprod {n : ℕ} (a b : A) (v : Fin n → A) :
    hochschildBarHomotopy k A n (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      .of (1 ⊗ₜ op b) ⊗ₜ tprod k (Fin.cons a v : Fin (n + 1) → A) := by
  simp [hochschildBarHomotopy, innerRight_apply, finConsEquiv_tmul]

variable {k A}

/-- `μ (1 ⊗ a) = a`. -/
theorem hochschildBarAugmentation_hochschildBarSection (a : A) :
    hochschildBarAugmentation k A (hochschildBarSection k A a) = a := by
  rw [hochschildBarSection_apply, hochschildBarAugmentation_tmul_tprod, one_mul]

/-- The zeroth face undoes the contracting homotopy. -/
@[simp]
theorem hochschildBarFace_zero_hochschildBarHomotopy {n : ℕ} (x : hochschildBarChains k A n) :
    hochschildBarFace k A n 0 (hochschildBarHomotopy k A n x) = x := by
  induction x using hochschildBarChains_induction with
  | tmul a b v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- In degree zero, the other face of the contracting homotopy is `a ⊗ b ↦ 1 ⊗ a b`. -/
theorem hochschildBarFace_one_hochschildBarHomotopy (x : hochschildBarChains k A 0) :
    hochschildBarFace k A 0 1 (hochschildBarHomotopy k A 0 x) =
      hochschildBarSection k A (hochschildBarAugmentation k A x) := by
  induction x using hochschildBarChains_induction with
  | tmul a b v =>
    rw [hochschildBarHomotopy_tmul_tprod, hochschildBarFace_one_tmul_tprod, Fin.cons_zero,
      hochschildBarAugmentation_tmul_tprod]
    exact (hochschildBarSection_eq_tmul_tprod _ _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- In positive degrees, the contracting homotopy shifts the faces by one. -/
theorem hochschildBarFace_succ_hochschildBarHomotopy {n : ℕ} (i : Fin (n + 2))
    (x : hochschildBarChains k A (n + 1)) :
    hochschildBarFace k A (n + 1) i.succ (hochschildBarHomotopy k A (n + 1) x) =
      hochschildBarHomotopy k A n (hochschildBarFace k A n i x) := by
  induction x using hochschildBarChains_induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b v =>
    induction i using Fin.cases with
    | zero =>
      have h := hochschildBarFace_castSucc_succ_tmul_tprod (k := k) (0 : Fin (n + 1)) 1 b
        (Fin.cons a v : Fin (n + 2) → A)
      simpa [Fin.contractNth_zero_cons] using h
    | succ i =>
      induction i using Fin.lastCases with
      | last => simp [Fin.succ_last, Fin.init_cons, -op_mul]
      | cast j =>
        have h := hochschildBarFace_castSucc_succ_tmul_tprod (k := k) j.succ 1 b
          (Fin.cons a v : Fin (n + 2) → A)
        simpa [Fin.contractNth_succ_cons] using h

/-- The contracting homotopy shifts the degeneracies by one. -/
theorem hochschildBarDegeneracy_succ_hochschildBarHomotopy {n : ℕ} (i : Fin (n + 1))
    (x : hochschildBarChains k A n) :
    hochschildBarDegeneracy k A (n + 1) i.succ (hochschildBarHomotopy k A n x) =
      hochschildBarHomotopy k A (n + 1) (hochschildBarDegeneracy k A n i x) := by
  induction x using hochschildBarChains_induction with
  | tmul a b v => simp [Fin.insertNth_succ_cons]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The contracting homotopy commutes with the right action of `A`. -/
@[simp]
theorem hochschildBarHomotopy_one_tmul_smul {n : ℕ} (c : A) (x : hochschildBarChains k A n) :
    hochschildBarHomotopy k A n (((1 : A) ⊗ₜ[k] op c) • x) =
      ((1 : A) ⊗ₜ[k] op c) • hochschildBarHomotopy k A n x := by
  induction x using hochschildBarChains_induction with
  | tmul a b v => simp [TensorProduct.smul_tmul', -op_mul]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- The boundary of the bar construction on pure tensors:
`b'(a ⊗ a₀ ⊗ ⋯ ⊗ aₙ ⊗ b) = a a₀ ⊗ a₁ ⊗ ⋯ ⊗ b + ∑ⱼ (-1)ʲ⁺¹ a ⊗ ⋯ ⊗ aⱼ aⱼ₊₁ ⊗ ⋯ ⊗ b
  + (-1)ⁿ⁺¹ a ⊗ a₀ ⊗ ⋯ ⊗ aₙ b`. -/
theorem hochschildBarBoundary_tmul_tprod (n : ℕ) (a b : A) (v : Fin (n + 1) → A) :
    hochschildBarBoundary k A n (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      .of ((a * v 0) ⊗ₜ op b) ⊗ₜ tprod k (Fin.tail v) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
          (.of (a ⊗ₜ op b) : InnerBimodule k A) ⊗ₜ[k]
            tprod k (Fin.contractNth j.castSucc (· * ·) v) +
        (-1 : ℤ) ^ (n + 1) •
          (.of (a ⊗ₜ op (v (Fin.last n) * b)) : InnerBimodule k A) ⊗ₜ tprod k (Fin.init v) := by
  rw [hochschildBarBoundary_apply, hochschildBoundary_tmul_tprod, InnerBimodule.op_smul_of_tmul,
    InnerBimodule.smul_of_tmul]

/-- `b' h + h μ = id` on `B₀(A)`. -/
theorem hochschildBarBoundary_hochschildBarHomotopy_add_hochschildBarSection
    (x : hochschildBarChains k A 0) :
    hochschildBarBoundary k A 0 (hochschildBarHomotopy k A 0 x) +
      hochschildBarSection k A (hochschildBarAugmentation k A x) = x := by
  rw [hochschildBarBoundary_def, LinearMap.sum_apply, Fin.sum_univ_two, LinearMap.smul_apply,
    LinearMap.smul_apply, hochschildBarFace_zero_hochschildBarHomotopy,
    hochschildBarFace_one_hochschildBarHomotopy]
  simp

/-- `b' h + h b' = id` on `Bₙ₊₁(A)`. -/
theorem hochschildBarBoundary_hochschildBarHomotopy_add_hochschildBarHomotopy {n : ℕ}
    (x : hochschildBarChains k A (n + 1)) :
    hochschildBarBoundary k A (n + 1) (hochschildBarHomotopy k A (n + 1) x) +
      hochschildBarHomotopy k A n (hochschildBarBoundary k A n x) = x := by
  simp only [hochschildBarBoundary_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [hochschildBarFace_zero_hochschildBarHomotopy,
    hochschildBarFace_succ_hochschildBarHomotopy, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero,
    one_smul, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, neg_add_cancel_right]

/-- For every `k`-module `V`, the sequence `Bₙ₊₂(A) ⊗ V → Bₙ₊₁(A) ⊗ V → Bₙ(A) ⊗ V` is exact, by the
contracting homotopy. No flatness over `k` is needed. -/
theorem exact_rTensor_hochschildBarBoundary (V : Type*) [AddCommGroup V] [Module k V] (n : ℕ) :
    Function.Exact (((hochschildBarBoundary k A (n + 1)).restrictScalars k).rTensor V)
      (((hochschildBarBoundary k A n).restrictScalars k).rTensor V) := by
  have h : (hochschildBarBoundary k A (n + 1)).restrictScalars k ∘ₗ
        hochschildBarHomotopy k A (n + 1) +
      hochschildBarHomotopy k A n ∘ₗ (hochschildBarBoundary k A n).restrictScalars k = .id :=
    LinearMap.ext hochschildBarBoundary_hochschildBarHomotopy_add_hochschildBarHomotopy
  have hb : (hochschildBarBoundary k A n).restrictScalars k ∘ₗ
      (hochschildBarBoundary k A (n + 1)).restrictScalars k = 0 := LinearMap.ext fun x ↦ by
    simp [hochschildBarBoundary_apply, hochschildBoundary_hochschildBoundary]
  refine fun x ↦ ⟨fun hx ↦ ⟨(hochschildBarHomotopy k A (n + 1)).rTensor V x, ?_⟩, ?_⟩
  · have := LinearMap.congr_fun (congrArg (LinearMap.rTensor V) h) x
    simpa [LinearMap.rTensor_add, LinearMap.rTensor_comp, hx] using this
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hb, LinearMap.rTensor_zero,
      LinearMap.zero_apply]

end TauCeti
