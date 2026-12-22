/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.Algebra.Azumaya.Defs
public import TauCeti.RingTheory.HochschildHomology.Functoriality
public import TauCeti.RingTheory.HochschildHomology.InnerBimodule
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.AlgebraicTopology.SimplicialObject.Augment
import TauCeti.Data.Fin.Tuple.Basic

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
the coefficients by bimodule endomorphisms (`TauCeti.hochschildSimplicialMapₗ`).

Prepending the unit, `h(a₀ ⊗ ⋯ ⊗ aₙ₊₁) = 1 ⊗ a₀ ⊗ ⋯ ⊗ aₙ₊₁`, contracts the augmented bar
construction over `k`. The map `h` commutes with the right action of `A` and not with the left one.

## Main definitions

* `TauCeti.hochschildBarChains`: the terms `Bₙ(A)`.
* `TauCeti.hochschildBarSimplicial`: the bar construction as a simplicial `Aᵉ`-module.
* `TauCeti.hochschildBarFace`, `TauCeti.hochschildBarDegeneracy`: its faces and degeneracies.
* `TauCeti.hochschildBarBoundary`: the alternating sum `b'` of the faces.
* `TauCeti.hochschildBarAugmentation`, `TauCeti.hochschildBarAugmented`: the augmentation to `A`.
* `TauCeti.hochschildBarSection`, `TauCeti.hochschildBarHomotopy`: the contracting homotopy.

## Main results

* `TauCeti.hochschildBarBoundary_hochschildBarHomotopy_zero_add`,
  `TauCeti.hochschildBarBoundary_hochschildBarHomotopy_succ_add`: `b' h + h μ = id`
  in degree zero and `b' h + h b' = id` in positive degrees, where `b'` is the alternating sum of
  the faces.
* `TauCeti.hochschildBarHomotopy_one_tmul_smul`: `h` commutes with the right action of `A`.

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
    SimplicialObject (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) where
  obj n := ModuleCat.of _ (hochschildBarChains k A n.unop.len)
  map f := ModuleCat.ofHom (hochschildSimplicialMapₗ (A ⊗[k] Aᵐᵒᵖ) f)
  map_id n := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (hochschildSimplicialMapₗ_apply _ _ x).trans
      congr($((hochschildSimplicial k A (InnerBimodule k A)).map_id n).hom x)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    ((hochschildSimplicialMapₗ_apply _ _ x).trans
      congr($((hochschildSimplicial k A (InnerBimodule k A)).map_comp f g).hom x)).trans <|
      ((hochschildSimplicialMapₗ_apply _ g _).trans
        congr(((hochschildSimplicial k A (InnerBimodule k A)).map g).hom
          $(hochschildSimplicialMapₗ_apply _ f x))).symm

/-- The faces of the bar construction, linear over the enveloping algebra. The `i`-th face of
`a₀ ⊗ ⋯ ⊗ aₙ₊₂` multiplies `aᵢ` by `aᵢ₊₁`. -/
-- Exposed because it is a structure map of the bar construction by definition.
@[expose] noncomputable def hochschildBarFace (n : ℕ) (i : Fin (n + 2)) :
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
  (hochschildSimplicialMapₗ_apply _ (SimplexCategory.δ i).op x).trans
    congr($(hochschildSimplicial_δ k A (InnerBimodule k A) i).hom x)

/-- The degeneracies of the bar construction, which insert the unit, linear over the enveloping
algebra. -/
-- Exposed because it is a structure map of the bar construction by definition.
@[expose] noncomputable def hochschildBarDegeneracy (n : ℕ) (i : Fin (n + 1)) :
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
  (hochschildSimplicialMapₗ_apply _ (SimplexCategory.σ i).op x).trans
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

variable {k A} in
/-- Two `k`-linear maps out of the bar chains agree once they agree on pure tensors. -/
theorem hochschildBarChains_hom_ext {N : Type*} [AddCommGroup N] [Module k N] {n : ℕ}
    {f g : hochschildBarChains k A n →ₗ[k] N}
    (h : ∀ (a b : A) (v : Fin n → A), f (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      g (.of (a ⊗ₜ op b) ⊗ₜ tprod k v)) : f = g := by
  refine hochschildChains_hom_ext fun ⟨x⟩ v ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact h a b.unop v
  | add x y hx hy =>
    have : (InnerBimodule.of (x + y) : InnerBimodule k A) = .of x + .of y :=
      InnerBimodule.ext (by simp)
    rw [this, TensorProduct.add_tmul, map_add, map_add, hx, hy]

-- The action `(c ⊗ op d) • a = c * a * d` of the enveloping algebra on `A`.
attribute [local instance] instModuleTensorProductMop

/-- The augmentation `B₀(A) = A ⊗ A → A` of the bar complex, the multiplication `a ⊗ b ↦ a b`. It is
linear over the enveloping algebra, acting on `A` by `(c ⊗ op d) • a = c a d`. -/
noncomputable def hochschildBarAugmentation :
    hochschildBarChains k A 0 →ₗ[A ⊗[k] Aᵐᵒᵖ] A where
  toFun x := (hochschildChainsZeroEquiv k A (InnerBimodule k A) x).toEnveloping • (1 : A)
  map_add' x y := by rw [map_add, InnerBimodule.toEnveloping_add, add_smul]
  map_smul' e x := by
    have : hochschildChainsZeroEquiv k A (InnerBimodule k A) (e • x) =
        e • hochschildChainsZeroEquiv k A (InnerBimodule k A) x := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
      | tmul m a =>
        induction a using PiTensorProduct.induction_on with
        | smul_tprod r a =>
          rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.tmul_smul,
            map_smul, map_smul, hochschildChainsZeroEquiv_tmul_tprod,
            hochschildChainsZeroEquiv_tmul_tprod, smul_comm]
        | add x y hx hy => rw [TensorProduct.tmul_add, smul_add, map_add, hx, hy, map_add, smul_add]
    rw [this, InnerBimodule.toEnveloping_smul, mul_smul, RingHom.id_apply]

variable {k A}

/-- The augmentation multiplies. -/
@[simp]
theorem hochschildBarAugmentation_tmul_tprod (a b : A) (v : Fin 0 → A) :
    hochschildBarAugmentation k A (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) = a * b := by
  refine congr($(hochschildChainsZeroEquiv_tmul_tprod (k := k)
    (InnerBimodule.of (a ⊗ₜ op b) : InnerBimodule k A) v).toEnveloping • (1 : A)).trans ?_
  change a • op b • (1 : A) = _
  simp

/-- The action of the enveloping algebra on `A` extends the action of the base ring. -/
theorem isScalarTower_enveloping_self : IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) A :=
  Algebra.TensorProduct.isScalarTower_module A

attribute [local instance] isScalarTower_enveloping_self

/-- The augmentation coequalizes the two faces `B₁(A) → B₀(A)`, by associativity. -/
theorem hochschildBarAugmentation_comp_hochschildBarFace :
    hochschildBarAugmentation k A ∘ₗ hochschildBarFace k A 0 0 =
      hochschildBarAugmentation k A ∘ₗ hochschildBarFace k A 0 1 := by
  refine LinearMap.restrictScalars_injective k (hochschildBarChains_hom_ext fun a b v ↦ ?_)
  simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, hochschildBarFace_apply]
  rw [hochschildChainFace_zero_tmul_tprod, show (1 : Fin 2) = Fin.last 1 from rfl,
    hochschildChainFace_last_tmul_tprod, InnerBimodule.op_smul_of_tmul, InnerBimodule.smul_of_tmul,
    hochschildBarAugmentation_tmul_tprod, hochschildBarAugmentation_tmul_tprod, mul_assoc,
    show Fin.last 0 = 0 from rfl]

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
    TensorProduct.mk k A Aᵐᵒᵖ 1

private theorem innerRight_apply (a : Aᵐᵒᵖ) : innerRight k A a = .of (1 ⊗ₜ a) :=
  InnerBimodule.linearEquiv_symm_apply _

/-- The section `A → B₀(A)`, `a ↦ 1 ⊗ a`, of the augmentation. It is linear over `k`, and not over
the enveloping algebra. -/
noncomputable def hochschildBarSection : A →ₗ[k] hochschildBarChains k A 0 :=
  (TensorProduct.mk k (InnerBimodule k A) (⨂[k]^0 A)).flip (tprod k isEmptyElim) ∘ₗ
    innerRight k A ∘ₗ (opLinearEquiv k (M := A)).toLinearMap

variable {k A} in
/-- The section is `a ↦ 1 ⊗ a`. -/
theorem hochschildBarSection_apply (a : A) (v : Fin 0 → A) :
    hochschildBarSection k A a = .of (1 ⊗ₜ op a) ⊗ₜ tprod k v := by
  rw [Subsingleton.elim v isEmptyElim]
  exact congrArg (· ⊗ₜ[k] tprod k isEmptyElim) (innerRight_apply k A (op a))

/-- The contracting homotopy `h : Bₙ(A) → Bₙ₊₁(A)`, `a₀ ⊗ ⋯ ⊗ aₙ₊₁ ↦ 1 ⊗ a₀ ⊗ ⋯ ⊗ aₙ₊₁`. It is
linear over `k` and commutes with the right action of `A`
(`TauCeti.hochschildBarHomotopy_one_tmul_smul`), but not with the left action. -/
noncomputable def hochschildBarHomotopy (n : ℕ) :
    hochschildBarChains k A n →ₗ[k] hochschildBarChains k A (n + 1) :=
  TensorProduct.map (innerRight k A) (TensorProduct.lift (PiTensorProduct.lift.toLinearMap ∘ₗ
      (tprod k (s := fun _ : Fin (n + 1) ↦ A)).curryLeft)) ∘ₗ
    (TensorProduct.assoc k Aᵐᵒᵖ A (⨂[k]^n A)).toLinearMap ∘ₗ
    LinearMap.rTensor (⨂[k]^n A) ((TensorProduct.comm k A Aᵐᵒᵖ).toLinearMap ∘ₗ
      ((InnerBimodule.linearEquiv k A).restrictScalars k).toLinearMap)

variable {k A} in
/-- The contracting homotopy on pure tensors. -/
@[simp]
theorem hochschildBarHomotopy_tmul_tprod {n : ℕ} (a b : A) (v : Fin n → A) :
    hochschildBarHomotopy k A n (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      .of (1 ⊗ₜ op b) ⊗ₜ tprod k (Fin.cons a v : Fin (n + 1) → A) := by
  simp [hochschildBarHomotopy, innerRight_apply]

variable {k A}

/-- `μ (1 ⊗ a) = a`. -/
@[simp]
theorem hochschildBarAugmentation_hochschildBarSection (a : A) :
    hochschildBarAugmentation k A (hochschildBarSection k A a) = a := by
  rw [hochschildBarSection_apply _ isEmptyElim, hochschildBarAugmentation_tmul_tprod, one_mul]

/-- The zeroth face undoes the contracting homotopy. -/
@[simp]
theorem hochschildBarFace_zero_hochschildBarHomotopy {n : ℕ} (x : hochschildBarChains k A n) :
    hochschildBarFace k A n 0 (hochschildBarHomotopy k A n x) = x := by
  refine LinearMap.congr_fun (f := (hochschildBarFace k A n 0).restrictScalars k ∘ₗ
    hochschildBarHomotopy k A n) (g := LinearMap.id) (hochschildBarChains_hom_ext fun a b v ↦ ?_) x
  simp [hochschildBarFace_apply]

/-- In degree zero, the other face of the contracting homotopy is `a ⊗ b ↦ 1 ⊗ a b`. -/
theorem hochschildBarFace_one_hochschildBarHomotopy (x : hochschildBarChains k A 0) :
    hochschildBarFace k A 0 1 (hochschildBarHomotopy k A 0 x) =
      hochschildBarSection k A (hochschildBarAugmentation k A x) := by
  refine LinearMap.congr_fun (f := (hochschildBarFace k A 0 1).restrictScalars k ∘ₗ
    hochschildBarHomotopy k A 0) (g := hochschildBarSection k A ∘ₗ
      (hochschildBarAugmentation k A).restrictScalars k)
    (hochschildBarChains_hom_ext fun a b v ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    hochschildBarHomotopy_tmul_tprod, hochschildBarFace_apply,
    show (1 : Fin 2) = Fin.last 1 from rfl,
    hochschildChainFace_last_tmul_tprod, InnerBimodule.smul_of_tmul,
    hochschildBarAugmentation_tmul_tprod]
  exact (hochschildBarSection_apply (a * b) _).symm

/-- In positive degrees, the contracting homotopy shifts the faces by one. -/
theorem hochschildBarFace_succ_hochschildBarHomotopy {n : ℕ} (i : Fin (n + 2))
    (x : hochschildBarChains k A (n + 1)) :
    hochschildBarFace k A (n + 1) i.succ (hochschildBarHomotopy k A (n + 1) x) =
      hochschildBarHomotopy k A n (hochschildBarFace k A n i x) := by
  refine LinearMap.congr_fun (f := (hochschildBarFace k A (n + 1) i.succ).restrictScalars k ∘ₗ
    hochschildBarHomotopy k A (n + 1)) (g := hochschildBarHomotopy k A n ∘ₗ
      (hochschildBarFace k A n i).restrictScalars k)
    (hochschildBarChains_hom_ext fun a b v ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    hochschildBarHomotopy_tmul_tprod, hochschildBarFace_apply]
  induction i using Fin.cases with
  | zero =>
    rw [hochschildChainFace_zero_tmul_tprod, InnerBimodule.op_smul_of_tmul,
      hochschildBarHomotopy_tmul_tprod, ← Fin.castSucc_zero,
      hochschildChainFace_castSucc_succ_tmul_tprod, Fin.castSucc_zero, Fin.contractNth_zero_cons]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.succ_last, hochschildChainFace_last_tmul_tprod,
        hochschildChainFace_last_tmul_tprod, InnerBimodule.smul_of_tmul,
        InnerBimodule.smul_of_tmul, hochschildBarHomotopy_tmul_tprod, Fin.init_cons,
        ← Fin.succ_last, Fin.cons_succ]
    | cast j =>
      rw [hochschildChainFace_castSucc_succ_tmul_tprod, hochschildBarHomotopy_tmul_tprod,
        Fin.succ_castSucc, hochschildChainFace_castSucc_succ_tmul_tprod, ← Fin.succ_castSucc,
        Fin.contractNth_succ_cons]

/-- The contracting homotopy shifts the degeneracies by one. -/
theorem hochschildBarDegeneracy_succ_hochschildBarHomotopy {n : ℕ} (i : Fin (n + 1))
    (x : hochschildBarChains k A n) :
    hochschildBarDegeneracy k A (n + 1) i.succ (hochschildBarHomotopy k A n x) =
      hochschildBarHomotopy k A (n + 1) (hochschildBarDegeneracy k A n i x) := by
  refine LinearMap.congr_fun (f := (hochschildBarDegeneracy k A (n + 1) i.succ).restrictScalars k ∘ₗ
    hochschildBarHomotopy k A n) (g := hochschildBarHomotopy k A (n + 1) ∘ₗ
      (hochschildBarDegeneracy k A n i).restrictScalars k)
    (hochschildBarChains_hom_ext fun a b v ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    hochschildBarHomotopy_tmul_tprod, hochschildBarDegeneracy_apply,
    hochschildChainDegeneracy_tmul_tprod, Fin.insertNth_succ_cons]

/-- The contracting homotopy commutes with the right action of `A`. -/
theorem hochschildBarHomotopy_one_tmul_smul {n : ℕ} (c : A) (x : hochschildBarChains k A n) :
    hochschildBarHomotopy k A n (((1 : A) ⊗ₜ[k] op c) • x) =
      ((1 : A) ⊗ₜ[k] op c) • hochschildBarHomotopy k A n x := by
  refine LinearMap.congr_fun (f := hochschildBarHomotopy k A n ∘ₗ
    Algebra.lsmul k k _ ((1 : A) ⊗ₜ[k] op c)) (g := Algebra.lsmul k k _ ((1 : A) ⊗ₜ[k] op c) ∘ₗ
      hochschildBarHomotopy k A n) (hochschildBarChains_hom_ext fun a b v ↦ ?_) x
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, TensorProduct.smul_tmul',
    InnerBimodule.tmul_smul_of_tmul, one_mul, hochschildBarHomotopy_tmul_tprod]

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
theorem hochschildBarBoundary_hochschildBarHomotopy_zero_add (x : hochschildBarChains k A 0) :
    hochschildBarBoundary k A 0 (hochschildBarHomotopy k A 0 x) +
      hochschildBarSection k A (hochschildBarAugmentation k A x) = x := by
  rw [hochschildBarBoundary_def, LinearMap.sum_apply, Fin.sum_univ_two, LinearMap.smul_apply,
    LinearMap.smul_apply, hochschildBarFace_zero_hochschildBarHomotopy,
    hochschildBarFace_one_hochschildBarHomotopy]
  simp

/-- `b' h + h b' = id` on `Bₙ₊₁(A)`. -/
theorem hochschildBarBoundary_hochschildBarHomotopy_succ_add {n : ℕ}
    (x : hochschildBarChains k A (n + 1)) :
    hochschildBarBoundary k A (n + 1) (hochschildBarHomotopy k A (n + 1) x) +
      hochschildBarHomotopy k A n (hochschildBarBoundary k A n x) = x := by
  simp only [hochschildBarBoundary_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [hochschildBarFace_zero_hochschildBarHomotopy,
    hochschildBarFace_succ_hochschildBarHomotopy, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero,
    one_smul, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, neg_add_cancel_right]

end TauCeti
