/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Corner.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RingTheory.Morita.Corner.Exact
public import TauCeti.Algebra.Module.Projective.Semilinear

/-!
# Induction along a ring homomorphism into a corner ring

Let `e` be an idempotent of a ring `B` and let `φ : A →+* eBe` be a unital ring homomorphism into
its corner ring (`IsIdempotentElem.Corner`). Composing with the inclusion `eBe ⊆ B` gives a
*nonunital* map `A → B` sending `1` to `e`. Induction and restriction for algebras whose units
decompose into idempotents are defined along such maps, for instance the concatenation maps
`R(ν) ⊗ R(ν′) → R(ν + ν′)` of quiver Hecke algebras. The construction applies to an arbitrary
homomorphism `φ`; injectivity is never used.

* **Restriction** sends a `B`-module `M` to its piece `eM`, an `eBe`-module
  (`IsIdempotentElem.cornerFunctor`), regarded as an `A`-module through `φ`.
* **Induction** sends an `A`-module `N` to `Be ⊗_A N` (`IsIdempotentElem.Induction`), where the
  left ideal `Be` is a `(B, A)`-bimodule, `A` acting on the right through `φ`
  (`IsIdempotentElem.InductionBimodule`).

Induction is left adjoint to restriction (`IsIdempotentElem.Induction.adjunction`): a
`B`-linear map `f : Be ⊗_A N → M` corresponds to the `A`-linear map `n ↦ f(e ⊗ n)` into `eM`, and
an `A`-linear map `g : N → eM` to `b ⊗ n ↦ b • g n`. This is Frobenius reciprocity for
non-unital homomorphisms. For `e = 1` it recovers extension of scalars
(`TauCeti.BalancedExtension.adjunction`), and for `φ` the identity of `eBe` it is the left adjoint
`N ↦ Be ⊗_{eBe} N` of the corner functor.

## Main definitions

* `IsIdempotentElem.InductionBimodule he φ`: the left ideal `Be` as a `(B, A)`-bimodule.
* `IsIdempotentElem.Induction he φ N`: the induced module `Be ⊗_A N`, a `B`-module.
* `IsIdempotentElem.Induction.tmul he φ b n`: the tensor `be ⊗ n`.
* `IsIdempotentElem.Induction.lift`: the `B`-linear map `Be ⊗_A N → M` induced by a
  `φ`-semilinear map `N → eM`.
* `IsIdempotentElem.Induction.functor he φ`: induction as a functor `ModuleCat A ⥤ ModuleCat B`.
* `IsIdempotentElem.Induction.adjunction he φ`: induction is left adjoint to
  `he.cornerFunctor ⋙ ModuleCat.restrictScalars φ`.
* `IsIdempotentElem.Induction.baseModule`: the `k`-module structure of `Be ⊗_A N` through
  `algebraMap k B`, for a `k`-algebra `B`.
* `IsIdempotentElem.Induction.spanSingletonEquiv he φ hf`: the module induced from the left
  ideal `Af` of an idempotent `f` is the left ideal `B φ(f)`.

## Main results

* `IsIdempotentElem.Induction.includeRight_bijective`: when `φ` is bijective, `n ↦ e ⊗ n`
  identifies `N` with the corner of `Be ⊗_A N`.
* `IsIdempotentElem.Induction.finite` and `IsIdempotentElem.Induction.projective`: induction
  preserves finitely generated modules and projective modules. Projectivity follows by lifting
  maps through surjections on corners and applying the universal property of induction.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, for induction and restriction along non-unital embeddings.
* C. A. Weibel, *The K-book*, Chapter I, §2, for extension of scalars and its adjunction.
-/

public section

open CategoryTheory MulOpposite
open scoped Pointwise

universe u₁ u₂ v w

namespace IsIdempotentElem

variable {A : Type u₁} {B : Type u₂} [Ring A] [Ring B] {e : B} (he : IsIdempotentElem e)
  (φ : A →+* he.Corner)

/-- The left ideal `Be` of an idempotent `e`, as a `(B, A)`-bimodule through a ring homomorphism
`φ : A →+* eBe`: `B` acts on the left by multiplication, and `A` on the right by
`x · a = x * φ(a)`. It is a type synonym so that the right action is not an instance on the ideal
itself. -/
@[expose]
def InductionBimodule (_φ : A →+* he.Corner) : Type u₂ := (Ideal.span {e} : Ideal B)

namespace InductionBimodule

instance : AddCommGroup (he.InductionBimodule φ) :=
  inferInstanceAs (AddCommGroup (Ideal.span {e} : Ideal B))

instance : Module B (he.InductionBimodule φ) :=
  inferInstanceAs (Module B (Ideal.span {e} : Ideal B))

variable {he φ}

/-- The identification of `he.InductionBimodule φ` with the left ideal `Be`. -/
def toIdeal : he.InductionBimodule φ ≃ₗ[B] (Ideal.span {e} : Ideal B) := LinearEquiv.refl _ _

/-- The underlying element of `B`. -/
def val (x : he.InductionBimodule φ) : B := (toIdeal x : B)

@[simp]
theorem coe_toIdeal (x : he.InductionBimodule φ) : (toIdeal x : B) = x.val := (rfl)

@[simp]
theorem val_toIdeal_symm (x : (Ideal.span {e} : Ideal B)) :
    ((toIdeal (φ := φ)).symm x).val = (x : B) := (rfl)

/-- The element `b * e` of `Be`. -/
def mk (b : B) : he.InductionBimodule φ :=
  toIdeal.symm ⟨b * e, Ideal.mul_mem_left _ b (Ideal.mem_span_singleton_self e)⟩

@[simp]
theorem val_mk (b : B) : (mk b : he.InductionBimodule φ).val = b * e := (rfl)

@[ext]
theorem ext {x y : he.InductionBimodule φ} (h : x.val = y.val) : x = y :=
  toIdeal.injective (Subtype.ext h)

/-- The idempotent `e` is a right unit for every element of `Be`. -/
@[simp]
theorem val_mul_self (x : he.InductionBimodule φ) : x.val * e = x.val :=
  (TauCeti.mem_span_singleton_iff_mul_eq_self he).1 (toIdeal x).property

@[simp]
theorem mk_val (x : he.InductionBimodule φ) : mk x.val = x :=
  ext (by rw [val_mk, val_mul_self])

@[simp]
theorem val_zero : (0 : he.InductionBimodule φ).val = 0 := (rfl)

@[simp]
theorem val_add (x y : he.InductionBimodule φ) : (x + y).val = x.val + y.val := (rfl)

@[simp]
theorem val_smul (b : B) (x : he.InductionBimodule φ) : (b • x).val = b * x.val := (rfl)

@[simp]
theorem val_zsmul (z : ℤ) (x : he.InductionBimodule φ) : (z • x).val = z • x.val := (rfl)

theorem mk_add (b b' : B) : (mk (b + b') : he.InductionBimodule φ) = mk b + mk b' :=
  ext (by simp [add_mul])

instance : SMul Aᵐᵒᵖ (he.InductionBimodule φ) where
  smul a x := toIdeal.symm ⟨x.val * (φ a.unop).val,
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).2 (by rw [mul_assoc, he.corner_val_mul])⟩

/-- `A` acts on `Be` on the right through `φ`. -/
@[simp]
theorem val_op_smul (a : A) (x : he.InductionBimodule φ) :
    (op a • x).val = x.val * (φ a).val := (rfl)

instance : Module Aᵐᵒᵖ (he.InductionBimodule φ) where
  one_smul x := ext (by
    rw [← MulOpposite.op_one, val_op_smul, map_one, Corner.val_one, val_mul_self])
  mul_smul a a' x := ext (by
    induction a using MulOpposite.rec'
    induction a' using MulOpposite.rec'
    rw [← MulOpposite.op_mul, val_op_smul, val_op_smul, val_op_smul, map_mul, Corner.val_mul,
      mul_assoc])
  smul_zero a := ext (by
    induction a using MulOpposite.rec'
    rw [val_op_smul, val_zero, zero_mul])
  smul_add a x y := ext (by
    induction a using MulOpposite.rec'
    rw [val_op_smul, val_add, val_add, val_op_smul, val_op_smul, add_mul])
  add_smul a a' x := ext (by
    induction a using MulOpposite.rec'
    induction a' using MulOpposite.rec'
    rw [← MulOpposite.op_add, val_op_smul, val_add, val_op_smul, val_op_smul, map_add,
      Corner.val_add, mul_add])
  zero_smul x := ext (by
    rw [← MulOpposite.op_zero, val_op_smul, map_zero, Corner.val_zero, mul_zero, val_zero])

instance : SMulCommClass B Aᵐᵒᵖ (he.InductionBimodule φ) where
  smul_comm b a x := ext (by
    induction a using MulOpposite.rec'
    simp only [val_smul, val_op_smul, mul_assoc])

end InductionBimodule

/-- The module `Be ⊗_A N` induced from a left `A`-module `N` along a ring homomorphism
`φ : A →+* eBe` into a corner ring. It is a left `B`-module through the first factor. -/
abbrev Induction (N : Type v) [AddCommGroup N] [Module A N] : Type (max u₂ v) :=
  TauCeti.BalancedTensorProduct ℤ A (he.InductionBimodule φ) N

namespace Induction

variable (N : Type v) [AddCommGroup N] [Module A N]

/-- The left `B`-module structure of `Be ⊗_A N`, by multiplication on the first factor. -/
instance : Module B (he.Induction φ N) :=
  TauCeti.BalancedTensorProduct.leftModule (k := ℤ) (A := A) (M := he.InductionBimodule φ)
    (N := N) B

variable {N}

/-- The tensor `be ⊗ n` in `Be ⊗_A N`. -/
def tmul (b : B) (n : N) : he.Induction φ N :=
  TauCeti.BalancedTensorProduct.tmul ℤ A (InductionBimodule.mk b) n

theorem tmul_def (b : B) (n : N) :
    tmul he φ b n = TauCeti.BalancedTensorProduct.tmul ℤ A (InductionBimodule.mk b) n := (rfl)

variable {he φ}

@[simp]
theorem tmul_mul_self (b : B) (n : N) : tmul he φ (b * e) n = tmul he φ b n := by
  rw [tmul_def, tmul_def]
  congr 1
  exact InductionBimodule.ext (by simp [mul_assoc, he.eq])

@[simp]
theorem tmul_self (n : N) : tmul he φ e n = tmul he φ 1 n := by
  simpa using tmul_mul_self (he := he) (φ := φ) 1 n

@[simp]
theorem zero_tmul (n : N) : tmul he φ 0 n = 0 := by
  rw [tmul_def, ← TauCeti.BalancedTensorProduct.zero_tmul ℤ A (M := he.InductionBimodule φ) n]
  congr 1
  exact InductionBimodule.ext (zero_mul e)

@[simp]
theorem tmul_zero (b : B) : tmul he φ b (0 : N) = 0 :=
  TauCeti.BalancedTensorProduct.tmul_zero ℤ A _

theorem add_tmul (b b' : B) (n : N) :
    tmul he φ (b + b') n = tmul he φ b n + tmul he φ b' n := by
  rw [tmul_def, InductionBimodule.mk_add, TauCeti.BalancedTensorProduct.add_tmul]
  rfl

theorem tmul_add (b : B) (n n' : N) :
    tmul he φ b (n + n') = tmul he φ b n + tmul he φ b n' :=
  TauCeti.BalancedTensorProduct.tmul_add ℤ A _ n n'

/-- The balancing relation `be ⊗ (a • n) = (b φ(a)) ⊗ n`. -/
theorem tmul_smul (b : B) (a : A) (n : N) :
    tmul he φ b (a • n) = tmul he φ (b * (φ a).val) n := by
  rw [tmul_def, tmul_def, ← TauCeti.BalancedTensorProduct.balance]
  congr 1
  exact InductionBimodule.ext (by simp [mul_assoc])

/-- `B` acts on `Be ⊗_A N` by left multiplication on the first factor. -/
@[simp]
theorem smul_tmul (b b' : B) (n : N) : b • tmul he φ b' n = tmul he φ (b * b') n := by
  rw [tmul_def, tmul_def]
  refine (TauCeti.BalancedTensorProduct.smul_tmul_left (k := ℤ) (A := A) (N := N) B b _
    n).trans ?_
  congr 1
  exact InductionBimodule.ext (by simp [mul_assoc])

theorem tmul_eq_smul_one_tmul (b : B) (n : N) : tmul he φ b n = b • tmul he φ 1 n := by
  rw [smul_tmul, mul_one]

/-- Scalars from `A` pass through `e ⊗ -` along `φ`: `e ⊗ (a • n) = φ(a) • (e ⊗ n)`. -/
theorem one_tmul_smul (a : A) (n : N) :
    tmul he φ 1 (a • n) = (φ a).val • tmul he φ 1 n := by
  rw [tmul_smul, one_mul, tmul_eq_smul_one_tmul]

/-- Induction on `Be ⊗_A N` by pure tensors and addition. -/
@[elab_as_elim]
theorem induction_on {C : he.Induction φ N → Prop} (x : he.Induction φ N)
    (tmul : ∀ b n, C (Induction.tmul he φ b n)) (add : ∀ x y, C x → C y → C (x + y)) : C x :=
  TauCeti.BalancedTensorProduct.induction_on ℤ A x
    (fun x n ↦ by simpa [tmul_def] using tmul x.val n) add

variable {Q : Type w} [AddCommGroup Q] [Module B Q]

/-- `B`-linear maps out of `Be ⊗_A N` agree once they agree on the tensors `e ⊗ n`. -/
@[ext high]
theorem hom_ext {f g : he.Induction φ N →ₗ[B] Q}
    (h : ∀ n, f (tmul he φ 1 n) = g (tmul he φ 1 n)) : f = g := by
  ext x
  induction x using induction_on with
  | tmul b n => rw [tmul_eq_smul_one_tmul, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The tensor `e ⊗ n` lies in the piece `e • (Be ⊗_A N)`. -/
theorem tmul_one_mem_smul_top (n : N) :
    tmul he φ 1 n ∈ e • (⊤ : Submodule ℤ (he.Induction φ N)) :=
  he.mem_smul_top_iff_smul_eq_self.2 (by rw [smul_tmul, mul_one, tmul_self])

variable (he φ N) in
/-- The `φ`-semilinear map `n ↦ e ⊗ n` into the piece `e • (Be ⊗_A N)`, the unit of the
adjunction between induction and restriction. -/
def includeRight : N →ₛₗ[φ] ↥(e • (⊤ : Submodule ℤ (he.Induction φ N))) where
  toFun n := ⟨tmul he φ 1 n, tmul_one_mem_smul_top n⟩
  map_add' n n' := Subtype.ext (tmul_add 1 n n')
  map_smul' a n := Subtype.ext (one_tmul_smul a n)

@[simp]
theorem coe_includeRight_apply (n : N) : (includeRight he φ N n : he.Induction φ N) =
    tmul he φ 1 n := (rfl)

/-- When `φ` is surjective, every multiple `e • x` in `Be ⊗_A N` is of the form `e ⊗ n`. -/
theorem exists_tmul_one_eq_smul (hφ : Function.Surjective φ) (x : he.Induction φ N) :
    ∃ n : N, tmul he φ 1 n = e • x := by
  induction x using induction_on with
  | tmul b n =>
    obtain ⟨a, ha⟩ := hφ (he.compress b)
    exact ⟨a • n, by rw [tmul_smul, ha, one_mul, val_compress, tmul_mul_self, smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, by rw [tmul_add, hm, hn, smul_add]⟩

/-- The unit of induction along a surjection onto a corner is surjective. -/
theorem includeRight_surjective (hφ : Function.Surjective φ) :
    Function.Surjective (includeRight he φ N) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, hn⟩ := exists_tmul_one_eq_smul hφ x
  refine ⟨n, Subtype.ext ?_⟩
  rw [coe_includeRight_apply, hn, he.smul_eq_self_of_mem_smul_top hx]

/-- The balanced biadditive map `(x, n) ↦ x • g n` attached to a `φ`-semilinear map `g`. -/
private def liftAux (g : N →ₛₗ[φ] ↥(e • (⊤ : Submodule ℤ Q))) :
    he.InductionBimodule φ →ₗ[ℤ] N →ₗ[ℤ] Q :=
  LinearMap.mk₂ ℤ (fun x n ↦ x.val • (g n : Q))
    (fun _ _ _ ↦ by rw [InductionBimodule.val_add, add_smul])
    (fun _ _ _ ↦ by
      rw [InductionBimodule.val_zsmul, smul_assoc])
    (fun _ _ _ ↦ by rw [map_add, Submodule.coe_add, smul_add])
    (fun _ _ _ ↦ by rw [map_zsmul, Submodule.coe_smul, smul_comm])

private theorem liftAux_apply (g : N →ₛₗ[φ] ↥(e • (⊤ : Submodule ℤ Q)))
    (x : he.InductionBimodule φ) (n : N) : liftAux g x n = x.val • (g n : Q) := (rfl)

private theorem liftAux_balanced (g : N →ₛₗ[φ] ↥(e • (⊤ : Submodule ℤ Q))) (a : A)
    (x : he.InductionBimodule φ) (n : N) : liftAux g (op a • x) n = liftAux g x (a • n) := by
  rw [liftAux_apply, liftAux_apply, InductionBimodule.val_op_smul, map_smulₛₗ, Corner.coe_smul,
    mul_smul]

/-- The `B`-linear map `Be ⊗_A N → Q`, `be ⊗ n ↦ be • g n`, induced by a `φ`-semilinear map
`g : N → eQ`. -/
def lift (g : N →ₛₗ[φ] ↥(e • (⊤ : Submodule ℤ Q))) : he.Induction φ N →ₗ[B] Q where
  toFun := TauCeti.BalancedTensorProduct.lift (liftAux g) (liftAux_balanced g)
  map_add' := map_add _
  map_smul' b x :=
    TauCeti.BalancedTensorProduct.lift_smul_left (k := ℤ) (A := A) (M := he.InductionBimodule φ)
      (N := N) B _ _ (fun b x n ↦ by
        rw [liftAux_apply, liftAux_apply, InductionBimodule.val_smul, mul_smul]) b x

@[simp]
theorem lift_tmul (g : N →ₛₗ[φ] ↥(e • (⊤ : Submodule ℤ Q))) (b : B) (n : N) :
    lift g (tmul he φ b n) = b • (g n : Q) := by
  refine (TauCeti.BalancedTensorProduct.lift_tmul (liftAux g) (liftAux_balanced g) _ n).trans ?_
  rw [liftAux_apply, InductionBimodule.val_mk, mul_smul,
    he.smul_eq_self_of_mem_smul_top (g n).property]

/-- Every `B`-linear map out of `Be ⊗_A N` sends `e ⊗ n` into the piece `e • Q`. -/
theorem apply_tmul_one_mem_smul_top (f : he.Induction φ N →ₗ[B] Q) (n : N) :
    f (tmul he φ 1 n) ∈ e • (⊤ : Submodule ℤ Q) :=
  he.mem_smul_top_iff_smul_eq_self.2 (by rw [← map_smul, smul_tmul, mul_one, tmul_self])

/-- **The universal property of induction.** `B`-linear maps `Be ⊗_A N → Q` correspond to
`φ`-semilinear maps `N → eQ`, by restriction along `n ↦ e ⊗ n`. -/
def liftEquiv : (N →ₛₗ[φ] ↥(e • (⊤ : Submodule ℤ Q))) ≃ (he.Induction φ N →ₗ[B] Q) where
  toFun := lift
  invFun f :=
    { toFun n := ⟨f (tmul he φ 1 n), apply_tmul_one_mem_smul_top f n⟩
      map_add' n n' := Subtype.ext ((congrArg f (tmul_add 1 n n')).trans (map_add f _ _))
      map_smul' a n := Subtype.ext ((congrArg f (one_tmul_smul a n)).trans (map_smul f _ _)) }
  left_inv g := LinearMap.ext fun n ↦ Subtype.ext (by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, lift_tmul, one_smul])
  right_inv f := hom_ext fun n ↦ by
    simp only [lift_tmul, LinearMap.coe_mk, AddHom.coe_mk, one_smul]

@[simp]
theorem liftEquiv_apply (g : N →ₛₗ[φ] ↥(e • (⊤ : Submodule ℤ Q))) : liftEquiv g = lift g := (rfl)

@[simp]
theorem coe_liftEquiv_symm_apply (f : he.Induction φ N →ₗ[B] Q) (n : N) :
    (liftEquiv.symm f n : Q) = f (tmul he φ 1 n) := (rfl)

/-- When `φ` is bijective, the unit `n ↦ e ⊗ n` into the corner of `Be ⊗_A N` is injective. -/
theorem includeRight_injective (hφ : Function.Bijective φ) :
    Function.Injective (includeRight he φ N) := by
  -- Map `Be ⊗_A N` to the module coinduced from `N`, whose corner is also `N`.
  let ψ : A ≃+* he.Corner := RingEquiv.ofBijective φ hφ
  let _ : Module he.Corner N := Module.compHom N (ψ.symm : he.Corner →+* A)
  -- The corner ring acts on `N` through `ψ.symm`, by definition of `Module.compHom`.
  have hsmul (c : he.Corner) (n : N) : c • n = ψ.symm c • n := rfl
  have hφsmul (a : A) (n : N) : φ a • n = a • n := by
    rw [hsmul, ← RingEquiv.ofBijective_apply φ hφ, ψ.symm_apply_apply]
  let g : N →ₛₗ[φ] ↥(e • (⊤ : Submodule ℤ (↥(e • (⊤ : Submodule ℤ B)) →ₗ[he.Corner] N))) :=
    { toFun n := (he.smulTopCoindEquiv N).symm n
      map_add' m n := _root_.map_add _ m n
      map_smul' a n := by rw [← map_smul, hφsmul] }
  -- The underlying function of `g` is the inverse of evaluation at `e`.
  have hg (n : N) : g n = (he.smulTopCoindEquiv N).symm n := rfl
  intro m n h
  have h' : lift g (tmul he φ 1 m) = lift g (tmul he φ 1 n) := by
    rw [← coe_includeRight_apply, h, coe_includeRight_apply]
  rw [lift_tmul, lift_tmul, one_smul, one_smul, hg, hg] at h'
  exact (he.smulTopCoindEquiv N).symm.injective (Subtype.ext h')

/-- **The corner of `Be ⊗_A N` is `N`**, through `n ↦ e ⊗ n`, when `φ` is bijective. -/
theorem includeRight_bijective (hφ : Function.Bijective φ) :
    Function.Bijective (includeRight he φ N) :=
  ⟨includeRight_injective hφ, includeRight_surjective hφ.2⟩

section Map

variable {N' N'' : Type*} [AddCommGroup N'] [Module A N'] [AddCommGroup N''] [Module A N'']

variable (he φ) in
/-- The `B`-linear map `Be ⊗_A N → Be ⊗_A N'`, `be ⊗ n ↦ be ⊗ g n`, induced by an `A`-linear
map. -/
def map (g : N →ₗ[A] N') : he.Induction φ N →ₗ[B] he.Induction φ N' :=
  lift ((includeRight he φ N').comp g)

@[simp]
theorem map_tmul (g : N →ₗ[A] N') (b : B) (n : N) :
    map he φ g (tmul he φ b n) = tmul he φ b (g n) := by
  simp [map, smul_tmul]

/-- The map induced by `g` is the map `Be ⊗_A g` of balanced tensor products. -/
theorem coe_map (g : N →ₗ[A] N') :
    ⇑(map he φ g) = TauCeti.BalancedTensorProduct.lTensor ℤ (he.InductionBimodule φ) g := by
  funext x
  induction x using induction_on with
  | tmul b n => rw [map_tmul, tmul_def, tmul_def, TauCeti.BalancedTensorProduct.lTensor_tmul]
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy]

@[simp]
theorem map_id : map he φ (LinearMap.id : N →ₗ[A] N) = LinearMap.id :=
  hom_ext fun n ↦ by simp

theorem map_comp (g : N →ₗ[A] N') (g' : N' →ₗ[A] N'') :
    map he φ (g'.comp g) = (map he φ g').comp (map he φ g) :=
  hom_ext fun n ↦ by simp

theorem map_add (g g' : N →ₗ[A] N') : map he φ (g + g') = map he φ g + map he φ g' :=
  hom_ext fun n ↦ by simp [tmul_add]

variable (he φ) in
/-- Induction of a linear equivalence. -/
noncomputable def mapEquiv (g : N ≃ₗ[A] N') : he.Induction φ N ≃ₗ[B] he.Induction φ N' :=
  LinearEquiv.ofLinearMap (map he φ g.toLinearMap) (map he φ g.symm.toLinearMap)
    (by rw [← map_comp, LinearEquiv.comp_symm, map_id])
    (by rw [← map_comp, LinearEquiv.symm_comp, map_id])

@[simp]
theorem mapEquiv_toLinearMap (g : N ≃ₗ[A] N') :
    (mapEquiv he φ g).toLinearMap = map he φ g.toLinearMap := (rfl)

@[simp]
theorem coe_mapEquiv (g : N ≃ₗ[A] N') :
    ⇑(mapEquiv he φ g) = map he φ g.toLinearMap := (rfl)

@[simp]
theorem mapEquiv_refl :
    mapEquiv he φ (LinearEquiv.refl A N) =
      LinearEquiv.refl B (he.Induction φ N) := by
  apply LinearEquiv.toLinearMap_injective
  rw [mapEquiv_toLinearMap, LinearEquiv.refl_toLinearMap, map_id,
    LinearEquiv.refl_toLinearMap]

@[simp]
theorem mapEquiv_trans (g : N ≃ₗ[A] N') (g' : N' ≃ₗ[A] N'') :
    mapEquiv he φ (g.trans g') = (mapEquiv he φ g).trans (mapEquiv he φ g') := by
  apply LinearEquiv.toLinearMap_injective
  simp only [mapEquiv_toLinearMap, LinearEquiv.coe_trans, map_comp]

@[simp]
theorem mapEquiv_tmul (g : N ≃ₗ[A] N') (b : B) (n : N) :
    mapEquiv he φ g (tmul he φ b n) = tmul he φ b (g n) :=
  map_tmul g.toLinearMap b n

@[simp]
theorem mapEquiv_symm (g : N ≃ₗ[A] N') :
    (mapEquiv he φ g).symm = mapEquiv he φ g.symm := by
  rfl

end Map

section MapCorner

variable {f : B} {hf : IsIdempotentElem f} {ψ : A →+* hf.Corner}

variable (he φ hf ψ) in
/-- The `B`-linear map `Be ⊗_A N → Bf ⊗_A N`, `be ⊗ n ↦ bez ⊗ n`, given by right multiplication
by an element `z` intertwining `φ` and `ψ`. -/
def mapCorner (z : B) (hz : ∀ a, (φ a).val * z = z * (ψ a).val) :
    he.Induction φ N →ₗ[B] hf.Induction ψ N :=
  lift
    { toFun n := ⟨tmul hf ψ z n, he.mem_smul_top_iff_smul_eq_self.2 (by
        -- `ez = zf` by the intertwining identity at `1`, and `f` is absorbed in `Bf`.
        have h1 : e * z = z * f := by simpa using hz 1
        rw [smul_tmul, h1, tmul_mul_self])⟩
      map_add' n n' := Subtype.ext (tmul_add z n n')
      map_smul' a n := Subtype.ext (by
        simp only [IsIdempotentElem.Corner.coe_smul, tmul_smul, smul_tmul, hz a]) }

/-- The map attached to an intertwiner `z` sends `be ⊗ n` to `bzf ⊗ n` (equivalently
`bez ⊗ n`); here `tmul hf ψ (b * z) n` denotes `bzf ⊗ n`. -/
@[simp]
theorem mapCorner_tmul (z : B) (hz : ∀ a, (φ a).val * z = z * (ψ a).val) (b : B) (n : N) :
    mapCorner he φ hf ψ z hz (tmul he φ b n) = tmul hf ψ (b * z) n := by
  simp [mapCorner, smul_tmul]

variable {N' : Type*} [AddCommGroup N'] [Module A N']

/-- Right multiplication by an intertwiner commutes with the induced map of modules. -/
@[simp]
theorem mapCorner_comp_map (z : B) (hz : ∀ a, (φ a).val * z = z * (ψ a).val)
    (u : N →ₗ[A] N') :
    mapCorner he φ hf ψ z hz ∘ₗ map he φ u =
      map hf ψ u ∘ₗ mapCorner he φ hf ψ z hz :=
  hom_ext fun n ↦ by simp

/-- Right multiplication by an intertwiner commutes with the induced map on each element. -/
@[simp]
theorem mapCorner_map (z : B) (hz : ∀ a, (φ a).val * z = z * (ψ a).val)
    (u : N →ₗ[A] N') (x : he.Induction φ N) :
    mapCorner he φ hf ψ z hz (map he φ u x) =
      map hf ψ u (mapCorner he φ hf ψ z hz x) :=
  LinearMap.congr_fun (mapCorner_comp_map z hz u) x

end MapCorner

/-! ### Induction as a functor, and Frobenius reciprocity -/

variable (he φ)

/-- **Induction** `N ↦ Be ⊗_A N` along a ring homomorphism `φ : A →+* eBe` into a corner ring, as
a functor `ModuleCat A ⥤ ModuleCat B`. -/
-- Exposed so that elements of `(functor he φ).obj N` can be written as tensors in `Be ⊗_A N`.
@[expose]
noncomputable def functor : ModuleCat.{v} A ⥤ ModuleCat.{max u₂ v} B where
  obj N := ModuleCat.of B (he.Induction φ N)
  map g := ModuleCat.ofHom (map he φ g.hom)
  map_id _ := ModuleCat.hom_ext map_id
  map_comp g g' := ModuleCat.hom_ext (map_comp g.hom g'.hom)

variable {he φ} in
/-- Induction depends only on the idempotent and the underlying values of its scalar action. -/
theorem functor_congr {f : B} {hf : IsIdempotentElem f} {ψ : A →+* hf.Corner}
    (hφ : ∀ x, (φ x).val = (ψ x).val) :
    functor.{u₁, u₂, v} he φ = functor hf ψ := by
  have h : e = f := by simpa using hφ 1
  subst f
  have hψ : φ = ψ := by
    ext x
    exact Subtype.ext (hφ x)
  subst ψ
  rfl

@[simp]
theorem functor_obj (N : ModuleCat.{v} A) :
    (functor he φ).obj N = ModuleCat.of B (he.Induction φ N) := (rfl)

/-- Not `@[simp]`, so that it cannot preempt `IsIdempotentElem.Induction.functor_map_tmul` on
pure tensors. -/
theorem functor_map_hom {N N' : ModuleCat.{v} A} (g : N ⟶ N') :
    ((functor he φ).map g).hom = map he φ g.hom := (rfl)

/-- Induction sends a module homomorphism `g` to `b ⊗ n ↦ b ⊗ g n`. -/
@[simp]
theorem functor_map_tmul {N N' : ModuleCat.{v} A} (g : N ⟶ N') (b : B) (n : N) :
    (functor he φ).map g (tmul he φ b n) = tmul he φ b (g n) :=
  map_tmul g.hom b n

instance : (functor.{u₁, u₂, v} he φ).Additive where
  map_add {_ _ g g'} := ModuleCat.hom_ext (map_add g.hom g'.hom)

/-- Morphisms out of an induced module are morphisms into a restriction: the categorical form of
`IsIdempotentElem.Induction.liftEquiv`. -/
private noncomputable def adjunctionHomEquiv (N : ModuleCat.{max u₂ v} A)
    (M : ModuleCat.{max u₂ v} B) :
    (ModuleCat.of B (he.Induction φ N) ⟶ M) ≃
      (N ⟶ (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M)) :=
  (ModuleCat.homEquiv.trans liftEquiv.symm).trans
    (ModuleCat.semilinearMapAddEquiv φ N (he.cornerFunctor.obj M)).toEquiv

private theorem coe_adjunctionHomEquiv_apply {N : ModuleCat.{max u₂ v} A}
    {M : ModuleCat.{max u₂ v} B} (f : ModuleCat.of B (he.Induction φ N) ⟶ M) (n : N) :
    (e • (⊤ : Submodule ℤ M)).subtype (adjunctionHomEquiv.{u₁, u₂, v} he φ N M f n) =
      f (tmul he φ 1 n) := (rfl)

private theorem adjunctionHomEquiv_symm_apply_tmul {N : ModuleCat.{max u₂ v} A}
    {M : ModuleCat.{max u₂ v} B}
    (g : N ⟶ (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M)) (b : B) (n : N) :
    (adjunctionHomEquiv.{u₁, u₂, v} he φ N M).symm g (tmul he φ b n) =
      b • (e • (⊤ : Submodule ℤ M)).subtype (g n) :=
  lift_tmul _ b n

/-- **Frobenius reciprocity**: induction `N ↦ Be ⊗_A N` along `φ : A →+* eBe` is left adjoint to
restriction `M ↦ eM`, the piece `eM` being an `A`-module through `φ`. -/
noncomputable def adjunction :
    functor.{u₁, u₂, max u₂ v} he φ ⊣
      he.cornerFunctor.{max u₂ v} ⋙ ModuleCat.restrictScalars.{max u₂ v} φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := adjunctionHomEquiv.{u₁, u₂, v} he φ
      homEquiv_naturality_left_symm g h := ModuleCat.hom_ext (hom_ext fun n ↦
        (adjunctionHomEquiv_symm_apply_tmul he φ (g ≫ h) 1 n).trans
          ((adjunctionHomEquiv_symm_apply_tmul he φ h 1 (g n)).symm.trans
            (congrArg _ (map_tmul g.hom 1 n).symm)))
      homEquiv_naturality_right g h := by
        ext n
        exact Subtype.ext ((coe_adjunctionHomEquiv_apply he φ (g ≫ h) n).trans
          ((congrArg h (coe_adjunctionHomEquiv_apply he φ g n).symm).trans
            (he.coe_cornerFunctor_map_hom_apply h _).symm)) }

/-- Induction along a map into a corner ring is a left adjoint, so it preserves all colimits; in
particular it is right exact. -/
instance : (functor.{u₁, u₂, max u₂ v} he φ).IsLeftAdjoint :=
  (adjunction.{u₁, u₂, v} he φ).isLeftAdjoint

/-- Frobenius reciprocity sends `f : Be ⊗_A N → M` to `n ↦ f(e ⊗ n)`. Not `@[simp]`: the type of
its left-hand side mentions the composite restriction functor, which `simp` unfolds. -/
theorem coe_adjunction_homEquiv_apply {N : ModuleCat.{max u₂ v} A} {M : ModuleCat.{max u₂ v} B}
    (f : (functor he φ).obj N ⟶ M) (n : N) :
    ((adjunction.{u₁, u₂, v} he φ).homEquiv N M f n).val =
      f (tmul he φ 1 n) := by
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact coe_adjunctionHomEquiv_apply he φ f n

/-- The inverse of Frobenius reciprocity sends `g : N → eM` to `be ⊗ n ↦ be • g n`. Not
`@[simp]`, for the same reason. -/
theorem adjunction_homEquiv_symm_apply_tmul {N : ModuleCat.{max u₂ v} A}
    {M : ModuleCat.{max u₂ v} B}
    (g : N ⟶ (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M)) (b : B) (n : N) :
    ((adjunction.{u₁, u₂, v} he φ).homEquiv N M).symm g (tmul he φ b n) = b • (g n).val := by
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact adjunctionHomEquiv_symm_apply_tmul he φ g b n

section BaseModule

variable (k : Type*) [CommSemiring k] [Algebra k B]

/-- The `k`-module structure of the induced module `Be ⊗_A N`, through the left action of `B`.
It is not an instance: for `k = ℤ` it would compete with the additive group structure. -/
abbrev baseModule (N : Type*) [AddCommGroup N] [Module A N] : Module k (he.Induction φ N) :=
  Module.compHom _ (algebraMap k B)

attribute [local instance] baseModule in
/-- `k` acts on `Be ⊗_A N` through `B`. -/
theorem baseModule_isScalarTower (N : Type*) [AddCommGroup N] [Module A N] :
    IsScalarTower k B (he.Induction φ N) :=
  IsScalarTower.of_compHom k B _

end BaseModule

/-! ### Induction of principal idempotent ideals -/

section SpanSingleton

variable {he φ} {f : A} (hf : IsIdempotentElem f)
include hf

/-- The `φ`-semilinear map `Af → e • B φ(f)`, `x ↦ φ(x)`, read in `B`. -/
private def spanSingletonToSmulTop : (Ideal.span {f} : Ideal A) →ₛₗ[φ]
    ↥(e • (⊤ : Submodule ℤ (Ideal.span {(φ f).val} : Ideal B))) where
  toFun x := ⟨⟨(φ x.val).val, (TauCeti.mem_span_singleton_iff_mul_eq_self
      (Corner.isIdempotentElem_val (hf.map φ))).2 <| by
        rw [← Corner.val_mul, ← map_mul, (TauCeti.mem_span_singleton_iff_mul_eq_self hf).1
          x.property]⟩,
    he.mem_smul_top_iff_smul_eq_self.2 (Subtype.ext (mul_corner_val he _))⟩
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

private theorem coe_coe_spanSingletonToSmulTop (x : (Ideal.span {f} : Ideal A)) :
    ((spanSingletonToSmulTop (φ := φ) hf x : (Ideal.span {(φ f).val} : Ideal B)) : B) =
      (φ x.val).val := (rfl)

variable (he φ) in
/-- **Induction of a principal idempotent ideal.** Along a ring homomorphism `φ : A →+* eBe` into
a corner ring, the module `Be ⊗_A Af` induced from the left ideal `Af` of an idempotent `f` is the
left ideal `B φ(f)`, by `be ⊗ x ↦ be φ(x)`. For `φ` the identity of `eBe` and `f = e` it is
`Be ⊗_{eBe} eBe ≅ Be`. Along concatenation of quiver Hecke algebras it identifies induction
products of idempotent projectives, such as `P(𝐢) ∘ P(𝐣) ≅ P(𝐢𝐣)`. -/
noncomputable def spanSingletonEquiv :
    he.Induction φ (Ideal.span {f} : Ideal A) ≃ₗ[B] (Ideal.span {(φ f).val} : Ideal B) :=
  LinearEquiv.ofLinearMap (lift (spanSingletonToSmulTop hf))
    ((LinearMap.toSpanSingleton B _ (tmul he φ 1 (TauCeti.spanSingletonGenerator f))).comp
      (Ideal.span {(φ f).val} : Ideal B).subtype)
    (LinearMap.ext fun y ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Submodule.subtype_apply,
        LinearMap.id_apply, map_smul, lift_tmul, one_smul, Submodule.coe_smul, smul_eq_mul,
        coe_coe_spanSingletonToSmulTop, TauCeti.coe_spanSingletonGenerator]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self
        (Corner.isIdempotentElem_val (hf.map φ))).1 y.property)
    (hom_ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, lift_tmul, one_smul,
        LinearMap.toSpanSingleton_apply, Submodule.subtype_apply, coe_coe_spanSingletonToSmulTop,
        smul_tmul, mul_one]
      conv_rhs => rw [← TauCeti.smul_spanSingletonGenerator hf x]
      rw [tmul_smul, one_mul])

@[simp]
theorem coe_spanSingletonEquiv_tmul (b : B) (x : (Ideal.span {f} : Ideal A)) :
    (spanSingletonEquiv he φ hf (tmul he φ b x) : B) = b * (φ x.val).val := by
  rw [spanSingletonEquiv, LinearEquiv.coe_ofLinearMap, lift_tmul, Submodule.coe_smul,
    smul_eq_mul, coe_coe_spanSingletonToSmulTop]

@[simp]
theorem spanSingletonEquiv_symm_apply (y : (Ideal.span {(φ f).val} : Ideal B)) :
    (spanSingletonEquiv he φ hf).symm y = tmul he φ y.val (TauCeti.spanSingletonGenerator f) := by
  rw [spanSingletonEquiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.toSpanSingleton_apply, smul_tmul,
    mul_one]

variable (he φ) {g : B} (hg : (φ f).val = g)

/-- Induction of the principal ideal `Af`, with the image of `f` identified with `g`:
`Be ⊗_A Af ≅ Bg`. -/
noncomputable def spanSingletonEquivOfEq :
    he.Induction φ (Ideal.span {f} : Ideal A) ≃ₗ[B] (Ideal.span {g} : Ideal B) :=
  (spanSingletonEquiv he φ hf).trans
    (LinearEquiv.ofEq _ _ (by rw [← hg]))

/-- Induction of `Af` with image generator `g` sends `be ⊗ x` to `be φ(x)`. -/
@[simp]
theorem coe_spanSingletonEquivOfEq_tmul (b : B) (x : (Ideal.span {f} : Ideal A)) :
    (spanSingletonEquivOfEq he φ hf hg (tmul he φ b x) : B) = b * (φ x.val).val := by
  rw [spanSingletonEquivOfEq, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    coe_spanSingletonEquiv_tmul]

/-- The inverse of induction of `Af` with image generator `g` sends `y ∈ Bg` to `y ⊗ f`. -/
@[simp]
theorem spanSingletonEquivOfEq_symm_apply (y : (Ideal.span {g} : Ideal B)) :
    (spanSingletonEquivOfEq he φ hf hg).symm y =
      tmul he φ y.val (TauCeti.spanSingletonGenerator f) := by
  rw [spanSingletonEquivOfEq, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    spanSingletonEquiv_symm_apply, LinearEquiv.coe_ofEq_apply]

end SpanSingleton

section FiniteProjective

variable {he φ} {N : Type v} [AddCommGroup N] [Module A N]

/-- Induction preserves finite generation: `Be ⊗_A N` is generated over `B` by the tensors
`e ⊗ n` for `n` running over generators of `N`. -/
instance finite [Module.Finite A N] : Module.Finite B (he.Induction φ N) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := N)
  refine ⟨⟨S.image (tmul he φ 1), Submodule.eq_top_iff'.2 fun x ↦ ?_⟩⟩
  induction x using induction_on with
  | tmul b n =>
    rw [tmul_eq_smul_one_tmul]
    refine Submodule.smul_mem _ b ?_
    have hn : n ∈ Submodule.span A (S : Set N) := hS ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [tmul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [one_tmul_smul]; exact Submodule.smul_mem _ _ hx
  | add x y hx hy => exact add_mem hx hy

/-- Induction preserves projectivity: lift the unit map through the surjection on corners,
then extend the lift by the universal property of induction. -/
instance projective [Module.Projective A N] : Module.Projective B (he.Induction φ N) := by
  apply Module.Projective.of_lifting_property''
  intro f hf
  let F : ↥(e • (⊤ : Submodule ℤ (he.Induction φ N →₀ B))) →ₗ[he.Corner]
      ↥(e • (⊤ : Submodule ℤ (he.Induction φ N))) :=
    (he.cornerFunctor.map (ModuleCat.ofHom f)).hom
  have hF_apply (x) : (F x).val = f x.val :=
    he.coe_cornerFunctor_map_hom_apply (ModuleCat.ofHom f) x
  have : CategoryTheory.Epi (ModuleCat.ofHom f) :=
    (ModuleCat.epi_iff_surjective _).2 hf
  have hF : Function.Surjective F :=
    (ModuleCat.epi_iff_surjective _).1
      (CategoryTheory.Functor.map_epi he.cornerFunctor (ModuleCat.ofHom f))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property_semilinear F hF (includeRight he φ N)
  refine ⟨lift g, hom_ext fun n ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearMap.id_apply, lift_tmul, one_smul]
  simpa only [LinearMap.comp_apply, hF_apply, coe_includeRight_apply] using
    congrArg Subtype.val (LinearMap.congr_fun hg n)

end FiniteProjective

end Induction

end IsIdempotentElem
