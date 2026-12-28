/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import TauCeti.RingTheory.HochschildHomology.Functoriality
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Commutative
import TauCeti.RingTheory.Etale.Weakly.Basic
import TauCeti.RingTheory.HochschildHomology.Bar.Tensor
import TauCeti.RingTheory.HochschildHomology.LongExactSequence

/-!
# Hochschild homology of a weakly étale extension with symmetric coefficients

Let `A → B` be a homomorphism of commutative algebras over a commutative ring `k`, and let `N` be a
`B`-bimodule, regarded as an `A`-bimodule through `A → B`. Applying `A → B` to the entries of a
chain and fixing its coefficient gives a map `HHₙ(A, N) → HHₙ(B, N)`. This file proves that it is
bijective when `A → B` is weakly étale and `N` is a symmetric bimodule
(`TauCeti.hochschildHomologyMap_bijective_of_weaklyEtale`). No flatness over `k` is assumed.

Symmetry of `N` is needed: for `A = k` and `B = N = k × k`, with left action by multiplication and
right action through the swap of the factors, `HH₀(k, N) = N` but `HH₀(B, N) = 0`.

## The proof

The proof is by dimension shifting in the coefficients. Write `E = B ⊗[k] B`, with multiplication
`μ : E → B`. A `B`-bimodule over `k` is an `E`-module `N`, and `E` acts on `HHₙ(A, N)` and
`HHₙ(B, N)` through `N`. By induction on `n`, for *every* `E`-module `N`, each element of the kernel
and of the cokernel of `HHₙ(A, N) → HHₙ(B, N)` is killed by some `s ∈ E` with `μ s = 1`.

* For `n = 0` the map is `N / [A, N] → N / [B, N]`, and the claim follows from the purity of the
  kernel of `B ⊗[A] B → B`, in the form
  `Algebra.TensorProduct.exists_lmul'_eq_one_and_mul_mem_span`.
* For the inductive step, write `N` as the quotient of `E ⊗[k] N` by the kernel `K` of the action
  `E ⊗[k] N → N`. This map has the `k`-linear section `x ↦ 1 ⊗ x`, so there are long exact sequences
  in `HH(A, -)` and `HH(B, -)`. The groups `HHₙ₊₁(A, E ⊗[k] N)` and `HHₙ₊₁(B, E ⊗[k] N)` vanish,
  because `E` is flat over the enveloping algebras of `A` and of `B`, and the bar complex is
  contractible over `k`. Hence the claim for `N` in degree `n + 1` follows from the claim in degree
  `n` for `E ⊗[k] N` and for `K`.

If `N` is symmetric, every `s` with `μ s = 1` acts as the identity on `N`, so the kernel and the
cokernel vanish.

If `B ⊗[k] B → B` is flat, the same exact sequences in `HH(B, -)` reduce the vanishing of
`HHₙ₊₁(B, N)` to the case `n = 0`, where purity shows that `HH₀(B, K) → HH₀(B, E ⊗[k] N)` is injective.

## Main results

* `TauCeti.hochschildHomologyMap_bijective_of_weaklyEtale`: the comparison `HHₙ(A, N) → HHₙ(B, N)`
  is bijective for symmetric `N`.
* `TauCeti.isZero_hochschildHomology_succ_of_flat_lmul'`: `HHₙ₊₁(B, N)` vanishes for every
  bimodule `N` if `B ⊗[k] B → B` is flat.

## References

* C. A. Weibel and S. C. Geller, *Étale descent for Hochschild and cyclic homology*, §2,
  for the comparison map and the theorem it leads to.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-! ### Bimodules as modules over `B ⊗[k] B` -/

section Twist

/-- A module `N` over `B ⊗[k] B`, regarded as an `A`-bimodule through `φ : A → B`: the left action
of `a` is that of `φ a ⊗ 1` and the right action is that of `1 ⊗ φ a`. -/
private def Twist (_φ : A →ₐ[k] B) (N : Type u) : Type u := N

variable (φ : A →ₐ[k] B) (N : Type u) [AddCommGroup N] [Module (B ⊗[k] B) N] [Module k N]
  [IsScalarTower k (B ⊗[k] B) N]

private instance : AddCommGroup (Twist φ N) := inferInstanceAs (AddCommGroup N)
private instance : Module k (Twist φ N) := inferInstanceAs (Module k N)
private instance : Module (B ⊗[k] B) (Twist φ N) := inferInstanceAs (Module (B ⊗[k] B) N)
private instance : IsScalarTower k (B ⊗[k] B) (Twist φ N) :=
  inferInstanceAs (IsScalarTower k (B ⊗[k] B) N)
private instance : Module A (Twist φ N) :=
  Module.compHom N
    ((Algebra.TensorProduct.includeLeft (S := k)).comp φ : A →ₐ[k] B ⊗[k] B).toRingHom
private instance : Module Aᵐᵒᵖ (Twist φ N) :=
  Module.compHom N (((Algebra.TensorProduct.includeRight).comp φ).comp
    (AlgEquiv.toOpposite k A).symm.toAlgHom : Aᵐᵒᵖ →ₐ[k] B ⊗[k] B).toRingHom

omit [Module k N] [IsScalarTower k (B ⊗[k] B) N] in
variable {φ N} in
private theorem twist_smul (a : A) (n : Twist φ N) : a • n = (φ a ⊗ₜ[k] (1 : B)) • n := rfl

omit [Module k N] [IsScalarTower k (B ⊗[k] B) N] in
variable {φ N} in
private theorem twist_op_smul (a : A) (n : Twist φ N) : op a • n = ((1 : B) ⊗ₜ[k] φ a) • n := rfl

private instance : IsScalarTower k A (Twist φ N) := .of_algebraMap_smul fun r n ↦ by
  rw [twist_smul, AlgHom.commutes, ← Algebra.TensorProduct.algebraMap_apply, algebraMap_smul]
private instance : IsScalarTower k Aᵐᵒᵖ (Twist φ N) := .of_algebraMap_smul fun r n ↦ by
  rw [MulOpposite.algebraMap_apply, twist_op_smul, AlgHom.commutes,
    ← Algebra.TensorProduct.algebraMap_apply', algebraMap_smul]
private instance : SMulCommClass A Aᵐᵒᵖ (Twist φ N) := ⟨fun a b n ↦
  smul_comm (φ a ⊗ₜ[k] (1 : B)) ((1 : B) ⊗ₜ[k] φ b.unop) (show N from n)⟩

variable {N} {N' N'' : Type u} [AddCommGroup N'] [Module (B ⊗[k] B) N'] [Module k N']
  [IsScalarTower k (B ⊗[k] B) N'] [AddCommGroup N''] [Module (B ⊗[k] B) N''] [Module k N'']
  [IsScalarTower k (B ⊗[k] B) N'']

/-- A `B ⊗[k] B`-linear map, as a homomorphism of `A`-bimodules. -/
private def twistMap (f : N →ₗ[B ⊗[k] B] N') : Twist φ N →ₗ[k] Twist φ N' := f.restrictScalars k

private theorem twistMap_smul (f : N →ₗ[B ⊗[k] B] N') (a : A) (n : Twist φ N) :
    twistMap φ f (a • n) = a • twistMap φ f n := f.map_smul _ _
private theorem twistMap_op_smul (f : N →ₗ[B ⊗[k] B] N') (a : A) (n : Twist φ N) :
    twistMap φ f (op a • n) = op a • twistMap φ f n := f.map_smul _ _

/-- The map `HHₙ(A, N) → HHₙ(A, N')` induced by a `B ⊗[k] B`-linear map `N → N'`. -/
private noncomputable def coeffMap (f : N →ₗ[B ⊗[k] B] N') (n : ℕ) :
    hochschildHomology k A (Twist φ N) n →ₗ[k] hochschildHomology k A (Twist φ N') n :=
  hochschildHomologyMap (AlgHom.id k A) (twistMap φ f) (twistMap_smul φ f) (twistMap_op_smul φ f) n

variable (N) in
/-- The identity of `N`, from the bimodule over `A` to the bimodule over `B`. -/
private def twistId : Twist φ N →ₗ[k] Twist (AlgHom.id k B) N := (LinearMap.id : N →ₗ[k] N)

variable (N) in
/-- The comparison `HHₙ(A, N) → HHₙ(B, N)`. -/
private noncomputable def algMap (n : ℕ) :
    hochschildHomology k A (Twist φ N) n →ₗ[k]
      hochschildHomology k B (Twist (AlgHom.id k B) N) n :=
  hochschildHomologyMap φ (twistId φ N) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) n

private theorem coeffMap_comp (g : N' →ₗ[B ⊗[k] B] N'') (f : N →ₗ[B ⊗[k] B] N') (n : ℕ)
    (x : hochschildHomology k A (Twist φ N) n) :
    coeffMap φ g n (coeffMap φ f n x) = coeffMap φ (g ∘ₗ f) n x :=
  (LinearMap.congr_fun (hochschildHomologyMap_comp (AlgHom.id k A) (AlgHom.id k A) (twistMap φ g)
    (twistMap φ f) (twistMap_smul φ g) (twistMap_op_smul φ g) (twistMap_smul φ f)
    (twistMap_op_smul φ f) (twistMap_smul φ (g ∘ₗ f)) (twistMap_op_smul φ (g ∘ₗ f)) n) x).symm

private theorem algMap_coeffMap (f : N →ₗ[B ⊗[k] B] N') (n : ℕ)
    (x : hochschildHomology k A (Twist φ N) n) :
    algMap φ N' n (coeffMap φ f n x) = coeffMap (AlgHom.id k B) f n (algMap φ N n x) := by
  refine (LinearMap.congr_fun (hochschildHomologyMap_comp φ (AlgHom.id k A) (twistId φ N')
    (twistMap φ f) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (twistMap_smul φ f) (twistMap_op_smul φ f)
    (twistMap_smul φ f) (twistMap_op_smul φ f) n) x).symm.trans ?_
  exact LinearMap.congr_fun (hochschildHomologyMap_comp (AlgHom.id k B) φ
    (twistMap (AlgHom.id k B) f) (twistId φ N) (twistMap_smul _ f) (twistMap_op_smul _ f)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (twistMap_smul φ f) (twistMap_op_smul φ f) n) x

variable (N) in
/-- The action of `s : B ⊗[k] B` on Hochschild homology through the coefficients. -/
private noncomputable abbrev act (s : B ⊗[k] B) (n : ℕ) :
    hochschildHomology k A (Twist φ N) n →ₗ[k] hochschildHomology k A (Twist φ N) n :=
  coeffMap φ (LinearMap.lsmul (B ⊗[k] B) N s) n

private theorem act_one (n : ℕ) (x : hochschildHomology k A (Twist φ N) n) :
    act φ N 1 n x = x := by
  have h : twistMap φ (LinearMap.lsmul (B ⊗[k] B) N 1) = LinearMap.id :=
    LinearMap.ext fun y ↦ one_smul (B ⊗[k] B) y
  unfold act coeffMap
  simp only [h]
  rw [hochschildHomologyMap_id, LinearMap.id_apply]

private theorem act_mul (s t : B ⊗[k] B) (n : ℕ) (x : hochschildHomology k A (Twist φ N) n) :
    act φ N (s * t) n x = act φ N s n (act φ N t n x) := by
  rw [act, act, act, coeffMap_comp]
  congr 2
  exact LinearMap.ext fun y ↦ mul_smul s t y

private theorem coeffMap_act (f : N →ₗ[B ⊗[k] B] N') (s : B ⊗[k] B) (n : ℕ)
    (x : hochschildHomology k A (Twist φ N) n) :
    coeffMap φ f n (act φ N s n x) = act φ N' s n (coeffMap φ f n x) := by
  rw [act, act, coeffMap_comp, coeffMap_comp]
  congr 2
  ext y
  simp

/-! ### Vanishing for extended coefficients

For a flat homomorphism `A → B` and a `k`-module `V`, the homology `HHₙ₊₁(A, E ⊗[k] V)` with
`E = B ⊗[k] B` vanishes: over the enveloping algebra `Aᵉ` the Hochschild complex is the tensor
product of `E ⊗[k] V` with the bar complex `B•(A)`, that is, of the flat module `E` with the complex
`B•(A) ⊗[k] V`, and the bar complex is contractible over `k`. -/

section Extended

private theorem isZero_hochschildHomology_of_exact {M : Type u} [AddCommGroup M] [Module k M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] {n : ℕ}
    (h : Function.Exact (hochschildBoundary k A M (n + 1)) (hochschildBoundary k A M n)) :
    Limits.IsZero (hochschildHomology k A M (n + 1)) := by
  refine (((hochschildChainComplex k A M).exactAt_iff_range_eq_ker (i := n + 2) (j := n + 1)
    (k := n) (by simp) (by simp)).2 ?_).isZero_homology
  rw [hochschildChainComplex_d, hochschildChainComplex_d]
  exact (LinearMap.exact_iff.1 h).symm

-- The right action `m (a ⊗ op b) = b m a` of the enveloping algebra on a bimodule.
attribute [local instance 10] envelopingRightModule
attribute [local instance] isScalarTower_envelopingRightModule

variable {P V M X X' X'' : Type u} [AddCommGroup P] [Module (A ⊗[k] Aᵐᵒᵖ) P] [Module k P]
  [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) P] [AddCommGroup V] [Module k V]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M]
  [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [Module (A ⊗[k] Aᵐᵒᵖ) M]
  [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) M]
  [AddCommGroup X] [Module (A ⊗[k] Aᵐᵒᵖ) X] [Module k X] [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) X]
  [AddCommGroup X'] [Module (A ⊗[k] Aᵐᵒᵖ) X'] [Module k X'] [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) X']
  [AddCommGroup X''] [Module (A ⊗[k] Aᵐᵒᵖ) X''] [Module k X''] [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) X'']

variable (X) in
/-- The equivalence `P ⊗ (X ⊗[k] V) ≃ M ⊗ X` over the enveloping algebra, if `M` is `P ⊗[k] V`. -/
private noncomputable def extendEquiv [IsCentralScalar (A ⊗[k] Aᵐᵒᵖ) M]
    (e : P ⊗[k] V ≃ₗ[A ⊗[k] Aᵐᵒᵖ] M) :
    P ⊗[A ⊗[k] Aᵐᵒᵖ] (X ⊗[k] V) ≃ₗ[k] BalancedTensorProduct k (A ⊗[k] Aᵐᵒᵖ) M X :=
  (((TensorProduct.AlgebraTensorModule.assoc k _ _ P X V).symm.trans
    (TensorProduct.AlgebraTensorModule.rightComm k _ _ P X V)).trans
      (TensorProduct.congr e (.refl _ X))).restrictScalars k |>.trans
    (BalancedTensorProduct.tensorProductEquiv k _ M X).symm

private theorem extendEquiv_lTensor [IsCentralScalar (A ⊗[k] Aᵐᵒᵖ) M]
    (e : P ⊗[k] V ≃ₗ[A ⊗[k] Aᵐᵒᵖ] M) (f : X →ₗ[A ⊗[k] Aᵐᵒᵖ] X')
    (x : P ⊗[A ⊗[k] Aᵐᵒᵖ] (X ⊗[k] V)) :
    BalancedTensorProduct.lTensor k M f (extendEquiv X e x) =
      extendEquiv X' e ((TensorProduct.AlgebraTensorModule.rTensor k V f).lTensor P x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p x =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul x v => simp [extendEquiv]

/-- If `M` is `P ⊗[k] V` with `P` flat over the enveloping algebra, then `M ⊗ -` preserves every
exact sequence that stays exact after applying `- ⊗[k] V`. -/
private theorem exact_lTensor [IsCentralScalar (A ⊗[k] Aᵐᵒᵖ) M] [Module.Flat (A ⊗[k] Aᵐᵒᵖ) P]
    (e : P ⊗[k] V ≃ₗ[A ⊗[k] Aᵐᵒᵖ] M) {f : X →ₗ[A ⊗[k] Aᵐᵒᵖ] X'} {g : X' →ₗ[A ⊗[k] Aᵐᵒᵖ] X''}
    (h : Function.Exact ((f.restrictScalars k).rTensor V) ((g.restrictScalars k).rTensor V)) :
    Function.Exact (BalancedTensorProduct.lTensor k M f) (BalancedTensorProduct.lTensor k M g) := by
  -- The two forms of `f ⊗ V` are the same function (`TensorProduct.AlgebraTensorModule.coe_rTensor`).
  have h' : Function.Exact (TensorProduct.AlgebraTensorModule.rTensor k V f)
    (TensorProduct.AlgebraTensorModule.rTensor k V g) := h
  exact (Function.Exact.iff_of_ladder_linearEquiv (e₁ := extendEquiv X e)
    (e₂ := extendEquiv X' e) (e₃ := extendEquiv X'' e)
    (f₁₂ := ((TensorProduct.AlgebraTensorModule.rTensor k V f).lTensor P).restrictScalars k)
    (f₂₃ := ((TensorProduct.AlgebraTensorModule.rTensor k V g).lTensor P).restrictScalars k)
    (LinearMap.ext (extendEquiv_lTensor e f)) (LinearMap.ext (extendEquiv_lTensor e g))).2
      (Module.Flat.lTensor_exact P h')

private theorem isZero_hochschildHomology_of_flat_tensor [IsCentralScalar (A ⊗[k] Aᵐᵒᵖ) M]
    [Module.Flat (A ⊗[k] Aᵐᵒᵖ) P] (e : P ⊗[k] V ≃ₗ[A ⊗[k] Aᵐᵒᵖ] M) (n : ℕ) :
    Limits.IsZero (hochschildHomology k A M (n + 1)) := by
  have h := exact_lTensor (X := hochschildBarChains k A (n + 2))
    (X' := hochschildBarChains k A (n + 1)) (X'' := hochschildBarChains k A n) e
    (f := hochschildBarBoundary k A (n + 1)) (g := hochschildBarBoundary k A n)
    (exact_rTensor_hochschildBarBoundary V n)
  exact isZero_hochschildHomology_of_exact <| (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := hochschildBarChainsTensorEquiv k A M (n + 2))
    (e₂ := hochschildBarChainsTensorEquiv k A M (n + 1))
    (e₃ := hochschildBarChainsTensorEquiv k A M n)
    (LinearMap.ext fun x ↦ (hochschildBarChainsTensorEquiv_lTensor_hochschildBarBoundary x).symm)
    (LinearMap.ext fun x ↦
      (hochschildBarChainsTensorEquiv_lTensor_hochschildBarBoundary x).symm)).2 h

/-- The homomorphism `a ⊗ op b ↦ φ b ⊗ φ a`, through which the enveloping algebra of `A` acts on
`Twist φ N` from the right. -/
private noncomputable def envelopingHom : A ⊗[k] Aᵐᵒᵖ →ₐ[k] B ⊗[k] B :=
  (Algebra.TensorProduct.comm k B B).toAlgHom.comp
    (Algebra.TensorProduct.map φ (φ.comp (AlgEquiv.toOpposite k A).symm.toAlgHom))

private theorem op_smul_twist (s : A ⊗[k] Aᵐᵒᵖ) (x : Twist φ N) :
    op s • x = envelopingHom φ s • x := by
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => rw [MulOpposite.op_add, add_smul, map_add, add_smul, hs, ht]
  | tmul a b =>
    rw [envelopingRightModule_op_tmul_smul, twist_smul, twist_op_smul, ← mul_smul]
    simp [envelopingHom]

private theorem flat_envelopingHom (hφ : φ.toRingHom.Flat) : (envelopingHom φ).toRingHom.Flat :=
  (RingHom.Flat.tensorProductMap hφ (RingHom.Flat.comp
    (.of_bijective (AlgEquiv.toOpposite k A).symm.bijective) hφ)).comp
      (.of_bijective (Algebra.TensorProduct.comm k B B).bijective)

variable (V) in
/-- If `A → B` is flat, then `HHₙ₊₁(A, (B ⊗ B) ⊗ V)` vanishes, because `B ⊗ B` is flat over the
enveloping algebra of `A`. -/
private theorem isZero_hochschildHomology_twist_tensor (hφ : φ.toRingHom.Flat) (n : ℕ) :
    Limits.IsZero (hochschildHomology k A (Twist φ ((B ⊗[k] B) ⊗[k] V)) (n + 1)) := by
  let : Algebra (A ⊗[k] Aᵐᵒᵖ) (B ⊗[k] B) := (envelopingHom φ).toAlgebra
  have : IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) (B ⊗[k] B) :=
    .of_algebraMap_eq fun r ↦ ((envelopingHom φ).commutes r).symm
  have : Module.Flat (A ⊗[k] Aᵐᵒᵖ) (B ⊗[k] B) :=
    RingHom.flat_algebraMap_iff.1 (flat_envelopingHom φ hφ)
  let : Module (A ⊗[k] Aᵐᵒᵖ) (Twist φ ((B ⊗[k] B) ⊗[k] V)) :=
    inferInstanceAs (Module (A ⊗[k] Aᵐᵒᵖ) ((B ⊗[k] B) ⊗[k] V))
  have : IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) (Twist φ ((B ⊗[k] B) ⊗[k] V)) :=
    inferInstanceAs (IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) ((B ⊗[k] B) ⊗[k] V))
  have : IsCentralScalar (A ⊗[k] Aᵐᵒᵖ) (Twist φ ((B ⊗[k] B) ⊗[k] V)) :=
    ⟨fun s x ↦ (op_smul_twist φ s x).trans
      (algebraMap_smul (B ⊗[k] B) s (show (B ⊗[k] B) ⊗[k] V from x))⟩
  -- `Twist φ N` is `N` by definition.
  let e : (B ⊗[k] B) ⊗[k] V ≃ₗ[A ⊗[k] Aᵐᵒᵖ] Twist φ ((B ⊗[k] B) ⊗[k] V) := .refl _ _
  exact isZero_hochschildHomology_of_flat_tensor e n

end Extended

/-! ### Long exact sequences -/

section LongExactSequence

variable {φ} {i : N →ₗ[B ⊗[k] B] N'} {p : N' →ₗ[B ⊗[k] B] N''} {s : N' →ₗ[k] N}
  (hs : s ∘ₗ i.restrictScalars k = .id) (hip : Function.Exact i p) (hp : Function.Surjective p)

include hs hip hp in
variable (φ) in
private theorem shortExact :
    (hochschildChainComplexShortComplex (twistMap φ i) (twistMap φ p) (twistMap_smul φ i)
      (twistMap_op_smul φ i) (twistMap_smul φ p) (twistMap_op_smul φ p)
      (hip.linearMap_comp_eq_zero (f := twistMap φ i) (g := twistMap φ p))).ShortExact :=
  hochschildChainComplexShortComplex_shortExact_of_comp_eq_id (f := twistMap φ i)
    (g := twistMap φ p) _ _ _ _ s hs hip hp

variable (φ) in
/-- The connecting map `HHₙ₊₁(A, N'') → HHₙ(A, N)` of a short exact sequence
`0 → N → N' → N'' → 0` of `B ⊗[k] B`-modules that splits over `k`. -/
private noncomputable def conn (n : ℕ) :
    hochschildHomology k A (Twist φ N'') (n + 1) →ₗ[k] hochschildHomology k A (Twist φ N) n :=
  hochschildHomologyδ (shortExact φ hs hip hp) n

private theorem coeffMap_eq_zero_iff (n : ℕ) (x : hochschildHomology k A (Twist φ N) n) :
    coeffMap φ i n x = 0 ↔ ∃ y, conn φ hs hip hp n y = x := by
  unfold coeffMap conn
  exact exact_hochschildHomologyδ_hochschildHomologyMap (shortExact φ hs hip hp) n x

private theorem conn_injective {n : ℕ}
    (h : Limits.IsZero (hochschildHomology k A (Twist φ N') (n + 1))) :
    Function.Injective (conn φ hs hip hp n) := by
  have := (shortExact φ hs hip hp).mono_δ (n + 1) n rfl h
  rw [conn, hochschildHomologyδ_def]
  exact (ModuleCat.mono_iff_injective _).1 this

private theorem conn_act (s : B ⊗[k] B) (n : ℕ)
    (x : hochschildHomology k A (Twist φ N'') (n + 1)) :
    conn φ hs hip hp n (act φ N'' s (n + 1) x) = act φ N s n (conn φ hs hip hp n x) :=
  (LinearMap.congr_fun (hochschildHomologyδ_naturality (shortExact φ hs hip hp)
    (shortExact φ hs hip hp) (AlgHom.id k A) (twistMap φ (LinearMap.lsmul _ N s))
    (twistMap φ (LinearMap.lsmul _ N' s)) (twistMap φ (LinearMap.lsmul _ N'' s))
    (twistMap_smul φ _) (twistMap_op_smul φ _) (twistMap_smul φ _) (twistMap_op_smul φ _)
    (twistMap_smul φ _) (twistMap_op_smul φ _) (LinearMap.ext fun y ↦ (i.map_smul s y).symm)
    (LinearMap.ext fun y ↦ (p.map_smul s y).symm) n) x).symm

private theorem conn_algMap (n : ℕ)
    (x : hochschildHomology k A (Twist φ N'') (n + 1)) :
    conn (AlgHom.id k B) hs hip hp n (algMap φ N'' (n + 1) x) =
      algMap φ N n (conn φ hs hip hp n x) :=
  (LinearMap.congr_fun (hochschildHomologyδ_naturality (shortExact φ hs hip hp)
    (shortExact (AlgHom.id k B) hs hip hp) φ (twistId φ N) (twistId φ N') (twistId φ N'')
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) rfl rfl n) x).symm

end LongExactSequence

variable (k B N) in
/-- The action map `(B ⊗[k] B) ⊗[k] N → N`. -/
private noncomputable def actionMap : (B ⊗[k] B) ⊗[k] N →ₗ[B ⊗[k] B] N :=
  (LinearMap.id : N →ₗ[k] N).liftBaseChange _

private theorem actionMap_one_tmul (x : N) : actionMap k B N (1 ⊗ₜ x) = x := by simp [actionMap]

variable (N) in
private theorem actionMap_surjective : Function.Surjective (actionMap k B N) :=
  fun x ↦ ⟨_, actionMap_one_tmul x⟩

variable (N) in
/-- The kernel of the action map is a direct summand over `k`, as `x ↦ x - 1 ⊗ p x` is a retraction
onto the kernel of `p`. -/
private theorem exists_retraction_ker_actionMap :
    ∃ r : (B ⊗[k] B) ⊗[k] N →ₗ[k] LinearMap.ker (actionMap k B N),
      r ∘ₗ (LinearMap.ker (actionMap k B N)).subtype.restrictScalars k = .id := by
  let p := actionMap k B N
  let q : (B ⊗[k] B) ⊗[k] N →ₗ[k] (B ⊗[k] B) ⊗[k] N :=
    LinearMap.id - TensorProduct.mk k (B ⊗[k] B) N 1 ∘ₗ p.restrictScalars k
  have hq (x) : q x ∈ (LinearMap.ker p).restrictScalars k := by simp [q, p, actionMap_one_tmul]
  refine ⟨q.codRestrict _ hq, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  have hx : p x = 0 := LinearMap.mem_ker.1 x.property
  exact (LinearMap.codRestrict_apply _ q _ (h := hq)).trans (by simp [q, hx])

/-! ### The comparison up to elements of `B ⊗[k] B` with product one -/

/-- The purity of the kernel of `B ⊗[A] B → B`, as a property of `φ : A → B`: every `x` in the
kernel of the multiplication `μ : B ⊗[k] B → B` is moved by some `s` with `μ s = 1` into the ideal
generated by the differences `φ a ⊗ 1 - 1 ⊗ φ a`. -/
private def IsPureDiagonal : Prop :=
  ∀ x : B ⊗[k] B, Algebra.TensorProduct.lmul' k x = 0 →
    ∃ s, Algebra.TensorProduct.lmul' k s = 1 ∧
      s * x ∈ Ideal.span (Set.range fun a ↦ φ a ⊗ₜ[k] (1 : B) - 1 ⊗ₜ φ a)

/-- Every element of the cokernel and of the kernel of `HHₙ(A, N) → HHₙ(B, N)` is killed by some
`s ∈ B ⊗[k] B` with product one. -/
private def IsEquivUpTo (n : ℕ) (N : Type u) [AddCommGroup N] [Module (B ⊗[k] B) N]
    [Module k N] [IsScalarTower k (B ⊗[k] B) N] : Prop :=
  (∀ y, ∃ s, Algebra.TensorProduct.lmul' k s = 1 ∧
      act (AlgHom.id k B) N s n y ∈ LinearMap.range (algMap φ N n)) ∧
    ∀ x, algMap φ N n x = 0 → ∃ s, Algebra.TensorProduct.lmul' k s = 1 ∧ act φ N s n x = 0

/-- The inductive step: the claim in degree `n` for `N` and `N'` gives the claim in degree `n + 1`
for the quotient `N''` of `N'` by `N`, if `N` is a direct summand of `N'` over `k` and the homology
of `N'` vanishes in degree `n + 1`. -/
private theorem isEquivUpTo_succ {n : ℕ} {i : N →ₗ[B ⊗[k] B] N'} {p : N' →ₗ[B ⊗[k] B] N''}
    {r : N' →ₗ[k] N} (hr : r ∘ₗ i.restrictScalars k = .id) (hip : Function.Exact i p)
    (hp : Function.Surjective p)
    (hA : Limits.IsZero (hochschildHomology k A (Twist φ N') (n + 1)))
    (hB : Limits.IsZero (hochschildHomology k B (Twist (AlgHom.id k B) N') (n + 1)))
    (h : IsEquivUpTo φ n N) (h' : IsEquivUpTo φ n N') :
    IsEquivUpTo φ (n + 1) N'' := by
  have injA := conn_injective hr hip hp hA
  have injB := conn_injective hr hip hp hB
  constructor
  · intro y
    obtain ⟨s, hs, x', hx'⟩ := h.1 (conn (AlgHom.id k B) hr hip hp n y)
    obtain ⟨t, ht, htx⟩ := h'.2 (coeffMap φ i n x') (by
      rw [algMap_coeffMap, hx', coeffMap_act, (coeffMap_eq_zero_iff hr hip hp n _).2 ⟨y, rfl⟩,
        map_zero])
    rw [← coeffMap_act] at htx
    obtain ⟨x, hx⟩ := (coeffMap_eq_zero_iff hr hip hp n _).1 htx
    refine ⟨t * s, by rw [map_mul, ht, hs, one_mul], x, injB ?_⟩
    rw [conn_algMap, conn_act, act_mul, ← hx', hx, algMap_coeffMap]
  · intro x hx
    obtain ⟨s, hs, hsx⟩ := h.2 (conn φ hr hip hp n x) (by rw [← conn_algMap, hx, map_zero])
    exact ⟨s, hs, injA (by rw [conn_act, hsx, map_zero])⟩

private theorem smul_mem_bimoduleCommutator (s : B ⊗[k] B) {n : Twist φ N}
    (hn : n ∈ bimoduleCommutator k A (Twist φ N)) : s • n ∈ bimoduleCommutator k A (Twist φ N) :=
  map_mem_bimoduleCommutator (twistMap φ (LinearMap.lsmul _ N s)) (twistMap_smul φ _)
    (twistMap_op_smul φ _) hn

private theorem smul_mem_bimoduleCommutator_of_mem_span {j : B ⊗[k] B}
    (hj : j ∈ Ideal.span (Set.range fun a ↦ φ a ⊗ₜ[k] (1 : B) - 1 ⊗ₜ φ a)) (n : Twist φ N) :
    j • n ∈ bimoduleCommutator k A (Twist φ N) := by
  induction hj using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [sub_smul, ← twist_smul, ← twist_op_smul, ← neg_sub]
    exact neg_mem (op_smul_sub_smul_mem_bimoduleCommutator k a n)
  | zero => rw [zero_smul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_smul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_assoc]; exact smul_mem_bimoduleCommutator φ r hx

/-- The kernel of `N / [A, N] → N / [B, N]` is killed elementwise by elements with product one. -/
private theorem exists_smul_mem_bimoduleCommutator
    (hφ : IsPureDiagonal φ)
    {n : Twist (AlgHom.id k B) N} (hn : n ∈ bimoduleCommutator k B (Twist (AlgHom.id k B) N)) :
    ∃ s : B ⊗[k] B, Algebra.TensorProduct.lmul' k s = 1 ∧
      (s • n : N) ∈ bimoduleCommutator k A (Twist φ N) := by
  rw [bimoduleCommutator_def] at hn
  induction hn using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, n, rfl⟩ := hx
    obtain ⟨s, hs, hsb⟩ := hφ ((1 : B) ⊗ₜ b - b ⊗ₜ 1) (by simp)
    refine ⟨s, hs, ?_⟩
    rw [twist_op_smul, twist_smul, ← sub_smul, ← mul_smul]
    exact smul_mem_bimoduleCommutator_of_mem_span φ hsb n
  | zero => exact ⟨1, map_one _, by rw [smul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨t * s, by rw [map_mul, hs, ht, one_mul], ?_⟩
    rw [smul_add, mul_smul, mul_comm, mul_smul]
    exact add_mem (smul_mem_bimoduleCommutator φ t hsx) (smul_mem_bimoduleCommutator φ s hty)
  | smul c x _ hx =>
    obtain ⟨s, hs, hsx⟩ := hx
    refine ⟨s, hs, ?_⟩
    rw [smul_comm]
    exact Submodule.smul_mem _ c hsx

private theorem isEquivUpTo_zero (hφ : IsPureDiagonal φ) : IsEquivUpTo φ 0 N := by
  constructor
  · intro y
    obtain ⟨z, rfl⟩ :=
      (hochschildChainComplex k B (Twist (AlgHom.id k B) N)).moduleCat_homologyπ_surjective 0 y
    let m : Twist φ N := hochschildChainsZeroEquiv k B (Twist (AlgHom.id k B) N)
      ((hochschildChainComplex k B (Twist (AlgHom.id k B) N)).iCycles 0 z)
    let w := (hochschildChainComplex k A (Twist φ N)).moduleCatCyclesMk
      ((hochschildChainsZeroEquiv k A (Twist φ N)).symm m) 0 ChainComplex.next_nat_zero
      (by rw [HomologicalComplex.shape _ _ _ (by simp)]; exact LinearMap.zero_apply _)
    refine ⟨1, map_one _, (hochschildChainComplex k A (Twist φ N)).homologyπ 0 w, ?_⟩
    rw [act_one]
    refine (hochschildHomologyMap_homologyπ _ _ _ _ _ _).trans
      (congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _
        ((hochschildChainsZeroEquiv k B (Twist (AlgHom.id k B) N)).injective ?_)))
    refine (hochschildChainsZeroEquiv_iCycles_cyclesMap φ (twistId φ N) _ _ w).trans
      (congrArg (twistId φ N) ?_)
    exact (congrArg (hochschildChainsZeroEquiv k A (Twist φ N))
      (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)).trans
        (LinearEquiv.apply_symm_apply _ m)
  · intro x hx
    obtain ⟨z, rfl⟩ := (hochschildChainComplex k A (Twist φ N)).moduleCat_homologyπ_surjective 0 x
    obtain ⟨s, hs, hsz⟩ := exists_smul_mem_bimoduleCommutator φ hφ
      ((hochschildHomologyMap_homologyπ_zero_eq_zero_iff ..).1 hx)
    exact ⟨s, hs, (hochschildHomologyMap_homologyπ_zero_eq_zero_iff ..).2 hsz⟩

private theorem isEquivUpTo (hflat : φ.toRingHom.Flat) (hφ : IsPureDiagonal φ) (n : ℕ) (N : Type u)
    [AddCommGroup N] [Module (B ⊗[k] B) N] [Module k N] [IsScalarTower k (B ⊗[k] B) N] :
    IsEquivUpTo φ n N := by
  induction n generalizing N with
  | zero => exact isEquivUpTo_zero φ hφ
  | succ n ih =>
    obtain ⟨r, hr⟩ := exists_retraction_ker_actionMap (k := k) (B := B) N
    exact isEquivUpTo_succ φ hr (LinearMap.exact_subtype_ker_map _) (actionMap_surjective N)
      (isZero_hochschildHomology_twist_tensor φ N hflat n)
      (isZero_hochschildHomology_twist_tensor (AlgHom.id k B) N
        (.of_bijective Function.bijective_id) n)
      (ih _) (ih _)

omit [IsScalarTower k (B ⊗[k] B) N] in
private theorem eq_zero_of_mem_bimoduleCommutator (h : ∀ a, φ a ⊗ₜ[k] (1 : B) = 1 ⊗ₜ φ a)
    {n : Twist φ N} (hn : n ∈ bimoduleCommutator k A (Twist φ N)) : n = 0 :=
  (Submodule.mem_bot k).1 <| bimoduleCommutator_le_iff.2 (fun a n ↦ (Submodule.mem_bot k).2 <| by
    rw [twist_smul, twist_op_smul, h, sub_self]) hn

/-- For an injective map `i : N → N'` of `B ⊗[k] B`-modules, the map `N / [B, N] → N' / [B, N']` is
injective if the kernel of `B ⊗[k] B → B` is pure: if `i x` lies in `[B, N']`, then `s x = 0` for
some `s` with product one, so `x = (1 - s) x` lies in `[B, N]`. -/
private theorem mem_bimoduleCommutator_of_map_mem (hB : IsPureDiagonal (Algebra.ofId k B))
    {i : N →ₗ[B ⊗[k] B] N'} (hi : Function.Injective i) {x : Twist (AlgHom.id k B) N}
    (hx : twistMap _ i x ∈ bimoduleCommutator k B (Twist (AlgHom.id k B) N')) :
    x ∈ bimoduleCommutator k B (Twist (AlgHom.id k B) N) := by
  obtain ⟨s, hs, hsx⟩ := exists_smul_mem_bimoduleCommutator _ hB hx
  have hix := eq_zero_of_mem_bimoduleCommutator _ Algebra.TensorProduct.tmul_one_eq_one_tmul hsx
  have hsx : s • x = 0 := hi ((i.map_smul s x).trans (hix.trans i.map_zero.symm))
  have h1 : 1 - s ∈ KaehlerDifferential.ideal k B := RingHom.mem_ker.2 (by simp [hs])
  rw [← KaehlerDifferential.span_range_eq_ideal] at h1
  have hle : Ideal.span (Set.range fun b : B ↦ (1 : B) ⊗ₜ[k] b - b ⊗ₜ 1) ≤
      Ideal.span (Set.range fun b ↦ AlgHom.id k B b ⊗ₜ[k] (1 : B) - 1 ⊗ₜ AlgHom.id k B b) := by
    refine Ideal.span_le.2 (Set.range_subset_iff.2 fun b ↦ ?_)
    have := neg_mem (Ideal.subset_span (Set.mem_range_self (f := fun b ↦
      AlgHom.id k B b ⊗ₜ[k] (1 : B) - 1 ⊗ₜ AlgHom.id k B b) b))
    rwa [neg_sub] at this
  have := smul_mem_bimoduleCommutator_of_mem_span _ (hle h1) x
  rwa [sub_smul, one_smul, hsx, sub_zero] at this

/-- The vanishing in degree one: `HH₁(B, N)` embeds in the kernel of
`HH₀(B, K) → HH₀(B, (B ⊗ B) ⊗ N)`, where `K` is the kernel of the action map. -/
private theorem isZero_hochschildHomology_twist_one (hB : IsPureDiagonal (Algebra.ofId k B)) :
    Limits.IsZero (hochschildHomology k B (Twist (AlgHom.id k B) N) 1) := by
  obtain ⟨r, hr⟩ := exists_retraction_ker_actionMap (k := k) (B := B) N
  let K := LinearMap.ker (actionMap k B N)
  have hK : Function.Exact K.subtype _ := LinearMap.exact_subtype_ker_map (actionMap k B N)
  have hs := actionMap_surjective (k := k) (B := B) N
  have hc := (injective_iff_map_eq_zero _).1 (conn_injective (φ := AlgHom.id k B) (N := K)
    (i := K.subtype) hr hK hs (isZero_hochschildHomology_twist_tensor _ N
      (.of_bijective Function.bijective_id) 0))
  refine @ModuleCat.isZero_of_subsingleton _ _ _ (subsingleton_of_forall_eq 0 fun y ↦ hc y ?_)
  have hy := (coeffMap_eq_zero_iff (N := K) (i := K.subtype) hr hK hs 0 _).2 ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := (hochschildChainComplex k B
    (Twist (AlgHom.id k B) K)).moduleCat_homologyπ_surjective 0 (conn (AlgHom.id k B) hr hK hs 0 y)
  rw [← hz] at hy ⊢
  exact (hochschildChainComplex_homologyπ_zero_eq_zero_iff k B _ z).2
    (mem_bimoduleCommutator_of_map_mem hB K.injective_subtype
      ((hochschildHomologyMap_homologyπ_zero_eq_zero_iff ..).1 hy))

/-- The vanishing for all `B ⊗[k] B`-modules, by dimension shifting from degree one. -/
private theorem isZero_hochschildHomology_twist_succ (hB : IsPureDiagonal (Algebra.ofId k B))
    (n : ℕ) (N : Type u) [AddCommGroup N] [Module (B ⊗[k] B) N] [Module k N]
    [IsScalarTower k (B ⊗[k] B) N] :
    Limits.IsZero (hochschildHomology k B (Twist (AlgHom.id k B) N) (n + 1)) := by
  induction n generalizing N with
  | zero => exact isZero_hochschildHomology_twist_one hB
  | succ n ih =>
    obtain ⟨r, hr⟩ := exists_retraction_ker_actionMap (k := k) (B := B) N
    let K := LinearMap.ker (actionMap k B N)
    have := ModuleCat.subsingleton_of_isZero (ih K)
    have := (conn_injective (φ := AlgHom.id k B) (N := K) (i := K.subtype) hr
      (LinearMap.exact_subtype_ker_map _) (actionMap_surjective N)
      (isZero_hochschildHomology_twist_tensor _ N (.of_bijective Function.bijective_id)
        (n + 1))).subsingleton
    exact ModuleCat.isZero_of_subsingleton _

/-- If the elements of `B ⊗[k] B` with product one act on `N` as the identity, the claim says that
the comparison is bijective. -/
private theorem algMap_bijective {n : ℕ} (h : IsEquivUpTo φ n N)
    (hN : ∀ s : B ⊗[k] B, Algebra.TensorProduct.lmul' k s = 1 → ∀ x : N, s • x = x) :
    Function.Bijective (algMap φ N n) := by
  have hs (s : B ⊗[k] B) (hs : Algebra.TensorProduct.lmul' k s = 1) :
      LinearMap.lsmul (B ⊗[k] B) N s = LinearMap.lsmul (B ⊗[k] B) N 1 :=
    LinearMap.ext fun x ↦ (hN s hs x).trans (one_smul (B ⊗[k] B) x).symm
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨s, hs1, hsx⟩ := h.2 x hx
    rwa [act, hs s hs1, ← act, act_one] at hsx
  · intro y
    obtain ⟨s, hs1, hsy⟩ := h.1 y
    rwa [act, hs s hs1, ← act, act_one] at hsy

end Twist

/-! ### Coefficients in a bimodule -/

section Bimodule

variable {N : Type u} [AddCommGroup N] [Module k N] [Module B N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]

section

variable [SMulCommClass B Bᵐᵒᵖ N]

variable (k B N) in
/-- A `B`-bimodule, regarded as a module over `B ⊗[k] B` by `(b ⊗ c) • x = b x c`. -/
private noncomputable abbrev bimoduleModule : Module (B ⊗[k] B) N :=
  letI : Module (B ⊗[k] Bᵐᵒᵖ) N := TensorProduct.Algebra.module
  Module.compHom N (Algebra.TensorProduct.map (AlgHom.id k B)
    (AlgEquiv.toOpposite k B).toAlgHom).toRingHom

attribute [local instance 10] bimoduleModule

private theorem bimoduleModule_tmul_smul (b c : B) (x : N) : (b ⊗ₜ[k] c) • x = b • op c • x := rfl

private instance : IsScalarTower k (B ⊗[k] B) N := .of_algebraMap_smul fun r x ↦ by
  rw [Algebra.TensorProduct.algebraMap_apply, bimoduleModule_tmul_smul, op_one, one_smul,
    algebraMap_smul]

variable (k B N) in
/-- The identity of a bimodule `N`, as a map to the bimodule attached to `N` as a module over
`B ⊗[k] B`. -/
private def toTwist : N →ₗ[k] Twist (AlgHom.id k B) N := LinearMap.id

private theorem toTwist_smul (b : B) (x : N) : toTwist k B N (b • x) = b • toTwist k B N x := by
  refine Eq.trans ?_ (bimoduleModule_tmul_smul (k := k) b 1 x).symm
  rw [op_one, one_smul]
  rfl

private theorem toTwist_op_smul (b : B) (x : N) :
    toTwist k B N (op b • x) = op b • toTwist k B N x := by
  refine Eq.trans ?_ (bimoduleModule_tmul_smul (k := k) 1 b x).symm
  rw [one_smul]
  rfl

private theorem hochschildHomologyMap_toTwist_bijective (n : ℕ) :
    Function.Bijective (hochschildHomologyMap (AlgHom.id k B) (toTwist k B N) toTwist_smul
      toTwist_op_smul n) :=
  hochschildHomologyMap_bijective _ _ _ _ Function.bijective_id Function.bijective_id n

variable (N) in
/-- If the multiplication `B ⊗[k] B → B` is flat, for instance if `B` is weakly étale over `k`, then
`HHₙ₊₁(B, N)` vanishes for every `n` and every `B`-bimodule `N` over `k`, symmetric or not. -/
theorem isZero_hochschildHomology_succ_of_flat_lmul'
    (h : (Algebra.TensorProduct.lmul' k (S := B)).Flat) (n : ℕ) :
    Limits.IsZero (hochschildHomology k B N (n + 1)) := by
  have := ModuleCat.subsingleton_of_isZero (isZero_hochschildHomology_twist_succ
    (fun _ ↦ Algebra.TensorProduct.exists_lmul'_eq_one_and_mul_mem_span k h) n N)
  have := (hochschildHomologyMap_toTwist_bijective (k := k) (B := B) (N := N)
    (n + 1)).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end

variable [IsCentralScalar B N]

attribute [local instance 10] bimoduleModule

/-- On a symmetric bimodule, `B ⊗[k] B` acts through the multiplication. -/
private theorem bimoduleModule_smul_eq (s : B ⊗[k] B) (x : N) :
    s • x = Algebra.TensorProduct.lmul' k s • x := by
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => rw [add_smul, map_add, add_smul, hs, ht]
  | tmul b c =>
    rw [bimoduleModule_tmul_smul, op_smul_eq_smul, ← mul_smul, Algebra.TensorProduct.lmul'_apply_tmul]

/-- Let `A → B` be weakly étale, for instance étale. For a symmetric `B`-bimodule `N`, and an `A`-bimodule `M` identified with `N` by a bijective map `f` that
intertwines the actions through `A → B`, the map `HHₙ(A, M) → HHₙ(B, N)` induced by `A → B` and `f`
is bijective. In particular `HHₙ(A, N) → HHₙ(B, N)` is bijective. -/
theorem hochschildHomologyMap_bijective_of_weaklyEtale [Algebra A B] [IsScalarTower k A B]
    [Algebra.WeaklyEtale A B] {M : Type u} [AddCommGroup M] [Module k M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] (f : M →ₗ[k] N) (hf : Function.Bijective f)
    (hl : ∀ (a : A) (m : M), f (a • m) = IsScalarTower.toAlgHom k A B a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (IsScalarTower.toAlgHom k A B a) • f m) (n : ℕ) :
    Function.Bijective (hochschildHomologyMap (IsScalarTower.toAlgHom k A B) f hl hr n) := by
  let φ := IsScalarTower.toAlgHom k A B
  have hφ : φ.toRingHom.Flat := by
    rw [AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  have hN := algMap_bijective φ (isEquivUpTo φ hφ (fun x hx ↦
      Algebra.TensorProduct.exists_lmul'_eq_one_and_mul_mem_span k
        (Algebra.WeaklyEtale.flat_lmul' A B) hx) n N)
      fun s hs x ↦ by rw [bimoduleModule_smul_eq, hs, one_smul]
  let fA : M →ₗ[k] Twist φ N := f
  have hlφ (a : A) (m : M) : toTwist k B N (f (a • m)) = φ a • toTwist k B N (f m) :=
    (congrArg _ (hl a m)).trans (toTwist_smul _ _)
  have hrφ (a : A) (m : M) : toTwist k B N (f (op a • m)) = op (φ a) • toTwist k B N (f m) :=
    (congrArg _ (hr a m)).trans (toTwist_op_smul _ _)
  -- The action of `a` on `Twist φ N` is that of `φ a` on `Twist (AlgHom.id k B) N`.
  have hlA (a : A) (m : M) : fA (a • m) = a • fA m := hlφ a m
  have hrA (a : A) (m : M) : fA (op a • m) = op a • fA m := hrφ a m
  have hM := hochschildHomologyMap_bijective (AlgHom.id k A) fA hlA hrA Function.bijective_id hf n
  refine ((hochschildHomologyMap_toTwist_bijective n).of_comp_iff' _).1 ?_
  -- Both composites are the map induced by `φ` and `f`, regarded as a map into the twist.
  convert hN.comp hM using 1
  exact funext fun x ↦ (LinearMap.congr_fun (hochschildHomologyMap_comp (AlgHom.id k B) φ
    (toTwist k B N) f toTwist_smul toTwist_op_smul hl hr hlφ hrφ n) x).symm.trans
      (LinearMap.congr_fun (hochschildHomologyMap_comp φ (AlgHom.id k A) (twistId φ N) fA
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hlA hrA hlφ hrφ n) x)

end Bimodule

end TauCeti
