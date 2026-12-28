/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import TauCeti.RingTheory.HochschildHomology.Functoriality
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.RingTheory.Etale.Weakly.Basic
import TauCeti.RingTheory.HochschildHomology.Bar.Construction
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
  because `E` is flat over `A ⊗[k] A` and over itself and the bar complex is contractible over `k`.
  Hence the claim for `N` in degree `n + 1` follows from the claim in degree `n` for `E ⊗[k] N` and
  for `K`.

If `N` is symmetric, every `s` with `μ s = 1` acts as the identity on `N`, so the kernel and the
cokernel vanish.

## Main results

* `TauCeti.hochschildHomologyMap_bijective_of_weaklyEtale`: the comparison `HHₙ(A, N) → HHₙ(B, N)`
  is bijective for symmetric `N`.
* `TauCeti.isZero_hochschildHomology_succ_of_flat_lmul'`: `HHₙ₊₁(B, B)` vanishes if `B ⊗[k] B → B`
  is flat.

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

For a flat `A ⊗[k] A`-module `P` and a `k`-module `V`, the homology `HHₙ₊₁(A, P ⊗[k] V)` vanishes.
For `P = A ⊗[k] A` the Hochschild complex is `B•(A) ⊗[k] V`, where the bar complex `B•(A)` is
contractible over `k`. In general it is the tensor product of `P` with that complex over
`A ⊗[k] A`. -/

section Extended

variable (V : Type u) [AddCommGroup V] [Module k V]

/-- The equivalence `(a ⊗ op b) ⊗ v ↦ (b ⊗ a) ⊗ v`. It turns the inner bimodule structure into the
action of `A ⊗ A`. -/
private noncomputable def barCoeffEquiv : InnerBimodule k A ⊗[k] V ≃ₗ[k] (A ⊗[k] A) ⊗[k] V :=
  TensorProduct.congr (((InnerBimodule.linearEquiv k A).restrictScalars k).trans
    ((TensorProduct.congr (.refl k A) (opLinearEquiv k).symm).trans (TensorProduct.comm k A A)))
      (.refl k V)

private theorem barCoeffEquiv_tmul (v : V) (a b : A) :
    barCoeffEquiv V (.of (a ⊗ₜ[k] op b) ⊗ₜ v) = (b ⊗ₜ a) ⊗ₜ v := by
  simp [barCoeffEquiv]

private theorem barCoeffEquiv_smul_tmul (c d : A) (x : InnerBimodule k A) (v : V) :
    barCoeffEquiv V ((c • op d • x) ⊗ₜ v) = (c ⊗ₜ[k] d) • barCoeffEquiv V (x ⊗ₜ v) := by
  obtain ⟨x⟩ := x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [InnerBimodule.of_add, smul_add, smul_add, TensorProduct.add_tmul, TensorProduct.add_tmul,
      map_add, map_add, smul_add, hx, hy]
  | tmul a b =>
    rw [← op_unop b, InnerBimodule.op_smul_of_tmul, InnerBimodule.smul_of_tmul, barCoeffEquiv_tmul,
      barCoeffEquiv_tmul, TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_comm a d]

/-- For `v : V`, the homomorphism of `A`-bimodules `a ⊗ op b ↦ (b ⊗ a) ⊗ v`. -/
private noncomputable def barCoeff (v : V) :
    InnerBimodule k A →ₗ[k] Twist (AlgHom.id k A) ((A ⊗[k] A) ⊗[k] V) :=
  (barCoeffEquiv V).toLinearMap ∘ₗ (TensorProduct.mk k _ V).flip v

private theorem barCoeff_apply (v : V) (x : InnerBimodule k A) :
    barCoeff V v x = barCoeffEquiv V (x ⊗ₜ v) := rfl

private theorem barCoeff_smul (v : V) (c : A) (x : InnerBimodule k A) :
    barCoeff V v (c • x) = c • barCoeff V v x := by
  have h := barCoeffEquiv_smul_tmul V c 1 x v
  rwa [op_one, one_smul] at h

private theorem barCoeff_op_smul (v : V) (c : A) (x : InnerBimodule k A) :
    barCoeff V v (op c • x) = op c • barCoeff V v x := by
  have h := barCoeffEquiv_smul_tmul V 1 c x v
  rwa [one_smul] at h

/-- `Bₙ(A) ⊗ V ≃ Cₙ(A, (A ⊗ A) ⊗ V)`. -/
private noncomputable def barChainsEquiv (n : ℕ) : hochschildBarChains k A n ⊗[k] V ≃ₗ[k]
    hochschildChains k A (Twist (AlgHom.id k A) ((A ⊗[k] A) ⊗[k] V)) n :=
  (TensorProduct.rightComm k _ _ V).trans (TensorProduct.congr (barCoeffEquiv V) (.refl k _))

private theorem barChainsEquiv_tmul (n : ℕ) (x : hochschildBarChains k A n) (v : V) :
    barChainsEquiv V n (x ⊗ₜ v) = hochschildChainsMap (AlgHom.id k A) (barCoeff V v) n x := by
  rw [hochschildChainsMap_id_eq_rTensor]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  | tmul e t =>
    rw [barChainsEquiv, LinearEquiv.trans_apply, TensorProduct.rightComm_tmul,
      LinearMap.rTensor_tmul, barCoeff_apply]
    exact TensorProduct.congr_tmul (barCoeffEquiv V) (.refl k _) (e ⊗ₜ v) t

private theorem hochschildBoundary_barChainsEquiv (n : ℕ)
    (x : hochschildBarChains k A (n + 1) ⊗[k] V) :
    hochschildBoundary k A _ n (barChainsEquiv V (n + 1) x) =
      barChainsEquiv V n ((hochschildBarBoundary k A n).restrictScalars k |>.rTensor V <| x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v =>
    rw [LinearMap.rTensor_tmul, barChainsEquiv_tmul, barChainsEquiv_tmul,
      LinearMap.restrictScalars_apply, hochschildBarBoundary_apply]
    exact LinearMap.congr_fun (hochschildBoundary_comp_hochschildChainsMap (AlgHom.id k A)
      (barCoeff V v) (barCoeff_smul V v) (barCoeff_op_smul V v) n) x

/-- The sequence `Bₙ₊₂(A) ⊗ V → Bₙ₊₁(A) ⊗ V → Bₙ(A) ⊗ V` is exact, by the contracting homotopy of
the bar complex. -/
private theorem exact_rTensor_hochschildBarBoundary (n : ℕ) :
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

variable (M : Type u) [AddCommGroup M] [Module (A ⊗[k] A) M] [Module k M]
  [IsScalarTower k (A ⊗[k] A) M]

/-- The Hochschild boundary with coefficients in an `A ⊗ A`-module `M`, as an `A ⊗ A`-linear map. -/
private noncomputable def boundaryₗ (n : ℕ) :
    hochschildChains k A (Twist (AlgHom.id k A) M) (n + 1) →ₗ[A ⊗[k] A]
      hochschildChains k A (Twist (AlgHom.id k A) M) n where
  toFun := hochschildBoundary k A _ n
  map_add' := map_add _
  map_smul' s x := by
    have h := LinearMap.congr_fun (hochschildBoundary_comp_hochschildChainsMap (AlgHom.id k A)
      (twistMap (AlgHom.id k A) (LinearMap.lsmul _ M s)) (twistMap_smul _ _)
      (twistMap_op_smul _ _) n) x
    -- Both sides are the action of `s` on `M`, by definition.
    have e : twistMap (AlgHom.id k A) (LinearMap.lsmul _ M s) =
        DistribSMul.toLinearMap k (Twist (AlgHom.id k A) M) s := rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e,
      hochschildChainsMap_id_distribSMulToLinearMap_apply,
      hochschildChainsMap_id_distribSMulToLinearMap_apply] at h
    exact h

private theorem exact_boundaryₗ (n : ℕ) : Function.Exact
    (boundaryₗ (k := k) (A := A) ((A ⊗[k] A) ⊗[k] V) (n + 1)) (boundaryₗ ((A ⊗[k] A) ⊗[k] V) n) :=
  (Function.Exact.iff_of_ladder_linearEquiv (e₁ := barChainsEquiv V (n + 2))
    (e₂ := barChainsEquiv V (n + 1)) (e₃ := barChainsEquiv V n)
    (f₁₂ := ((hochschildBarBoundary k A (n + 1)).restrictScalars k).rTensor V)
    (f₂₃ := ((hochschildBarBoundary k A n).restrictScalars k).rTensor V)
    (g₁₂ := hochschildBoundary k A _ (n + 1)) (g₂₃ := hochschildBoundary k A _ n)
    (LinearMap.ext (hochschildBoundary_barChainsEquiv V (n + 1)))
    (LinearMap.ext (hochschildBoundary_barChainsEquiv V n))).2
      (exact_rTensor_hochschildBarBoundary V n)

variable (P : Type u) [AddCommGroup P] [Module (A ⊗[k] A) P] [Module k P]
  [IsScalarTower k (A ⊗[k] A) P]

/-- For `p : P`, the `A ⊗ A`-linear map `s ⊗ v ↦ s p ⊗ v`. -/
private noncomputable def coeffHom (p : P) : (A ⊗[k] A) ⊗[k] V →ₗ[A ⊗[k] A] P ⊗[k] V :=
  TensorProduct.AlgebraTensorModule.rTensor k V (LinearMap.toSpanSingleton _ P p)

/-- The equivalence `p ⊗ ((s ⊗ v) ⊗ w) ↦ (s p ⊗ v) ⊗ w`. -/
private noncomputable def extendEquiv (W : Type u) [AddCommGroup W] [Module k W] :
    P ⊗[A ⊗[k] A] (((A ⊗[k] A) ⊗[k] V) ⊗[k] W) ≃ₗ[k] (P ⊗[k] V) ⊗[k] W :=
  (((TensorProduct.AlgebraTensorModule.congr (.refl (A ⊗[k] A) P)
    (TensorProduct.AlgebraTensorModule.assoc k k (A ⊗[k] A) (A ⊗[k] A) V W)).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange k (A ⊗[k] A) (A ⊗[k] A) P
        (V ⊗[k] W))).restrictScalars k).trans
    (TensorProduct.assoc k P V W).symm

private theorem extendEquiv_tmul (W : Type u) [AddCommGroup W] [Module k W] (p : P)
    (x : ((A ⊗[k] A) ⊗[k] V) ⊗[k] W) :
    extendEquiv V P W (p ⊗ₜ x) = ((coeffHom V P p).restrictScalars k).rTensor W x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | tmul y t =>
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | tmul s v => simp [extendEquiv, coeffHom]

/-- `P ⊗_{A ⊗ A} Cₙ(A, (A ⊗ A) ⊗ V) ≃ Cₙ(A, P ⊗ V)`. -/
private noncomputable def extendedChainsEquiv (n : ℕ) :
    P ⊗[A ⊗[k] A] hochschildChains k A (Twist (AlgHom.id k A) ((A ⊗[k] A) ⊗[k] V)) n ≃ₗ[k]
      hochschildChains k A (Twist (AlgHom.id k A) (P ⊗[k] V)) n :=
  extendEquiv V P (⨂[k]^n A)

private theorem extendedChainsEquiv_tmul (n : ℕ) (p : P)
    (x : hochschildChains k A (Twist (AlgHom.id k A) ((A ⊗[k] A) ⊗[k] V)) n) :
    extendedChainsEquiv V P n (p ⊗ₜ x) = hochschildChainsMap (AlgHom.id k A)
      (twistMap (AlgHom.id k A) (coeffHom V P p)) n x := by
  rw [hochschildChainsMap_id_eq_rTensor]
  exact extendEquiv_tmul V P _ p x

private theorem hochschildBoundary_extendedChainsEquiv (n : ℕ)
    (x : P ⊗[A ⊗[k] A] hochschildChains k A (Twist (AlgHom.id k A) ((A ⊗[k] A) ⊗[k] V)) (n + 1)) :
    hochschildBoundary k A (Twist (AlgHom.id k A) (P ⊗[k] V)) n
        (extendedChainsEquiv V P (n + 1) x) =
      extendedChainsEquiv V P n
        ((boundaryₗ (k := k) (A := A) ((A ⊗[k] A) ⊗[k] V) n).lTensor P x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p x =>
    rw [LinearMap.lTensor_tmul, extendedChainsEquiv_tmul, extendedChainsEquiv_tmul]
    -- Giving `_` for these arguments makes the elaborator time out.
    exact LinearMap.congr_fun (hochschildBoundary_comp_hochschildChainsMap (AlgHom.id k A)
      (twistMap (AlgHom.id k A) (coeffHom V P p)) (twistMap_smul (AlgHom.id k A) (coeffHom V P p))
      (twistMap_op_smul (AlgHom.id k A) (coeffHom V P p)) n) x

private theorem isZero_hochschildHomology_flat_tensor [Module.Flat (A ⊗[k] A) P] (n : ℕ) :
    Limits.IsZero (hochschildHomology k A (Twist (AlgHom.id k A) (P ⊗[k] V)) (n + 1)) := by
  have h := (Function.Exact.iff_of_ladder_linearEquiv (e₁ := extendedChainsEquiv V P (n + 2))
    (e₂ := extendedChainsEquiv V P (n + 1)) (e₃ := extendedChainsEquiv V P n)
    (f₁₂ := ((boundaryₗ (k := k) (A := A) ((A ⊗[k] A) ⊗[k] V) (n + 1)).lTensor P).restrictScalars k)
    (f₂₃ := ((boundaryₗ (k := k) (A := A) ((A ⊗[k] A) ⊗[k] V) n).lTensor P).restrictScalars k)
    (g₁₂ := hochschildBoundary k A (Twist (AlgHom.id k A) (P ⊗[k] V)) (n + 1))
    (g₂₃ := hochschildBoundary k A (Twist (AlgHom.id k A) (P ⊗[k] V)) n)
    (LinearMap.ext (hochschildBoundary_extendedChainsEquiv V P (n + 1)))
    (LinearMap.ext (hochschildBoundary_extendedChainsEquiv V P n))).2
      (Module.Flat.lTensor_exact P (exact_boundaryₗ V n))
  refine (((hochschildChainComplex k A (Twist (AlgHom.id k A)
    (P ⊗[k] V))).exactAt_iff_range_eq_ker (i := n + 2) (j := n + 1) (k := n) (by simp)
      (by simp)).2 ?_).isZero_homology
  rw [hochschildChainComplex_d, hochschildChainComplex_d]
  exact (LinearMap.exact_iff.1 h).symm

/-- If `A → B` is flat, then `HHₙ₊₁(A, (B ⊗ B) ⊗ V)` vanishes, because `B ⊗ B` is flat over
`A ⊗ A`. -/
private theorem isZero_hochschildHomology_twist_tensor (hφ : φ.toRingHom.Flat) (n : ℕ) :
    Limits.IsZero (hochschildHomology k A (Twist φ ((B ⊗[k] B) ⊗[k] V)) (n + 1)) := by
  let : Algebra (A ⊗[k] A) (B ⊗[k] B) := (Algebra.TensorProduct.map φ φ).toAlgebra
  have : IsScalarTower k (A ⊗[k] A) (B ⊗[k] B) :=
    .of_algebraMap_eq fun r ↦ ((Algebra.TensorProduct.map φ φ).commutes r).symm
  have : Module.Flat (A ⊗[k] A) (B ⊗[k] B) := RingHom.Flat.tensorProductMap hφ hφ
  have := ModuleCat.subsingleton_of_isZero
    (isZero_hochschildHomology_flat_tensor (k := k) (A := A) V (B ⊗[k] B) n)
  -- The two bimodule structures on `(B ⊗ B) ⊗ V`, through `φ` and through `A ⊗ A`, agree.
  have hs (s : A ⊗[k] A) (x : (B ⊗[k] B) ⊗[k] V) :
      Algebra.TensorProduct.map φ φ s • x = s • x := algebraMap_smul (B ⊗[k] B) s x
  have hl (a : A) (x : (B ⊗[k] B) ⊗[k] V) : (φ a ⊗ₜ[k] (1 : B)) • x = (a ⊗ₜ[k] (1 : A)) • x := by
    rw [← hs, Algebra.TensorProduct.map_tmul, map_one]
  have hr (a : A) (x : (B ⊗[k] B) ⊗[k] V) : ((1 : B) ⊗ₜ[k] φ a) • x = ((1 : A) ⊗ₜ[k] a) • x := by
    rw [← hs, Algebra.TensorProduct.map_tmul, map_one]
  let j : Twist φ ((B ⊗[k] B) ⊗[k] V) →ₗ[k] Twist (AlgHom.id k A) ((B ⊗[k] B) ⊗[k] V) :=
    LinearMap.id
  have := (hochschildHomologyMap_bijective (AlgHom.id k A) j
    (fun a x ↦ (twist_smul a x).trans ((hl a x).trans (twist_smul a (j x)).symm))
    (fun a x ↦ (twist_op_smul a x).trans ((hr a x).trans (twist_op_smul a (j x)).symm))
    Function.bijective_id Function.bijective_id (n + 1)).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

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
    let p : (B ⊗[k] B) ⊗[k] N →ₗ[B ⊗[k] B] N := (LinearMap.id : N →ₗ[k] N).liftBaseChange _
    have hp (x : N) : p (1 ⊗ₜ x) = x := by simp [p]
    -- `x ↦ x - 1 ⊗ p x` is a `k`-linear retraction onto the kernel of `p`.
    let q : (B ⊗[k] B) ⊗[k] N →ₗ[k] (B ⊗[k] B) ⊗[k] N :=
      LinearMap.id - TensorProduct.mk k (B ⊗[k] B) N 1 ∘ₗ p.restrictScalars k
    have hq (x) : q x ∈ (LinearMap.ker p).restrictScalars k := by simp [q, hp]
    let r : (B ⊗[k] B) ⊗[k] N →ₗ[k] LinearMap.ker p := q.codRestrict _ hq
    have hr : r ∘ₗ (LinearMap.ker p).subtype.restrictScalars k = .id := by
      ext x
      have hx : p x = 0 := LinearMap.mem_ker.1 x.property
      exact (LinearMap.codRestrict_apply _ q _ (h := hq)).trans (by simp [q, hx])
    exact isEquivUpTo_succ φ (N := LinearMap.ker p) (i := (LinearMap.ker p).subtype) (p := p) hr
      (LinearMap.exact_subtype_ker_map p)
      (fun x ↦ ⟨_, hp x⟩) (isZero_hochschildHomology_twist_tensor φ N hflat n)
      (isZero_hochschildHomology_twist_tensor (AlgHom.id k B) N
        (.of_bijective Function.bijective_id) n)
      (ih _) (ih _)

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

/-! ### Symmetric coefficients -/

section Symmetric

variable {N : Type u} [AddCommGroup N] [Module k N] [Module B N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N] [IsCentralScalar B N]

/-- A `B`-module, regarded as a module over `B ⊗[k] B` through the multiplication. -/
private abbrev mulModule (N : Type u) [AddCommGroup N] [Module B N] : Module (B ⊗[k] B) N :=
  Module.compHom N (Algebra.TensorProduct.lmul' k (S := B)).toRingHom

attribute [local instance 10] mulModule

omit [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
  [IsCentralScalar B N] in
private theorem mulModule_smul_def (s : B ⊗[k] B) (x : N) :
    s • x = Algebra.TensorProduct.lmul' k s • x := rfl

omit [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] [IsCentralScalar B N] in
private instance : IsScalarTower k (B ⊗[k] B) N := .of_algebraMap_smul fun r x ↦ by
  rw [mulModule_smul_def, AlgHom.commutes, algebraMap_smul]

variable (k B N) in
/-- The identity of a symmetric bimodule `N`, as a map to the bimodule attached to `N` as a module
over `B ⊗[k] B`. -/
private def toTwist : N →ₗ[k] Twist (AlgHom.id k B) N := LinearMap.id

-- Through the multiplication, `b ⊗ 1` and `1 ⊗ b` both act on `N` as `b`. In the next two proofs
-- `toTwist` is the identity by definition, and the action of `b` on the twist is by definition that
-- of `b ⊗ 1` or `1 ⊗ b` (`twist_smul`, `twist_op_smul`).
omit [IsScalarTower k B N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] [IsCentralScalar B N] in
private theorem toTwist_smul (b : B) (x : N) : toTwist k B N (b • x) = b • toTwist k B N x := by
  refine Eq.trans ?_ (mulModule_smul_def (k := k) (b ⊗ₜ 1) x).symm
  rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
  rfl

omit [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N] in
private theorem toTwist_op_smul (b : B) (x : N) :
    toTwist k B N (op b • x) = op b • toTwist k B N x := by
  refine Eq.trans ?_ (mulModule_smul_def (k := k) (1 ⊗ₜ b) x).symm
  rw [Algebra.TensorProduct.lmul'_apply_tmul, one_mul, op_smul_eq_smul]
  rfl

private theorem hochschildHomologyMap_toTwist_bijective (n : ℕ) :
    Function.Bijective (hochschildHomologyMap (AlgHom.id k B) (toTwist k B N) toTwist_smul
      toTwist_op_smul n) :=
  hochschildHomologyMap_bijective _ _ _ _ Function.bijective_id Function.bijective_id n

/-- If the multiplication `B ⊗[k] B → B` is flat, for instance if `B` is weakly étale over `k`, then
`HHₙ₊₁(B, B)` vanishes for every `n`. -/
theorem isZero_hochschildHomology_succ_of_flat_lmul'
    (h : (Algebra.TensorProduct.lmul' k (S := B)).Flat) (n : ℕ) :
    Limits.IsZero (hochschildHomology k B B (n + 1)) := by
  have : Module.Flat (B ⊗[k] B) B := h
  have := ModuleCat.subsingleton_of_isZero (isZero_hochschildHomology_flat_tensor (k := k) (A := B) k B n)
  -- `HHₙ₊₁(B, B)` embeds in `HHₙ₊₁(B, B ⊗ k)`.
  let e : B ≃ₗ[B ⊗[k] B] B ⊗[k] k := (TensorProduct.AlgebraTensorModule.rid k (B ⊗[k] B) B).symm
  have := ((hochschildHomologyMap_bijective (AlgHom.id k B) (twistMap (AlgHom.id k B) e.toLinearMap)
    (twistMap_smul _ _) (twistMap_op_smul _ _) Function.bijective_id e.bijective (n + 1)).comp
      (hochschildHomologyMap_toTwist_bijective (k := k) (B := B) (N := B)
        (n + 1))).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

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
  have hN := algMap_bijective φ (isEquivUpTo φ
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat A B))) (fun x hx ↦
      Algebra.TensorProduct.exists_lmul'_eq_one_and_mul_mem_span k
        (Algebra.WeaklyEtale.flat_lmul' A B) hx) n N)
      fun s hs x ↦ by rw [mulModule_smul_def, hs, one_smul]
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

end Symmetric

end TauCeti
