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
import TauCeti.RingTheory.HochschildHomology.LongExactSequence
import TauCeti.RingTheory.HochschildHomology.Tor

/-!
# Hochschild homology of a weakly étale extension with symmetric coefficients

Let `A → B` be a homomorphism of commutative algebras over a commutative ring `k`, and let `N` be a
`B`-bimodule, regarded as an `A`-bimodule through `A → B`. Applying `A → B` to the entries of a
chain and fixing its coefficient gives a map `HHₙ(A, N) → HHₙ(B, N)`. This file proves that it is
bijective when `A → B` is weakly étale, `A` is flat over `k`, and `N` is a symmetric bimodule
(`TauCeti.hochschildHomologyMap_bijective_of_weaklyEtale`).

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
* For the inductive step, write `N` as a quotient of a free `E`-module `F`. As `E` is flat over the
  enveloping algebras of `A` and of `B`, `HHₙ₊₁(A, F)` and `HHₙ₊₁(B, F)` vanish. By the long exact
  sequences, the claim for `N` in degree `n + 1` follows from the claim in degree `n` for `F` and
  for the kernel of `F → N`.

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
private instance [Module.Flat (B ⊗[k] B) N] : Module.Flat (B ⊗[k] B) (Twist φ N) :=
  inferInstanceAs (Module.Flat (B ⊗[k] B) N)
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

attribute [local instance 10] envelopingRightModule

/-- If `A → B` is flat, a flat `B ⊗[k] B`-module is flat over the enveloping algebra of `A`. -/
private theorem balancedFlat_twist (hφ : φ.toRingHom.Flat) [Module.Flat (B ⊗[k] B) N] :
    Module.BalancedFlat (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ (Twist φ N) := by
  let e : (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ ≃ₐ[k] A ⊗[k] A :=
    (envelopingOpEquiv k A).trans (Algebra.TensorProduct.congr .refl (AlgEquiv.toOpposite k A).symm)
  let ρ : (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ →+* B ⊗[k] B :=
    (Algebra.TensorProduct.map φ φ).toRingHom.comp e.toRingEquiv.toRingHom
  have hρ : ρ.Flat := .comp (.of_bijective e.bijective) (.tensorProductMap hφ hφ)
  let : Algebra (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ (B ⊗[k] B) := ρ.toAlgebra
  have : Module.Flat (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ (B ⊗[k] B) := hρ
  have : IsScalarTower (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ (B ⊗[k] B) (Twist φ N) :=
    .of_algebraMap_smul fun r n ↦ by
      induction r using MulOpposite.rec' with
      | h r =>
        induction r using TensorProduct.inductionOn with
        | add r s hr hs => rw [MulOpposite.op_add, map_add, add_smul, add_smul, hr, hs]
        | tmul a b =>
          induction b using MulOpposite.rec' with | h b
          rw [envelopingRightModule_op_tmul_smul, unop_op, twist_op_smul, twist_smul, ← mul_smul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          exact congr($(show ρ (op (a ⊗ₜ op b)) = φ b ⊗ₜ φ a by simp [ρ, e]) • n)
  have : Module.Flat (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ (Twist φ N) := .trans _ (B ⊗[k] B) _
  exact Module.balancedFlat_iff_flat.2 this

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

/-! ### Long exact sequences -/

section LongExactSequence

variable {φ} [Module.Flat k A] {i : N →ₗ[B ⊗[k] B] N'} {p : N' →ₗ[B ⊗[k] B] N''}
  (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p)

include hi hip hp in
variable (φ) in
private theorem shortExact :
    (hochschildChainComplexShortComplex (twistMap φ i) (twistMap φ p) (twistMap_smul φ i)
      (twistMap_op_smul φ i) (twistMap_smul φ p) (twistMap_op_smul φ p)
      (hip.linearMap_comp_eq_zero (f := twistMap φ i) (g := twistMap φ p))).ShortExact :=
  hochschildChainComplexShortComplex_shortExact_of_flat (f := twistMap φ i) (g := twistMap φ p)
    _ _ _ _ hi hip hp

variable (φ) in
/-- The connecting map `HHₙ₊₁(A, N'') → HHₙ(A, N)` of a short exact sequence
`0 → N → N' → N'' → 0` of `B ⊗[k] B`-modules. -/
private noncomputable def conn (n : ℕ) :
    hochschildHomology k A (Twist φ N'') (n + 1) →ₗ[k] hochschildHomology k A (Twist φ N) n :=
  hochschildHomologyδ (shortExact φ hi hip hp) n

private theorem coeffMap_eq_zero_iff (n : ℕ) (x : hochschildHomology k A (Twist φ N) n) :
    coeffMap φ i n x = 0 ↔ ∃ y, conn φ hi hip hp n y = x := by
  unfold coeffMap conn
  exact exact_hochschildHomologyδ_hochschildHomologyMap (shortExact φ hi hip hp) n x

private theorem conn_eq_zero_iff (n : ℕ) (x : hochschildHomology k A (Twist φ N'') (n + 1)) :
    conn φ hi hip hp n x = 0 ↔ ∃ y, coeffMap φ p (n + 1) y = x := by
  unfold coeffMap conn
  exact exact_hochschildHomologyMap_hochschildHomologyδ (shortExact φ hi hip hp) n x

private theorem conn_injective {n : ℕ}
    (h : Limits.IsZero (hochschildHomology k A (Twist φ N') (n + 1))) :
    Function.Injective (conn φ hi hip hp n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (conn_eq_zero_iff hi hip hp n x).1 hx
  have := ModuleCat.subsingleton_of_isZero h
  rw [Subsingleton.elim y 0, map_zero]

private theorem conn_act (s : B ⊗[k] B) (n : ℕ)
    (x : hochschildHomology k A (Twist φ N'') (n + 1)) :
    conn φ hi hip hp n (act φ N'' s (n + 1) x) = act φ N s n (conn φ hi hip hp n x) :=
  (LinearMap.congr_fun (hochschildHomologyδ_naturality (shortExact φ hi hip hp)
    (shortExact φ hi hip hp) (AlgHom.id k A) (twistMap φ (LinearMap.lsmul _ N s))
    (twistMap φ (LinearMap.lsmul _ N' s)) (twistMap φ (LinearMap.lsmul _ N'' s))
    (twistMap_smul φ _) (twistMap_op_smul φ _) (twistMap_smul φ _) (twistMap_op_smul φ _)
    (twistMap_smul φ _) (twistMap_op_smul φ _) (LinearMap.ext fun y ↦ (i.map_smul s y).symm)
    (LinearMap.ext fun y ↦ (p.map_smul s y).symm) n) x).symm

private theorem conn_algMap [Module.Flat k B] (n : ℕ)
    (x : hochschildHomology k A (Twist φ N'') (n + 1)) :
    conn (AlgHom.id k B) hi hip hp n (algMap φ N'' (n + 1) x) =
      algMap φ N n (conn φ hi hip hp n x) :=
  (LinearMap.congr_fun (hochschildHomologyδ_naturality (shortExact φ hi hip hp)
    (shortExact (AlgHom.id k B) hi hip hp) φ (twistId φ N) (twistId φ N') (twistId φ N'')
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
for the quotient `N''` of `N'` by `N`, if the homology of `N'` vanishes in degree `n + 1`. -/
private theorem isEquivUpTo_succ [Module.Flat k A] [Module.Flat k B] {n : ℕ}
    {i : N →ₗ[B ⊗[k] B] N'} {p : N' →ₗ[B ⊗[k] B] N''}
    (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p)
    (hA : Limits.IsZero (hochschildHomology k A (Twist φ N') (n + 1)))
    (hB : Limits.IsZero (hochschildHomology k B (Twist (AlgHom.id k B) N') (n + 1)))
    (h : IsEquivUpTo φ n N) (h' : IsEquivUpTo φ n N') :
    IsEquivUpTo φ (n + 1) N'' := by
  have injA := conn_injective hi hip hp hA
  have injB := conn_injective hi hip hp hB
  constructor
  · intro y
    obtain ⟨s, hs, x', hx'⟩ := h.1 (conn (AlgHom.id k B) hi hip hp n y)
    obtain ⟨t, ht, htx⟩ := h'.2 (coeffMap φ i n x') (by
      rw [algMap_coeffMap, hx', coeffMap_act, (coeffMap_eq_zero_iff hi hip hp n _).2 ⟨y, rfl⟩,
        map_zero])
    rw [← coeffMap_act] at htx
    obtain ⟨x, hx⟩ := (coeffMap_eq_zero_iff hi hip hp n _).1 htx
    refine ⟨t * s, by rw [map_mul, ht, hs, one_mul], x, injB ?_⟩
    rw [conn_algMap, conn_act, act_mul, ← hx', hx]
    exact algMap_coeffMap φ _ n x'
  · intro x hx
    obtain ⟨s, hs, hsx⟩ := h.2 (conn φ hi hip hp n x) (by rw [← conn_algMap, hx, map_zero])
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
      (by rw [HomologicalComplex.shape _ _ _ (by simp)]; rfl)
    refine ⟨1, map_one _, (hochschildChainComplex k A (Twist φ N)).homologyπ 0 w, ?_⟩
    rw [act_one]
    refine (hochschildHomologyMap_homologyπ _ _ _ _ _ _).trans
      (congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_))
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    refine (congrArg _ (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)).trans <|
      (LinearMap.congr_fun (hochschildChainComplexMap_f_hom φ (twistId φ N) _ _ 0) _).trans
      ((hochschildChainsZeroEquiv k B (Twist (AlgHom.id k B) N)).injective ?_)
    exact (hochschildChainsZeroEquiv_hochschildChainsMap φ (twistId φ N) _).trans
      (congrArg (twistId φ N) (LinearEquiv.apply_symm_apply _ m))
  · intro x hx
    obtain ⟨z, rfl⟩ := (hochschildChainComplex k A (Twist φ N)).moduleCat_homologyπ_surjective 0 x
    obtain ⟨s, hs, hsz⟩ := exists_smul_mem_bimoduleCommutator φ hφ
      ((hochschildHomologyMap_homologyπ_zero_eq_zero_iff ..).1 hx)
    exact ⟨s, hs, (hochschildHomologyMap_homologyπ_zero_eq_zero_iff ..).2 hsz⟩

private theorem isEquivUpTo (hflat : φ.toRingHom.Flat) [Module.Flat k A] [Module.Flat k B]
    (hφ : IsPureDiagonal φ) (n : ℕ) (N : Type u) [AddCommGroup N] [Module (B ⊗[k] B) N] [Module k N]
    [IsScalarTower k (B ⊗[k] B) N] : IsEquivUpTo φ n N := by
  induction n generalizing N with
  | zero => exact isEquivUpTo_zero φ hφ
  | succ n ih =>
    let p : (N →₀ B ⊗[k] B) →ₗ[B ⊗[k] B] N := Finsupp.linearCombination _ id
    have := balancedFlat_twist φ (N →₀ B ⊗[k] B) hflat
    have := balancedFlat_twist (AlgHom.id k B) (N →₀ B ⊗[k] B)
      (.of_bijective Function.bijective_id)
    exact isEquivUpTo_succ φ (N := LinearMap.ker p) (p := p)
      (LinearMap.ker p).injective_subtype (LinearMap.exact_subtype_ker_map p)
      (Finsupp.linearCombination_id_surjective _ N)
      (isZero_hochschildHomology_succ_of_balancedFlat n)
      (isZero_hochschildHomology_succ_of_balancedFlat n) (ih _) (ih _)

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

-- Through the multiplication, `b ⊗ 1` and `1 ⊗ b` both act on `N` as `b`.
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
  have := balancedFlat_twist (AlgHom.id k B) B (.of_bijective Function.bijective_id)
  have := ModuleCat.subsingleton_of_isZero
    (isZero_hochschildHomology_succ_of_balancedFlat (k := k) (A := B)
      (M := Twist (AlgHom.id k B) B) n)
  have := (hochschildHomologyMap_toTwist_bijective (k := k) (B := B) (N := B)
    (n + 1)).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- Let `A → B` be weakly étale, for instance étale, and let `A` be flat over `k`. For a symmetric
`B`-bimodule `N`, and an `A`-bimodule `M` identified with `N` by a bijective map `f` that
intertwines the actions through `A → B`, the map `HHₙ(A, M) → HHₙ(B, N)` induced by `A → B` and `f`
is bijective. In particular `HHₙ(A, N) → HHₙ(B, N)` is bijective. -/
theorem hochschildHomologyMap_bijective_of_weaklyEtale [Algebra A B] [IsScalarTower k A B]
    [Algebra.WeaklyEtale A B] [Module.Flat k A] {M : Type u} [AddCommGroup M] [Module k M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] (f : M →ₗ[k] N) (hf : Function.Bijective f)
    (hl : ∀ (a : A) (m : M), f (a • m) = IsScalarTower.toAlgHom k A B a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (IsScalarTower.toAlgHom k A B a) • f m) (n : ℕ) :
    Function.Bijective (hochschildHomologyMap (IsScalarTower.toAlgHom k A B) f hl hr n) := by
  let φ := IsScalarTower.toAlgHom k A B
  have : Module.Flat k B := .trans k A B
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
