/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Dwork descent for framed period matrices and uniform denominator bounds

Given a `G`-invariant period matrix `U` over `B`, a frame `(Q, L, Z)` over `A₀` with
`Q * L = τ • 1` and `U * Z = E • Q`, and a `G`-invariant radius-lemma factorization
`Z.map φ = C * V` (`V ∈ GL_κ(A)`), Dwork's trick produces integral matrices
`W = (E • Q).map α * V⁻¹` and `W' = V * L.map α` over `A` with `W.map ι = U.map φ * C`,
`W * W' = α (E * τ) • 1`, and `G`-invariant columns. Such a factorization places every
`a ⊗ₜ t` in the `A`-span of `G`-invariants of `A ⊗[R] T`, yielding a uniform denominator
`α (E * τ) ^ h` across height-`h` framed representations and surjectivity of
`Representation.periodComparison` once the denominator becomes a unit.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006), 459–496.
* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), 507–562.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Limit/CrystallineLimit.lean` (`New.Period.periodTensorMap_injective`,
  `New.Lift.uniform_period_bound`).
-/

public section

open Matrix Module Submodule TensorProduct
open scoped TensorProduct

namespace Representation

/-- For a flat `R`-module `T` and an injective `G`-equivariant `f : A →ₐ[R] B`, an element of
`A ⊗[R] T` is `G`-invariant iff its image in `B ⊗[R] T` is `G`-invariant. -/
theorem invariant_iff_rTensor_invariant {R G A B T : Type*} [CommRing R] [Monoid G]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [MulSemiringAction G A]
    [MulSemiringAction G B] [SMulCommClass G R A] [SMulCommClass G R B] [AddCommGroup T]
    [Module R T] [Module.Flat R T] (ρ : Representation R G T) (f : A →ₐ[R] B)
    (hinj : Function.Injective f) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) (x : A ⊗[R] T) :
    (∀ g : G, TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g) x = x) ↔
      ∀ g : G, TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)
        (f.toLinearMap.rTensor T x) = f.toLinearMap.rTensor T x := by
  have hcomm (g : G) (y : A ⊗[R] T) :
      TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)
          (f.toLinearMap.rTensor T y) =
        f.toLinearMap.rTensor T
          (TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g) y) :=
    TensorProduct.inductionOn y (fun _ _ ↦ by simp [hf]) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
  have hmap := Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hinj (M := T)
  exact ⟨fun hx g ↦ by rw [hcomm, hx g], fun hx g ↦ hmap (by rw [← hcomm, hx g])⟩

/-- If `W * W' = a • 1` over `A` has `G`-invariant columns, then `a ⊗ₜ t` lies in the `A`-span
of the `G`-invariants of `A ⊗[R] T`. -/
theorem tmul_mem_span_invariant_of_mul_eq_smul_one {R G A T κ : Type*} [CommRing R] [Monoid G]
    [CommRing A] [Algebra R A] [MulSemiringAction G A] [SMulCommClass G R A] [AddCommGroup T]
    [Module R T] [Fintype κ] [DecidableEq κ] (ρ : Representation R G T) (e : Basis κ R T) {a : A}
    {W W' : Matrix κ κ A} (hW : W * W' = a • 1)
    (hinv : ∀ g : G,
      (LinearMap.toMatrix e e (ρ g)).map (algebraMap R A) * W.map (fun x : A ↦ g • x) = W)
    (t : T) :
    a ⊗ₜ[R] t ∈ Submodule.span A {x : A ⊗[R] T | ∀ g : G,
      TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g) x = x} := by
  let b : Basis κ A (A ⊗[R] T) := e.baseChange A
  let c : κ → A := W' *ᵥ fun j ↦ algebraMap R A (e.repr t j)
  have hcomb : a ⊗ₜ[R] t = ∑ k, c k • ∑ i, W i k • b i := by
    calc a ⊗ₜ[R] t
      _ = ∑ i, (a * algebraMap R A (e.repr t i)) • b i := by
          conv_lhs => rw [← e.sum_repr t]
          rw [tmul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← smul_tmul, Algebra.smul_def, mul_comm]; simp [b, smul_tmul']
      _ = ∑ i, ∑ k, (W i k * c k) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := congrFun (congrArg (· *ᵥ fun j ↦ algebraMap R A (e.repr t j)) hW) i
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
            ← Matrix.mulVec_mulVec] at hi
          rw [← hi, Matrix.mulVec, dotProduct, Finset.sum_smul]
      _ = ∑ k, c k • ∑ i, W i k • b i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
  rw [hcomb]
  refine Submodule.sum_smul_mem _ _ fun k _ ↦ Submodule.subset_span fun g ↦ ?_
  rw [map_sum]
  have hterm (i : κ) : TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g)
      (W i k • b i) =
      ∑ j, (algebraMap R A (LinearMap.toMatrix e e (ρ g) j i) * (g • W i k)) • b j := by
    have hbi : b i = (1 : A) ⊗ₜ[R] e i := by simp [b]
    rw [hbi, smul_tmul', smul_eq_mul, mul_one, TensorProduct.map_tmul]
    simp only [AlgHom.toLinearMap_apply, MulSemiringAction.toAlgHom_apply]
    rw [← e.sum_repr (ρ g (e i)), tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_tmul, Algebra.smul_def]; simp [b, smul_tmul', LinearMap.toMatrix_apply]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  simpa [Matrix.mul_apply] using congrArg (· • b j) (congrFun (congrFun (hinv g) j) k)

/-- Over a field `F`, if `W * W' = a • 1` has `G`-invariant columns over `A` and a `G`-equivariant
`f : A →ₐ[F] B` sends `a` to a unit, then `ρ.periodComparison B E` is surjective. -/
theorem periodComparison_surjective_of_mul_eq_smul_one {F E G A B V κ : Type*} [Field F]
    [CommSemiring E] [Monoid G] [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    [Algebra E B] [SMulCommClass F E B] [MulSemiringAction G A] [MulSemiringAction G B]
    [SMulCommClass G F B] [SMulCommClass G E B] [AddCommGroup V] [Module F V] [Fintype κ]
    [DecidableEq κ] (ρ : Representation F G V) (e : Basis κ F V) (f : A →ₐ[F] B)
    (hf : ∀ (g : G) (x : A), f (g • x) = g • f x) {a : A} {W W' : Matrix κ κ A}
    (hW : W * W' = a • 1)
    (hinv : ∀ g : G,
      (LinearMap.toMatrix e e (ρ g)).map (algebraMap F A) * W.map (fun x : A ↦ g • x) = W)
    (ha : IsUnit (f a)) : Function.Surjective (ρ.periodComparison B E) := by
  obtain ⟨u, hu⟩ := ha
  refine ρ.periodComparison_surjective_of_one_tmul_mem_range fun v ↦ ?_
  have hW_B : W.map f * W'.map f = f a • 1 := by
    rw [← Matrix.map_mul, hW, Matrix.map_smul' (hf := map_mul f),
      Matrix.map_one f (map_zero f) (map_one f)]
  have hinv_B (g : G) :
      (LinearMap.toMatrix e e (ρ g)).map (algebraMap F B) * (W.map f).map (fun y : B ↦ g • y) =
        W.map f := by
    have h1 := congrArg (Matrix.map · f) (hinv g)
    rw [Matrix.map_mul, Matrix.map_map, Matrix.map_map] at h1
    convert h1 using 2 <;> (ext i j; simp [hf])
  have hmem : (1 : B) ⊗ₜ[F] v ∈ Submodule.span B {x : B ⊗[F] V | ∀ g : G,
      TensorProduct.map (MulSemiringAction.toAlgHom F B g).toLinearMap (ρ g) x = x} := by
    have h := Submodule.smul_mem _ (u⁻¹ : Bˣ).val
      (tmul_mem_span_invariant_of_mul_eq_smul_one ρ e hW_B hinv_B v)
    simpa [← hu, smul_tmul', smul_eq_mul] using h
  refine Submodule.span_le.mpr (fun x hx ↦ ?_) hmem
  have hact (g : G) : ρ.periodAction B g x = x := by
    have heq : ρ.periodAction B g x =
        TensorProduct.map (MulSemiringAction.toAlgHom F B g).toLinearMap (ρ g) x :=
      TensorProduct.inductionOn x (fun _ _ ↦ by simp) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
    exact heq.trans (hx g)
  exact ⟨1 ⊗ₜ ⟨x, (ρ.mem_periodInvariants_iff).mpr hact⟩, by simp⟩

end Representation

namespace TauCeti

/-- **Dwork's trick for framed period matrices.** From a `G`-invariant period matrix `U` over `B`,
a frame `(Q, L, Z)` with `Q * L = τ • 1` and `U * Z = E • Q`, and a `G`-invariant factorization
`Z.map φ = C * V` (`V ∈ GL_κ(A)`), `W = (E • Q).map α * V⁻¹` and `W' = V * L.map α` satisfy
`W.map ι = U.map φ * C`, `W * W' = α (E * τ) • 1`, and `G`-invariance over `A`. -/
theorem dwork_framed_descent {R G A₀ A B κ : Type*} [CommRing R] [Monoid G] [CommRing A₀]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [MulSemiringAction G A]
    [MulSemiringAction G B] [Fintype κ] [DecidableEq κ] (ι₀ : A₀ →+* A) (ι : A →ₐ[R] B)
    (hinj : Function.Injective ι) (hιG : ∀ (g : G) (a : A), ι (g • a) = g • ι a)
    (φ : B →+* B) (hφR : ∀ r : R, φ (algebraMap R B r) = algebraMap R B r)
    (hφG : ∀ (g : G) (b : B), φ (g • b) = g • φ b)
    (α : A₀ →+* A) (hφα : ι.toRingHom.comp α = φ.comp (ι.toRingHom.comp ι₀))
    {M : G → Matrix κ κ R} {U Z C : Matrix κ κ B} {Q L : Matrix κ κ A₀}
    {V : (Matrix κ κ A)ˣ} {E τ : A₀} (hQL : Q * L = τ • 1)
    (hUZ : U * Z = ι (ι₀ E) • Q.map (ι.toRingHom.comp ι₀))
    (hZ : Z.map φ = C * (V : Matrix κ κ A).map ι)
    (hU : ∀ g : G, (M g).map (algebraMap R B) * U.map (fun x : B ↦ g • x) = U)
    (hC : ∀ g : G, C.map (fun x : B ↦ g • x) = C) :
    let W : Matrix κ κ A := (E • Q).map α * (V⁻¹ : (Matrix κ κ A)ˣ).val
    let W' : Matrix κ κ A := (V : Matrix κ κ A) * L.map α
    W.map ι = U.map φ * C ∧ W * W' = α (E * τ) • 1 ∧
      ∀ g : G, (M g).map (algebraMap R A) * W.map (fun x : A ↦ g • x) = W := by
  intro W W'
  have hmulV : ((E • Q).map α).map ι = U.map φ * C * (V : Matrix κ κ A).map ι := by
    rw [mul_assoc, ← hZ, ← Matrix.map_mul, hUZ]; ext i j
    have hcomp : ∀ x : A₀, ι (α x) = φ (ι (ι₀ x)) := fun x ↦ RingHom.congr_fun hφα x
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hcomp]
  have hmap : W.map ι = U.map φ * C := by
    rw [Matrix.map_mul, hmulV, mul_assoc, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one ι (map_zero ι) (map_one ι), mul_one]
  refine ⟨hmap, ?_, fun g ↦ ?_⟩
  · calc W * W'
      _ = α E • (Q * L).map α := by
          simp only [W, W', Matrix.map_smul' (hf := map_mul α), Matrix.smul_mul, mul_assoc]
          rw [← mul_assoc (V⁻¹ : (Matrix κ κ A)ˣ).val, Units.inv_mul, one_mul, ← Matrix.map_mul]
      _ = α (E * τ) • 1 := by
          rw [hQL, Matrix.map_smul' (hf := map_mul α), Matrix.map_one α (map_zero α) (map_one α),
            smul_smul, map_mul]
  · refine Matrix.map_injective hinj ?_; dsimp only
    have hmap_g : (W.map (fun x : A ↦ g • x)).map ι = (U.map (fun x : B ↦ g • x)).map φ * C := by
      have h1 : (W.map (fun x : A ↦ g • x)).map ι =
          (W.map ι).map (MulSemiringAction.toRingHom G B g) := by ext i j; simp [hιG]
      have hCg : C.map (MulSemiringAction.toRingHom G B g) = C := hC g
      rw [h1, hmap, Matrix.map_mul, hCg]; congr 1; ext i j; simp [hφG]
    rw [Matrix.map_mul, hmap_g, hmap, ← mul_assoc]; congr 1
    have hUg := congrArg (Matrix.map · φ) (hU g); rw [Matrix.map_mul] at hUg
    convert hUg using 2; ext i j; simp [hφR]

end TauCeti

namespace Representation

/-- **Uniform period bound for height-`h` framed representations.** The single denominator
`a = α (E * τ) ^ h ∈ A` gives both invariant-span membership and integral invariant-column
matrices for every finite free `R`-representation `ρ` admitting a height-`h` framed period matrix
and a `G`-invariant radius-lemma factorization. -/
theorem uniform_period_bound_of_framed_descent {R G A₀ A B : Type*} [CommRing R] [Monoid G]
    [CommRing A₀] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [MulSemiringAction G A] [MulSemiringAction G B] [SMulCommClass G R A]
    (ι₀ : A₀ →+* A) (ι : A →ₐ[R] B) (hinj : Function.Injective ι)
    (hιG : ∀ (g : G) (a : A), ι (g • a) = g • ι a) (φ : B →+* B)
    (hφR : ∀ r : R, φ (algebraMap R B r) = algebraMap R B r)
    (hφG : ∀ (g : G) (b : B), φ (g • b) = g • φ b) (α : A₀ →+* A)
    (hφα : ι.toRingHom.comp α = φ.comp (ι.toRingHom.comp ι₀)) (E τ : A₀) (h : ℕ)
    {T κ : Type*} [AddCommGroup T] [Module R T] [Fintype κ] [DecidableEq κ]
    (e : Basis κ R T) (ρ : Representation R G T)
    {U Z C : Matrix κ κ B} {Q L : Matrix κ κ A₀} {V : (Matrix κ κ A)ˣ}
    (hQL : Q * L = τ ^ h • 1)
    (hUZ : U * Z = ι (ι₀ (E ^ h)) • Q.map (ι.toRingHom.comp ι₀))
    (hZ : Z.map φ = C * (V : Matrix κ κ A).map ι)
    (hU : ∀ g : G,
      (LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * U.map (fun x : B ↦ g • x) = U)
    (hC : ∀ g : G, C.map (fun x : B ↦ g • x) = C) :
    let a : A := α (E * τ) ^ h
    (∀ t : T, a ⊗ₜ[R] t ∈ Submodule.span A {x : A ⊗[R] T | ∀ g : G,
      TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g) x = x}) ∧
      ∃ W W' : Matrix κ κ A, W * W' = a • 1 ∧
        ∀ g : G,
          (LinearMap.toMatrix e e (ρ g)).map (algebraMap R A) * W.map (fun x : A ↦ g • x) = W := by
  obtain ⟨_, hmul, hinv⟩ := TauCeti.dwork_framed_descent ι₀ ι hinj hιG φ hφR hφG α hφα
    hQL hUZ hZ hU hC
  have hmul' : ((E ^ h • Q).map α * (V⁻¹ : (Matrix κ κ A)ˣ).val) *
      ((V : Matrix κ κ A) * L.map α) = α (E * τ) ^ h • 1 := by simpa [mul_pow, map_pow] using hmul
  exact ⟨fun t ↦ tmul_mem_span_invariant_of_mul_eq_smul_one ρ e hmul' hinv t, _, _, hmul', hinv⟩

end Representation
