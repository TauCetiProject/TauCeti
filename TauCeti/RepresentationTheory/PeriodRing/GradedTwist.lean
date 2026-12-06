/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Basic

import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Weight vectors in character-twisted semilinear direct sums

This file develops the abstract weight-extraction step for Hodge–Tate decompositions: given a
semilinear `G`-action on a graded tensor product `⨁ a : ℤ, K ⊗[F] V a` where `g : G` acts on the
`a`-th summand by `c ⊗ₜ v ↦ ((χ g ^ (-a) : Fˣ) • g • c) ⊗ₜ v`, the Tate–Sen invariants property
recovers each graded piece `V h` directly from the `G`-module structure. In the motivating
p-adic Hodge theory instance (`K = ℂ_p`, `F = ℚ_p`, `G = Gal(K̄/K)`, `χ` the cyclotomic character),
this extracts the `h`-th Hodge–Tate summand from `ℂ_p ⊗_{ℚ_p} H^n_ét`.

Here `K(r)` denotes `K` equipped with the `r`-twisted `G`-action `c ↦ (χ g ^ r : Fˣ) • g • c`.
A vector `w : ⨁ a : ℤ, K ⊗[F] V a` is called a **weight-`h` vector** (following the negative
exponent convention of Hodge–Tate weights) if
`twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w` for all `g : G`.

When each `V a` is free over `F` and `K` satisfies `K ^ G ⊆ F` and `K(r) ^ G = 0` for `r ≠ 0`,
we establish:
* `TauCeti.forall_twistedDirectSumRep_eq_iff`: a vector `w` has weight `h` if and only if
  `w = DirectSum.of _ h (1 ⊗ₜ[F] v)` for some `v : V h`.
* `TauCeti.span_twistedDirectSumRep_weight_eq_range_lof`: the `K`-span of the weight-`h` vectors
  equals the `h`-th summand `LinearMap.range (DirectSum.lof K ℤ (fun a ↦ K ⊗[F] V a) h)`.
* `TauCeti.eq_zero_of_forall_twistedDirectSumRep_eq_of_subsingleton`: if `V h` is a subsingleton,
  every weight-`h` vector is zero.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), Cor. 1.8.
* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.
-/

public section

open TensorProduct DirectSum

namespace TauCeti

section CommSemiring

variable {G F K : Type*} [Monoid G] [CommSemiring F] [CommSemiring K] [Algebra F K]
  [MulSemiringAction G K] [SMulCommClass G F K]

/-- On `K ⊗[F] W`, the `F`-linear period action of `g : G` twisted by `(χ g) ^ (-a)`:
`c ⊗ₜ v ↦ ((χ g ^ (-a) : Fˣ) • g • c) ⊗ₜ v`. -/
noncomputable def twistedTensorHom (χ : G →* Fˣ) (a : ℤ) {W : Type*} [AddCommMonoid W]
    [Module F W] (g : G) : K ⊗[F] W →ₗ[F] K ⊗[F] W :=
  Representation.periodRepresentation K (V := W)
    { toFun := fun g ↦ (χ g ^ (-a) : Fˣ) • LinearMap.id
      map_one' := by ext v; simp
      map_mul' := fun g₁ g₂ ↦ by
        ext v; simp [map_mul, mul_zpow, mul_smul, smul_comm ((χ g₂ ^ a)⁻¹ : Fˣ)] } g

@[simp]
theorem twistedTensorHom_tmul (χ : G →* Fˣ) (a : ℤ) {W : Type*} [AddCommMonoid W] [Module F W]
    (g : G) (c : K) (v : W) :
    twistedTensorHom χ a g (c ⊗ₜ[F] v) = ((χ g ^ (-a) : Fˣ) • g • c) ⊗ₜ[F] v := by
  simp [twistedTensorHom, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Coordinates of `twistedTensorHom χ a g t` in a base-changed `F`-basis of `W`. -/
theorem baseChange_repr_twistedTensorHom (χ : G →* Fˣ) (a : ℤ) {W ι : Type*} [AddCommMonoid W]
    [Module F W] (b : Module.Basis ι F W) (g : G) (t : K ⊗[F] W) (s : ι) :
    (b.baseChange K).repr (twistedTensorHom χ a g t) s =
      (χ g ^ (-a) : Fˣ) • g • (b.baseChange K).repr t s := by
  induction t using TensorProduct.inductionOn with
  | tmul c v =>
    rw [twistedTensorHom_tmul, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul,
      smul_comm (b.repr v s), ← smul_comm g]
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂, smul_add]

variable (χ : G →* Fˣ) (V : ℤ → Type*) [∀ a, AddCommMonoid (V a)] [∀ a, Module F (V a)]

/-- The `F`-linear representation of `G` on `⨁ a : ℤ, K ⊗[F] V a` acting on the `a`-th summand by
`twistedTensorHom χ a`. -/
noncomputable def twistedDirectSumRep : Representation F G (⨁ a : ℤ, K ⊗[F] V a) where
  toFun g := DirectSum.lmap fun a ↦ twistedTensorHom χ a g
  map_one' := by ext a c v; simp [twistedTensorHom_tmul]
  map_mul' g₁ g₂ := by
    ext a c v
    simp [twistedTensorHom_tmul, map_mul, mul_zpow, mul_smul, smul_comm (g₁ : G),
      smul_comm ((χ g₂ ^ a)⁻¹ : Fˣ)]

@[simp]
theorem twistedDirectSumRep_lof (g : G) (a : ℤ) (t : K ⊗[F] V a) :
    twistedDirectSumRep χ V g (DirectSum.lof F ℤ (fun i ↦ K ⊗[F] V i) a t) =
      DirectSum.lof F ℤ (fun i ↦ K ⊗[F] V i) a (twistedTensorHom χ a g t) := by
  simp [twistedDirectSumRep]

@[simp]
theorem twistedDirectSumRep_apply (g : G) (w : ⨁ a : ℤ, K ⊗[F] V a) (a : ℤ) :
    (twistedDirectSumRep χ V g w) a = twistedTensorHom χ a g (w a) := by
  simp [twistedDirectSumRep]

/-- Coordinates of a weight-`h` vector (`twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w`) in a
base-changed `F`-basis of `V a` are invariant under the `(h - a)`-twisted `G`-action. -/
theorem baseChange_repr_smul_eq_of_twistedDirectSumRep_eq {h : ℤ} {w : ⨁ a : ℤ, K ⊗[F] V a}
    (hw : ∀ g : G, twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w)
    (a : ℤ) {ι : Type*} (b : Module.Basis ι F (V a)) (s : ι) (g : G) :
    (χ g ^ (h - a) : Fˣ) • g • (b.baseChange K).repr (w a) s = (b.baseChange K).repr (w a) s := by
  have hwa : twistedTensorHom χ a g (w a) = ((χ g ^ (-h) : Fˣ) : F) • w a := by
    simpa [Units.smul_def, DirectSum.smul_apply] using
      congrArg (fun x : ⨁ a : ℤ, K ⊗[F] V a ↦ x a) (hw g)
  have heq := congrArg (fun t ↦ (b.baseChange K).repr.toLinearMap t s) hwa
  rw [LinearMap.map_smul_of_tower, LinearEquiv.coe_toLinearMap,
    baseChange_repr_twistedTensorHom] at heq
  have hmul := congrArg (fun x : K ↦ (χ g ^ h : Fˣ) • x) heq
  simpa [Units.smul_def, ← mul_smul, ← Units.val_mul, zpow_sub, div_eq_mul_inv] using hmul

end CommSemiring

section Free

variable {G F K : Type*} [Monoid G] [CommSemiring F] [CommSemiring K] [Algebra F K]
  [MulSemiringAction G K] [SMulCommClass G F K]
  (χ : G →* Fˣ) (V : ℤ → Type*) [∀ a, AddCommMonoid (V a)] [∀ a, Module F (V a)]
  [∀ a, Module.Free F (V a)]

/-- Under the Tate–Sen invariants hypotheses (`K ^ G ⊆ F` and `K(r) ^ G = 0` for `r ≠ 0`), a vector
`w : ⨁ a : ℤ, K ⊗[F] V a` has weight `h` (`twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w`
for all `g`) if and only if `w = DirectSum.of _ h (1 ⊗ₜ[F] v)` for some `v : V h`. -/
theorem forall_twistedDirectSumRep_eq_iff
    (hinv0 : ∀ c : K, (∀ g : G, g • c = c) → c ∈ Set.range (algebraMap F K))
    (hinv : ∀ r : ℤ, r ≠ 0 → ∀ c : K, (∀ g : G, (χ g ^ r : Fˣ) • g • c = c) → c = 0)
    (h : ℤ) (w : ⨁ a : ℤ, K ⊗[F] V a) :
    (∀ g : G, twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w) ↔
      ∃ v : V h, w = DirectSum.of (fun a ↦ K ⊗[F] V a) h ((1 : K) ⊗ₜ[F] v) := by
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv⟩ g ↦ ?_⟩
  · have hzero : ∀ a : ℤ, a ≠ h → w a = 0 := fun a ha ↦ by
      have b := Module.Free.chooseBasis F (V a)
      apply (b.baseChange K).repr.injective; ext s
      simpa using hinv (h - a) (sub_ne_zero.mpr ha.symm) _
        (baseChange_repr_smul_eq_of_twistedDirectSumRep_eq χ V hw a b s)
    have bh := Module.Free.chooseBasis F (V h)
    choose f hf using fun s ↦ hinv0 _ (by simpa using
      baseChange_repr_smul_eq_of_twistedDirectSumRep_eq χ V hw h bh s)
    refine ⟨∑ s ∈ ((bh.baseChange K).repr (w h)).support, f s • bh s, ?_⟩
    ext a
    by_cases hah : a = h
    · subst hah
      apply (bh.baseChange K).repr.injective; ext s
      simp [DirectSum.of_eq_same, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
        Module.Basis.baseChange_repr_tmul, Finsupp.single_apply, Algebra.smul_def, hf]
    · rw [hzero a hah, DirectSum.of_eq_of_ne _ _ _ hah]
  · subst hv
    simp [← DirectSum.lof_eq_of F, twistedTensorHom_tmul, Units.smul_def,
      ← TensorProduct.smul_tmul']

/-- The `K`-span of the weight-`h` vectors (`twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w`)
in `⨁ a : ℤ, K ⊗[F] V a` equals the `h`-th summand. -/
theorem span_twistedDirectSumRep_weight_eq_range_lof
    (hinv0 : ∀ c : K, (∀ g : G, g • c = c) → c ∈ Set.range (algebraMap F K))
    (hinv : ∀ r : ℤ, r ≠ 0 → ∀ c : K, (∀ g : G, (χ g ^ r : Fˣ) • g • c = c) → c = 0) (h : ℤ) :
    Submodule.span K {w : ⨁ a : ℤ, K ⊗[F] V a |
        ∀ g : G, twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w} =
      LinearMap.range (DirectSum.lof K ℤ (fun a ↦ K ⊗[F] V a) h) := by
  refine le_antisymm (Submodule.span_le.mpr fun w hw ↦ ?_) ?_
  · obtain ⟨v, rfl⟩ := (forall_twistedDirectSumRep_eq_iff χ V hinv0 hinv h w).mp hw
    exact ⟨(1 : K) ⊗ₜ[F] v, rfl⟩
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul c v =>
      have hmem : DirectSum.lof K ℤ (fun a ↦ K ⊗[F] V a) h ((1 : K) ⊗ₜ[F] v) ∈
          Submodule.span K {w : ⨁ a : ℤ, K ⊗[F] V a |
            ∀ g : G, twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w} :=
        Submodule.subset_span ((forall_twistedDirectSumRep_eq_iff χ V hinv0 hinv h _).mpr ⟨v, rfl⟩)
      simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        Submodule.smul_mem _ c hmem
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add]; exact Submodule.add_mem _ h₁ h₂

/-- If `V h` is a subsingleton, then every weight-`h` vector in `⨁ a : ℤ, K ⊗[F] V a` is zero. -/
theorem eq_zero_of_forall_twistedDirectSumRep_eq_of_subsingleton
    (hinv0 : ∀ c : K, (∀ g : G, g • c = c) → c ∈ Set.range (algebraMap F K))
    (hinv : ∀ r : ℤ, r ≠ 0 → ∀ c : K, (∀ g : G, (χ g ^ r : Fˣ) • g • c = c) → c = 0)
    (h : ℤ) [Subsingleton (V h)] {w : ⨁ a : ℤ, K ⊗[F] V a}
    (hw : ∀ g : G, twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w) : w = 0 := by
  obtain ⟨v, rfl⟩ := (forall_twistedDirectSumRep_eq_iff χ V hinv0 hinv h w).mp hw
  rw [Subsingleton.elim v 0, TensorProduct.tmul_zero, map_zero]

end Free

end TauCeti
