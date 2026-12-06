/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Weight vectors in character-twisted semilinear direct sums

Let `K` be a commutative `F`-algebra with a monoid `G` acting on `K` by `F`-algebra endomorphisms,
let `χ : G →* Fˣ` be a character, and let `V : ℤ → Type*` be a family of `F`-modules. On
`⨁ a : ℤ, K ⊗[F] V a`, each `g : G` acts `F`-linearly on the `a`-th summand by
`c ⊗ₜ v ↦ ((χ g ^ (-a) : Fˣ) • g • c) ⊗ₜ v` (`TauCeti.twistedDirectSumRep`).

When `F` is a field and `K` satisfies the Tate–Sen invariants property (`K ^ G ⊆ F` and
`K(r) ^ G = 0` for `r ≠ 0`), we establish:
* `TauCeti.forall_twistedDirectSumRep_eq_iff`: weight-`h` vectors are precisely `of _ h (1 ⊗ₜ v)`.
* `TauCeti.span_twistedDirectSumRep_weight_eq_range_lof`: their `K`-span is the `h`-th summand.
* `TauCeti.eq_zero_of_forall_twistedDirectSumRep_eq_of_subsingleton`: if `V h` is a subsingleton,
  every weight-`h` vector is zero.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), Cor. 1.8.
* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.
-/

public section

open TensorProduct DirectSum

namespace TauCeti

section CommRing

variable {G F K : Type*} [Monoid G] [CommRing F] [CommRing K] [Algebra F K]
  [MulSemiringAction G K] [SMulCommClass G F K]

/-- On `K ⊗[F] W`, the `F`-linear action of `g : G` twisted by `(χ g) ^ (-a)`. -/
noncomputable def twistedTensorHom (χ : G →* Fˣ) (a : ℤ) {W : Type*} [AddCommGroup W]
    [Module F W] (g : G) : K ⊗[F] W →ₗ[F] K ⊗[F] W :=
  TensorProduct.map
    (((χ g ^ (-a) : Fˣ) • LinearMap.id (R := F) (M := K)).comp
      (MulSemiringAction.toAlgHom F K g).toLinearMap)
    LinearMap.id

@[simp]
theorem twistedTensorHom_tmul (χ : G →* Fˣ) (a : ℤ) {W : Type*} [AddCommGroup W] [Module F W]
    (g : G) (c : K) (v : W) :
    twistedTensorHom χ a g (c ⊗ₜ[F] v) = ((χ g ^ (-a) : Fˣ) • g • c) ⊗ₜ[F] v := by
  simp [twistedTensorHom]

/-- Coordinates of `twistedTensorHom χ a g t` in a base-changed `F`-basis of `W`. -/
theorem baseChange_repr_twistedTensorHom (χ : G →* Fˣ) (a : ℤ) {W ι : Type*} [AddCommGroup W]
    [Module F W] (b : Module.Basis ι F W) (g : G) (t : K ⊗[F] W) (s : ι) :
    (b.baseChange K).repr (twistedTensorHom χ a g t) s =
      (χ g ^ (-a) : Fˣ) • g • (b.baseChange K).repr t s := by
  refine TensorProduct.inductionOn t (fun c v ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by simp [h₁, h₂, smul_add])
  have hv : v = ∑ i ∈ (b.repr v).support, (b.repr v i) • b i := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr v).symm
  rw [hv, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
  simp only [← Finsupp.applyAddHom_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htmul : ∀ k : K, (b.baseChange K).repr (k ⊗ₜ[F] b i) s = k • Finsupp.single i (1 : K) s := by
    intro k
    conv_lhs => rw [← mul_one k, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      ← b.baseChange_apply K i, LinearEquiv.map_smul, (b.baseChange K).repr_self i,
      Finsupp.coe_smul, Pi.smul_apply]
  simp only [Finsupp.applyAddHom_apply]
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', twistedTensorHom_tmul, htmul, htmul]
  by_cases his : i = s
  · subst his; simp [Algebra.smul_def, Units.smul_def]
  · simp [Finsupp.single_eq_of_ne (Ne.symm his)]

variable (χ : G →* Fˣ) (V : ℤ → Type*) [∀ a, AddCommGroup (V a)] [∀ a, Module F (V a)]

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

/-- Coordinates of a weight-`h` vector in a base-changed `F`-basis of `V a` are invariant under
the `(h - a)`-twisted `G`-action. -/
theorem baseChange_repr_smul_eq_of_twistedDirectSumRep_eq {h : ℤ} {w : ⨁ a : ℤ, K ⊗[F] V a}
    (hw : ∀ g : G, twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w)
    (a : ℤ) {ι : Type*} (b : Module.Basis ι F (V a)) (s : ι) (g : G) :
    (χ g ^ (h - a) : Fˣ) • g • (b.baseChange K).repr (w a) s = (b.baseChange K).repr (w a) s := by
  have hwa : twistedTensorHom χ a g (w a) = (χ g ^ (-h) : Fˣ) • w a := by
    have h1 := DFunLike.congr_fun (hw g) a
    rw [twistedDirectSumRep_apply, Units.smul_def, DirectSum.smul_apply, ← Units.smul_def] at h1
    exact h1
  have heq := congrArg (fun t ↦ (b.baseChange K).repr t s) hwa
  rw [baseChange_repr_twistedTensorHom] at heq
  have hrhs : (b.baseChange K).repr ((χ g ^ (-h) : Fˣ) • w a) s =
      (χ g ^ (-h) : Fˣ) • (b.baseChange K).repr (w a) s := by
    rw [Units.smul_def, ← IsScalarTower.algebraMap_smul K, LinearEquiv.map_smul,
      Finsupp.coe_smul, Pi.smul_apply, IsScalarTower.algebraMap_smul, ← Units.smul_def]
  rw [hrhs] at heq
  have hmul := congrArg (fun x : K ↦ (χ g ^ h : Fˣ) • x) heq
  rw [← mul_smul, ← mul_smul, ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero, one_smul,
    ← sub_eq_add_neg] at hmul
  exact hmul

end CommRing

section Field

variable {G F K : Type*} [Monoid G] [Field F] [CommRing K] [Algebra F K]
  [MulSemiringAction G K] [SMulCommClass G F K]
  (χ : G →* Fˣ) (V : ℤ → Type*) [∀ a, AddCommGroup (V a)] [∀ a, Module F (V a)]

/-- Under the Tate–Sen invariants hypotheses (`K ^ G ⊆ F` and `K(r) ^ G = 0` for `r ≠ 0`), a vector
`w : ⨁ a : ℤ, K ⊗[F] V a` has weight `h` iff `w = DirectSum.of _ h (1 ⊗ₜ[F] v)` for some `v`. -/
theorem forall_twistedDirectSumRep_eq_iff
    (hinv0 : ∀ c : K, (∀ g : G, g • c = c) → c ∈ Set.range (algebraMap F K))
    (hinv : ∀ r : ℤ, r ≠ 0 → ∀ c : K, (∀ g : G, (χ g ^ r : Fˣ) • g • c = c) → c = 0)
    (h : ℤ) (w : ⨁ a : ℤ, K ⊗[F] V a) :
    (∀ g : G, twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w) ↔
      ∃ v : V h, w = DirectSum.of (fun a ↦ K ⊗[F] V a) h ((1 : K) ⊗ₜ[F] v) := by
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv⟩ g ↦ ?_⟩
  · have hzero : ∀ a : ℤ, a ≠ h → w a = 0 := fun a ha ↦ by
      have b := Module.Basis.ofVectorSpace F (V a)
      apply (b.baseChange K).repr.injective; ext s
      rw [map_zero, Finsupp.zero_apply]
      exact hinv (h - a) (sub_ne_zero.mpr ha.symm) _
        (baseChange_repr_smul_eq_of_twistedDirectSumRep_eq χ V hw a b s)
    have bh := Module.Basis.ofVectorSpace F (V h)
    choose f hf using fun s ↦ hinv0 _ (by simpa only [sub_self, zpow_zero, one_smul] using
      baseChange_repr_smul_eq_of_twistedDirectSumRep_eq χ V hw h bh s)
    refine ⟨∑ s ∈ ((bh.baseChange K).repr (w h)).support, f s • bh s, ?_⟩
    ext a
    by_cases hah : a = h
    · subst hah
      rw [DirectSum.of_eq_same, TensorProduct.tmul_sum]
      have hsum : ∑ s ∈ ((bh.baseChange K).repr (w a)).support,
          ((bh.baseChange K).repr (w a) s) • bh.baseChange K s = w a := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (bh.baseChange K).linearCombination_repr (w a)
      conv_lhs => rw [← hsum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← hf s, bh.baseChange_apply K s, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
      simp [Algebra.smul_def]
    · rw [hzero a hah, DirectSum.of_eq_of_ne _ _ _ hah]
  · subst hv
    rw [← DirectSum.lof_eq_of F, twistedDirectSumRep_lof, twistedTensorHom_tmul, smul_one,
      Units.smul_def, ← TensorProduct.smul_tmul', map_smul, ← Units.smul_def]

/-- The `K`-span of the weight-`h` vectors in `⨁ a : ℤ, K ⊗[F] V a` equals the `h`-th summand. -/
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
    refine TensorProduct.inductionOn t (fun c v ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
      rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    have hmem : DirectSum.lof K ℤ (fun a ↦ K ⊗[F] V a) h ((1 : K) ⊗ₜ[F] v) ∈
        Submodule.span K {w : ⨁ a : ℤ, K ⊗[F] V a |
          ∀ g : G, twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w} :=
      Submodule.subset_span ((forall_twistedDirectSumRep_eq_iff χ V hinv0 hinv h _).mpr ⟨v, rfl⟩)
    simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      Submodule.smul_mem _ c hmem

/-- If `V h` is a subsingleton, then every weight-`h` vector in `⨁ a : ℤ, K ⊗[F] V a` is zero. -/
theorem eq_zero_of_forall_twistedDirectSumRep_eq_of_subsingleton
    (hinv0 : ∀ c : K, (∀ g : G, g • c = c) → c ∈ Set.range (algebraMap F K))
    (hinv : ∀ r : ℤ, r ≠ 0 → ∀ c : K, (∀ g : G, (χ g ^ r : Fˣ) • g • c = c) → c = 0)
    (h : ℤ) [Subsingleton (V h)] {w : ⨁ a : ℤ, K ⊗[F] V a}
    (hw : ∀ g : G, twistedDirectSumRep χ V g w = (χ g ^ (-h) : Fˣ) • w) : w = 0 := by
  obtain ⟨v, rfl⟩ := (forall_twistedDirectSumRep_eq_iff χ V hinv0 hinv h w).mp hw
  rw [Subsingleton.elim v 0, TensorProduct.tmul_zero, map_zero]

end Field

end TauCeti
