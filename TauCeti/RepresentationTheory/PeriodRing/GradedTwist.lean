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
public import TauCeti.RepresentationTheory.WeightSpace

import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Weight vectors in character-twisted semilinear direct sums

This file develops the abstract weight-extraction step for Hodge–Tate decompositions: given a
semilinear `G`-action on a graded tensor product `⨁ a : ℤ, K ⊗[F] V a` of free `F`-modules `V a`
where `g : G` acts on the `a`-th summand by `c ⊗ₜ v ↦ ((χ g ^ (-a) : Fˣ) • g • c) ⊗ₜ v`, the
Tate–Sen invariants property implies that the weight-`h` vectors are precisely the elements
`DirectSum.of _ h (1 ⊗ₜ[F] v)` for `v : V h`, and that their `K`-span is the `h`-th summand. In the
motivating p-adic Hodge theory instance (`K = ℂ_p`, `F = ℚ_p`, `G = Gal(ℚ_pᵃˡᵍ/ℚ_p)`, `χ` the
cyclotomic character), once a Hodge–Tate decomposition
`ℂ_p ⊗_{ℚ_p} H^n_ét ≅ ⨁ a, ℂ_p(-a) ⊗_{ℚ_p} V a` is given, this identifies the `h`-th summand from
the `G`-module structure.

Here `K(r)` denotes `K` equipped with the `r`-twisted `G`-action `c ↦ (χ g ^ r : Fˣ) • g • c`.
A vector `w : ⨁ a : ℤ, K ⊗[F] V a` is called a **weight-`h` vector** (following the negative
exponent convention of Hodge–Tate weights) if it lies in the weight space
`(χ.twistedDirectSumRep V).weightSpace ((Units.coeHom F).comp (χ ^ (-h)))`, i.e.,
`χ.twistedDirectSumRep V g w = (χ g ^ (-h) : Fˣ) • w` for all `g : G`.

When each `V a` is free over `F`, we establish:
* `MonoidHom.apply_eq_zero_of_mem_weightSpace_twistedDirectSumRep`: under `K(r) ^ G = 0` for
  `r ≠ 0`, every weight-`h` vector vanishes in degrees `a ≠ h`.
* `MonoidHom.mem_weightSpace_twistedDirectSumRep_iff`: under `K ^ G ⊆ F` and `K(r) ^ G = 0` for
  `r ≠ 0`, a vector `w` has weight `h` if and only if `w = DirectSum.of _ h (1 ⊗ₜ[F] v)` for some
  `v : V h`.
* `MonoidHom.span_weightSpace_twistedDirectSumRep_eq_range_lof`: under `K(r) ^ G = 0` for `r ≠ 0`,
  the `K`-span of the weight-`h` space equals the `h`-th summand.
* `MonoidHom.eq_zero_of_mem_weightSpace_twistedDirectSumRep_of_subsingleton`: under `K(r) ^ G = 0`
  for `r ≠ 0`, if `V h` is a subsingleton then every weight-`h` vector is zero.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), Cor. 1.8.
* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.
-/

public section

open TensorProduct DirectSum

namespace MonoidHom

section CommSemiring

variable {G F K : Type*} [Monoid G] [CommSemiring F] [CommSemiring K] [Algebra F K]
  [MulSemiringAction G K] [SMulCommClass G F K]

/-- On `K ⊗[F] W`, the `F`-linear period representation of `G` twisted by `(χ g) ^ (-a)`:
`c ⊗ₜ v ↦ ((χ g ^ (-a) : Fˣ) • g • c) ⊗ₜ v`. -/
noncomputable def twistedTensorRep (χ : G →* Fˣ) (a : ℤ) {W : Type*} [AddCommMonoid W]
    [Module F W] : Representation F G (K ⊗[F] W) :=
  Representation.periodRepresentation K
    (Representation.charTwist (χ ^ (-a)) (Representation.trivial F G W))

@[simp]
theorem twistedTensorRep_tmul (χ : G →* Fˣ) (a : ℤ) {W : Type*} [AddCommMonoid W] [Module F W]
    (g : G) (c : K) (v : W) :
    χ.twistedTensorRep a g (c ⊗ₜ[F] v) = ((χ g ^ (-a) : Fˣ) • g • c) ⊗ₜ[F] v := by
  simp [twistedTensorRep, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Units.smul_def]

/-- `χ.twistedTensorRep a` is `K`-semilinear along the action of `G` on `K`. -/
theorem twistedTensorRep_smul (χ : G →* Fˣ) (a : ℤ) {W : Type*} [AddCommMonoid W] [Module F W]
    (g : G) (b : K) (x : K ⊗[F] W) :
    χ.twistedTensorRep a g (b • x) = (g • b) • χ.twistedTensorRep a g x :=
  Representation.periodRepresentation_smul _ g b x

/-- Coordinates of `χ.twistedTensorRep a g t` in a base-changed `F`-basis of `W`. -/
theorem baseChange_repr_twistedTensorRep (χ : G →* Fˣ) (a : ℤ) {W ι : Type*} [AddCommMonoid W]
    [Module F W] (b : Module.Basis ι F W) (g : G) (t : K ⊗[F] W) (s : ι) :
    (b.baseChange K).repr (χ.twistedTensorRep a g t) s =
      (χ g ^ (-a) : Fˣ) • g • (b.baseChange K).repr t s := by
  induction t using TensorProduct.inductionOn with
  | tmul c v =>
    rw [twistedTensorRep_tmul, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul,
      smul_comm (b.repr v s), ← smul_comm g]
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂, smul_add]

variable (χ : G →* Fˣ) (V : ℤ → Type*) [∀ a, AddCommMonoid (V a)] [∀ a, Module F (V a)]

/-- The `F`-linear representation of `G` on `⨁ a : ℤ, K ⊗[F] V a` acting on the `a`-th summand by
`χ.twistedTensorRep a`. -/
noncomputable def twistedDirectSumRep : Representation F G (⨁ a : ℤ, K ⊗[F] V a) :=
  Representation.directSum fun a ↦ χ.twistedTensorRep a

@[simp]
theorem twistedDirectSumRep_lof (g : G) (a : ℤ) (t : K ⊗[F] V a) :
    χ.twistedDirectSumRep V g (DirectSum.lof F ℤ (fun i ↦ K ⊗[F] V i) a t) =
      DirectSum.lof F ℤ (fun i ↦ K ⊗[F] V i) a (χ.twistedTensorRep a g t) := by
  simp [twistedDirectSumRep]

@[simp]
theorem twistedDirectSumRep_apply (g : G) (w : ⨁ a : ℤ, K ⊗[F] V a) (a : ℤ) :
    (χ.twistedDirectSumRep V g w) a = χ.twistedTensorRep a g (w a) := by
  simp [twistedDirectSumRep]

/-- `χ.twistedDirectSumRep V` is `K`-semilinear along the action of `G` on `K`. -/
theorem twistedDirectSumRep_smul (g : G) (b : K) (w : ⨁ a : ℤ, K ⊗[F] V a) :
    χ.twistedDirectSumRep V g (b • w) = (g • b) • χ.twistedDirectSumRep V g w := by
  ext a
  simp [DirectSum.smul_apply, twistedTensorRep_smul]

/-- Every element `DirectSum.of _ h (1 ⊗ₜ[F] v)` lies in the weight-`h` space of
`χ.twistedDirectSumRep V`. -/
theorem of_one_tmul_mem_weightSpace_twistedDirectSumRep (h : ℤ) (v : V h) :
    DirectSum.of (fun a ↦ K ⊗[F] V a) h ((1 : K) ⊗ₜ[F] v) ∈
      (χ.twistedDirectSumRep V).weightSpace ((Units.coeHom F).comp (χ ^ (-h))) := by
  rw [Representation.mem_weightSpace]
  intro g
  simp [← DirectSum.lof_eq_of F, twistedTensorRep_tmul, Units.smul_def,
    ← TensorProduct.smul_tmul']

/-- Coordinates of a weight-`h` vector in a base-changed `F`-basis of `V a` are invariant under
the `(h - a)`-twisted `G`-action. -/
theorem baseChange_repr_smul_eq_of_mem_weightSpace_twistedDirectSumRep {h : ℤ}
    {w : ⨁ a : ℤ, K ⊗[F] V a}
    (hw : w ∈ (χ.twistedDirectSumRep V).weightSpace ((Units.coeHom F).comp (χ ^ (-h))))
    (a : ℤ) {ι : Type*} (b : Module.Basis ι F (V a)) (s : ι) (g : G) :
    (χ g ^ (h - a) : Fˣ) • g • (b.baseChange K).repr (w a) s = (b.baseChange K).repr (w a) s := by
  have hwa : χ.twistedTensorRep a g (w a) = ((χ g ^ (-h) : Fˣ) : F) • w a := by
    simpa using Representation.mem_weightSpace.mp
      ((Representation.mem_weightSpace_directSum (fun i ↦ χ.twistedTensorRep i)).mp hw a) g
  have heq := congrArg (fun t ↦ (b.baseChange K).repr.toLinearMap t s) hwa
  rw [LinearMap.map_smul_of_tower, LinearEquiv.coe_toLinearMap,
    baseChange_repr_twistedTensorRep] at heq
  have hmul := congrArg (fun x : K ↦ (χ g ^ h : Fˣ) • x) heq
  simpa [Units.smul_def, ← mul_smul, ← Units.val_mul, zpow_sub, div_eq_mul_inv] using hmul

end CommSemiring

section Free

variable {G F K : Type*} [Monoid G] [CommSemiring F] [CommSemiring K] [Algebra F K]
  [MulSemiringAction G K] [SMulCommClass G F K]
  (χ : G →* Fˣ) (V : ℤ → Type*) [∀ a, AddCommMonoid (V a)] [∀ a, Module F (V a)]
  [∀ a, Module.Free F (V a)]

/-- For free `F`-modules `V a` and under `K(r) ^ G = 0` for `r ≠ 0`, a weight-`h` vector
(`w ∈ (χ.twistedDirectSumRep V).weightSpace ((Units.coeHom F).comp (χ ^ (-h)))`) vanishes in every
degree `a ≠ h`. -/
theorem apply_eq_zero_of_mem_weightSpace_twistedDirectSumRep
    (hinv : ∀ r : ℤ, r ≠ 0 → ∀ c : K, (∀ g : G, (χ g ^ r : Fˣ) • g • c = c) → c = 0)
    {h : ℤ} {w : ⨁ a : ℤ, K ⊗[F] V a}
    (hw : w ∈ (χ.twistedDirectSumRep V).weightSpace ((Units.coeHom F).comp (χ ^ (-h))))
    {a : ℤ} (ha : a ≠ h) : w a = 0 := by
  have b := Module.Free.chooseBasis F (V a)
  apply (b.baseChange K).repr.injective; ext s
  simpa using hinv (h - a) (sub_ne_zero.mpr ha.symm) _
    (χ.baseChange_repr_smul_eq_of_mem_weightSpace_twistedDirectSumRep V hw a b s)

/-- For free `F`-modules `V a` and under the Tate–Sen invariants hypotheses (`K ^ G ⊆ F` and
`K(r) ^ G = 0` for `r ≠ 0`), a vector `w : ⨁ a : ℤ, K ⊗[F] V a` lies in the weight-`h` space of
`χ.twistedDirectSumRep V` if and only if `w = DirectSum.of _ h (1 ⊗ₜ[F] v)` for some `v : V h`. -/
theorem mem_weightSpace_twistedDirectSumRep_iff
    (hinv0 : ∀ c : K, (∀ g : G, g • c = c) → c ∈ Set.range (algebraMap F K))
    (hinv : ∀ r : ℤ, r ≠ 0 → ∀ c : K, (∀ g : G, (χ g ^ r : Fˣ) • g • c = c) → c = 0)
    (h : ℤ) (w : ⨁ a : ℤ, K ⊗[F] V a) :
    w ∈ (χ.twistedDirectSumRep V).weightSpace ((Units.coeHom F).comp (χ ^ (-h))) ↔
      ∃ v : V h, w = DirectSum.of (fun a ↦ K ⊗[F] V a) h ((1 : K) ⊗ₜ[F] v) := by
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ χ.of_one_tmul_mem_weightSpace_twistedDirectSumRep V h v⟩
  have bh := Module.Free.chooseBasis F (V h)
  have hmem : (bh.baseChange K).repr (w h) ∈
      Set.range (Finsupp.mapRange (algebraMap F K) (map_zero _)) := by
    rw [Finsupp.range_mapRange]
    exact fun s ↦ hinv0 _ (by simpa using
      χ.baseChange_repr_smul_eq_of_mem_weightSpace_twistedDirectSumRep V hw h bh s)
  obtain ⟨c, hc⟩ := hmem
  refine ⟨bh.repr.symm c, ?_⟩
  ext a
  by_cases hah : a = h
  · subst hah
    apply (bh.baseChange K).repr.injective
    rw [DirectSum.of_eq_same, bh.baseChange_repr_one_tmul, LinearEquiv.apply_symm_apply, hc]
  · rw [χ.apply_eq_zero_of_mem_weightSpace_twistedDirectSumRep V hinv hw hah,
      DirectSum.of_eq_of_ne _ _ _ hah]

/-- For free `F`-modules `V a` and under `K(r) ^ G = 0` for `r ≠ 0`, the `K`-span of the
weight-`h` space of `χ.twistedDirectSumRep V` equals the `h`-th summand. -/
theorem span_weightSpace_twistedDirectSumRep_eq_range_lof
    (hinv : ∀ r : ℤ, r ≠ 0 → ∀ c : K, (∀ g : G, (χ g ^ r : Fˣ) • g • c = c) → c = 0) (h : ℤ) :
    Submodule.span K (((χ.twistedDirectSumRep (K := K) V).weightSpace
        ((Units.coeHom F).comp (χ ^ (-h))) : Set (⨁ a : ℤ, K ⊗[F] V a))) =
      LinearMap.range (DirectSum.lof K ℤ (fun a ↦ K ⊗[F] V a) h) := by
  refine le_antisymm (Submodule.span_le.mpr fun w hw ↦ ?_) ?_
  · refine ⟨w h, ?_⟩
    ext a
    by_cases ha : a = h
    · subst ha; simp [DirectSum.lof_eq_of]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ ha,
        χ.apply_eq_zero_of_mem_weightSpace_twistedDirectSumRep V hinv hw ha]
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul c v =>
      have hmem : DirectSum.lof K ℤ (fun a ↦ K ⊗[F] V a) h ((1 : K) ⊗ₜ[F] v) ∈
          Submodule.span K (((χ.twistedDirectSumRep (K := K) V).weightSpace
            ((Units.coeHom F).comp (χ ^ (-h))) : Set (⨁ a : ℤ, K ⊗[F] V a))) :=
        Submodule.subset_span (by
          simpa only [SetLike.mem_coe, DirectSum.lof_eq_of] using
            χ.of_one_tmul_mem_weightSpace_twistedDirectSumRep V h v)
      simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        Submodule.smul_mem _ c hmem
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add]; exact Submodule.add_mem _ h₁ h₂

/-- For free `F`-modules `V a` and under `K(r) ^ G = 0` for `r ≠ 0`, if `V h` is a subsingleton,
then every weight-`h` vector of `χ.twistedDirectSumRep V` is zero. -/
theorem eq_zero_of_mem_weightSpace_twistedDirectSumRep_of_subsingleton
    (hinv : ∀ r : ℤ, r ≠ 0 → ∀ c : K, (∀ g : G, (χ g ^ r : Fˣ) • g • c = c) → c = 0)
    (h : ℤ) [Subsingleton (V h)] {w : ⨁ a : ℤ, K ⊗[F] V a}
    (hw : w ∈ (χ.twistedDirectSumRep V).weightSpace ((Units.coeHom F).comp (χ ^ (-h)))) :
    w = 0 := by
  ext a
  by_cases ha : a = h
  · subst ha
    induction w a using TensorProduct.inductionOn with
    | tmul c v => simp [Subsingleton.elim v 0]
    | add x y hx hy => simp [hx, hy]
  · exact χ.apply_eq_zero_of_mem_weightSpace_twistedDirectSumRep V hinv hw ha

end Free

end MonoidHom
