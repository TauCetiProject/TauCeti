/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Dimension counts modulo a regular element

Let `A` be an algebra over a field `K`, `I` an ideal of `A` and `P ∈ A` a nonzerodivisor modulo
`I`. For subspaces `F, F'` of `A` with `P F' ⊆ F`, the quotient map `A ⧸ I → A ⧸ (I + (P))` maps
the image `U` of `F` in `A ⧸ I` onto the image of `F` in `A ⧸ (I + (P))`, and the kernel of this
restriction contains `P` times the image `V` of `F'`, a copy of `V` since multiplication by `P` is
injective on `A ⧸ I`. Rank–nullity then gives Philippon's exact-sequence bound

`dim (F + I + (P)) / (I + (P)) + dim (F' + I) / I ≤ dim (F + I) / I`.

Applied to the polynomials of bounded multidegree, this is the inequality between Hilbert
functions of W00, Lemma 5.4 and Lemma 8.5.

## Main results

* `IsSMulRegular.finrank_map_sup_span_singleton_add_finrank_map_le`: the exact-sequence bound for
  arbitrary subspaces `F, F'` of a `K`-algebra with `P F' ⊆ F`.
* `IsSMulRegular.finrank_map_sup_span_singleton_add_finrank_map`: equality in the bound, when
  every element of `F` in `I + (P)` is congruent modulo `I` to `P` times an element of `F'`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  Lemma 5.4 and Lemma 8.5 (both chapters by D. Roy).
* P. Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. Soc. Math.
  France 114 (1986), 355–383, Lemma 3.1.
-/

public section

open Module

namespace IsSMulRegular

open Ideal

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Rank–nullity for the quotient map `A ⧸ I → A ⧸ (I + (P))` on the image of `F` in `A ⧸ I`. -/
private theorem finrank_map_sup_span_singleton_add_finrank_inf_ker {I : Ideal A} {P : A}
    {F : Submodule K A} [FiniteDimensional K (F.map (Quotient.mkₐ K I).toLinearMap)] :
    finrank K (F.map (Quotient.mkₐ K (I ⊔ span {P})).toLinearMap) +
        finrank K ↥(F.map (Quotient.mkₐ K I).toLinearMap ⊓
          LinearMap.ker (Quotient.factorₐ K (le_sup_left : I ≤ I ⊔ span {P})).toLinearMap) =
      finrank K (F.map (Quotient.mkₐ K I).toLinearMap) := by
  rw [← Quotient.factorₐ_comp_mk K (le_sup_left : I ≤ I ⊔ span {P}), AlgHom.comp_toLinearMap,
    Submodule.map_comp]
  exact LinearMap.finrank_map_add_finrank_inf_ker _ _

/-- Multiplication by `P` maps the image of `F'` in `A ⧸ I` into the elements of the image of `F`
that vanish modulo `I + (P)`. -/
private theorem map_mulLeft_le_inf_ker {I : Ideal A} {P : A} {F F' : Submodule K A}
    (hPF : ∀ x ∈ F', P * x ∈ F) :
    (F'.map (Quotient.mkₐ K I).toLinearMap).map (LinearMap.mulLeft K (Ideal.Quotient.mk I P)) ≤
      F.map (Quotient.mkₐ K I).toLinearMap ⊓
        LinearMap.ker (Quotient.factorₐ K (le_sup_left : I ≤ I ⊔ span {P})).toLinearMap := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have hy' : LinearMap.mulLeft K (Ideal.Quotient.mk I P) ((Quotient.mkₐ K I).toLinearMap y) =
      (Quotient.mkₐ K I).toLinearMap (P * y) := by simp
  rw [hy', Submodule.mem_inf, LinearMap.mem_ker]
  refine ⟨⟨P * y, hPF y hy, rfl⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply, Quotient.mkₐ_eq_mk, Quotient.factorₐ_apply,
    Quotient.factor_mk, Quotient.eq_zero_iff_mem]
  exact mul_mem_right y _ (mem_sup_right (mem_span_singleton_self P))

/-- Multiplication by a nonzerodivisor `P` modulo `I` preserves the dimension of subspaces of
`A ⧸ I`. -/
private theorem finrank_map_mulLeft {I : Ideal A} {P : A} (hP : IsSMulRegular (A ⧸ I) P)
    (V : Submodule K (A ⧸ I)) :
    finrank K (V.map (LinearMap.mulLeft K (Ideal.Quotient.mk I P))) = finrank K V := by
  refine (Submodule.equivMapOfInjective _ (fun x y hxy ↦ hP ?_) V).finrank_eq.symm
  simp only [LinearMap.mulLeft_apply] at hxy
  simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hxy

/-- **Philippon's exact-sequence bound.** Let `P` be a nonzerodivisor modulo an ideal `I` of a
`K`-algebra `A`, and let `F, F'` be subspaces of `A` with `P F' ⊆ F`. Then the dimension of the
image of `F` modulo `I + (P)` plus that of the image of `F'` modulo `I` is at most the dimension of
the image of `F` modulo `I`. -/
theorem finrank_map_sup_span_singleton_add_finrank_map_le {I : Ideal A} {P : A}
    (hP : IsSMulRegular (A ⧸ I) P) {F F' : Submodule K A} (hPF : ∀ x ∈ F', P * x ∈ F)
    [FiniteDimensional K (F.map (Quotient.mkₐ K I).toLinearMap)] :
    finrank K (F.map (Quotient.mkₐ K (I ⊔ span {P})).toLinearMap) +
        finrank K (F'.map (Quotient.mkₐ K I).toLinearMap) ≤
      finrank K (F.map (Quotient.mkₐ K I).toLinearMap) := by
  -- With `ν : A ⧸ I → A ⧸ (I + (P))` the quotient map and `U, V` the images of `F, F'` in `A ⧸ I`,
  -- rank–nullity for `ν` on `U` reduces the claim to embedding `V` into `U ⊓ ker ν`, which
  -- multiplication by `P` does.
  have h₁ := finrank_map_sup_span_singleton_add_finrank_inf_ker (I := I) (P := P) (F := F)
  have h₂ := finrank_map_mulLeft hP (F'.map (Quotient.mkₐ K I).toLinearMap)
  have h₃ := Submodule.finrank_mono (map_mulLeft_le_inf_ker (I := I) hPF)
  omega

/-- **Equality in Philippon's exact-sequence bound.** Let `P` be a nonzerodivisor modulo an ideal
`I` of a `K`-algebra `A`, and let `F, F'` be subspaces of `A` with `P F' ⊆ F`, such that every
element of `F` lying in `I + (P)` is congruent modulo `I` to `P y` for some `y ∈ F'`. Then the
dimension of the image of `F` modulo `I + (P)` plus that of the image of `F'` modulo `I` is the
dimension of the image of `F` modulo `I`. This applies to graded algebras, with `I` a homogeneous
ideal, `P` homogeneous of degree `d`, `F` the elements of degree at most `t` and `F'` those of
degree at most `t - d`. -/
theorem finrank_map_sup_span_singleton_add_finrank_map {I : Ideal A} {P : A}
    (hP : IsSMulRegular (A ⧸ I) P) {F F' : Submodule K A} (hPF : ∀ x ∈ F', P * x ∈ F)
    (hF : ∀ x ∈ F, x ∈ I ⊔ span {P} → ∃ y ∈ F', x - P * y ∈ I)
    [FiniteDimensional K (F.map (Quotient.mkₐ K I).toLinearMap)] :
    finrank K (F.map (Quotient.mkₐ K (I ⊔ span {P})).toLinearMap) +
        finrank K (F'.map (Quotient.mkₐ K I).toLinearMap) =
      finrank K (F.map (Quotient.mkₐ K I).toLinearMap) := by
  -- the embedding of `V` into `U ⊓ ker ν` by multiplication by `P` is now onto
  have heq : (F'.map (Quotient.mkₐ K I).toLinearMap).map
      (LinearMap.mulLeft K (Ideal.Quotient.mk I P)) = F.map (Quotient.mkₐ K I).toLinearMap ⊓
        LinearMap.ker (Quotient.factorₐ K (le_sup_left : I ≤ I ⊔ span {P})).toLinearMap := by
    refine le_antisymm (map_mulLeft_le_inf_ker hPF) fun z hz ↦ ?_
    obtain ⟨⟨x, hx, rfl⟩, hker⟩ := Submodule.mem_inf.1 hz
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Quotient.mkₐ_eq_mk,
      Quotient.factorₐ_apply, Quotient.factor_mk, Quotient.eq_zero_iff_mem] at hker
    obtain ⟨y, hy, hxy⟩ := hF x hx hker
    refine ⟨Ideal.Quotient.mk I y, ⟨y, hy, rfl⟩, ?_⟩
    rw [LinearMap.mulLeft_apply, ← map_mul, AlgHom.toLinearMap_apply, Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq]
    exact sub_mem_comm_iff.mp hxy
  have h₁ := finrank_map_sup_span_singleton_add_finrank_inf_ker (I := I) (P := P) (F := F)
  rw [← heq, finrank_map_mulLeft hP] at h₁
  exact h₁

end IsSMulRegular
