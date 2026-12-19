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
  set π := (Quotient.mkₐ K I).toLinearMap
  set ν := (Quotient.factorₐ K (le_sup_left : I ≤ I ⊔ span {P})).toLinearMap
  set U := F.map π
  set V := F'.map π
  let μ := LinearMap.mulLeft K (Ideal.Quotient.mk I P)
  have hμ : Function.Injective μ := fun x y hxy ↦ hP <| by
    simp only [μ, LinearMap.mulLeft_apply] at hxy
    simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hxy
  have hVU : V.map μ ≤ U ⊓ LinearMap.ker ν := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy' : μ (π y) = π (P * y) := by simp [π, μ]
    rw [hy', Submodule.mem_inf, LinearMap.mem_ker]
    refine ⟨⟨P * y, hPF y hy, rfl⟩, ?_⟩
    simp only [π, ν, AlgHom.toLinearMap_apply, Quotient.mkₐ_eq_mk, Quotient.factorₐ_apply,
      Quotient.factor_mk, Quotient.eq_zero_iff_mem]
    exact mul_mem_right y _ (mem_sup_right (mem_span_singleton_self P))
  have hmap : F.map (Quotient.mkₐ K (I ⊔ span {P})).toLinearMap = U.map ν := by
    rw [← Quotient.factorₐ_comp_mk K (le_sup_left : I ≤ I ⊔ span {P}), AlgHom.comp_toLinearMap,
      Submodule.map_comp]
  have h₁ := ν.finrank_map_add_finrank_inf_ker U
  have h₂ : finrank K V = finrank K (V.map μ) :=
    (Submodule.equivMapOfInjective μ hμ V).finrank_eq
  have h₃ : finrank K (V.map μ) ≤ finrank K ↥(U ⊓ LinearMap.ker ν) := Submodule.finrank_mono hVU
  rw [hmap, h₂]
  omega

end IsSMulRegular
